#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
DoorGuard - Система видеонаблюдения с элементами геймификации
Кроссплатформенное приложение для охраны периметра

Автор: AI Assistant
Версия: 1.0
"""

import cv2
import numpy as np
import json
import os
import time
import random
import threading
import datetime
import glob
import subprocess
import platform
import tkinter as tk
from tkinter import ttk, messagebox

# ============================================================================
# КОНСТАНТЫ И НАСТРОЙКИ ПО УМОЛЧАНИЮ
# ============================================================================

VERSION = "1.0"
CONFIG_FILE = "config.json"
ZONES_CONFIG_FILE = "zones_config.json"
ALERTS_LOG_FILE = "alerts.log"
SOUNDS_DIR = "sounds"
IMAGES_DIR = "images"

# Режимы работы
MODE_SETUP = "SETUP"
MODE_GUARD = "GUARD"
MODE_GAME = "GAME"

# Настройки по умолчанию
DEFAULT_CONFIG = {
    "sensitivity": 20.0,          # Чувствительность (varThreshold)
    "min_event_interval": 5.0,    # Мин интервал между событиями (сек)
    "max_event_interval": 15.0,   # Макс интервал между событиями (сек)
    "sound_enabled": True,        # Включить звук
    "random_events_enabled": True,# Случайные события в режиме игры
    "mask_overlay": False,        # Наложение маски на видео
    "alert_cooldown": 3.0,        # Кулдаун между тревогами (сек)
    "contour_area_threshold": 500,# Мин площадь контура для детекции
    "zone_fill_threshold": 0.05,  # % заполнения зоны для тревоги (0.0-1.0)
    "selected_sound": ""          # Выбранный звук
}

# Горячие клавиши
HOTKEYS = {
    'q': 'Выход',
    'm': 'Смена режима',
    'f': 'Полный экран',
    'p': 'Настройки',
    'r': 'Сброс фона',
    'o': 'Вкл/Выкл наложение маски',
    'v': 'Вкл/Выкл окно маски',
    'z': 'Вкл/Выкл звук',
    'e': 'Вкл/Выкл случайные события',
    'd': 'Удалить зону (Setup)',
    'c': 'Очистить зоны (Setup)',
    's': 'Сохранить зоны (Setup)'
}


# ============================================================================
# КЛАСС ДЛЯ ВОСПРОИЗВЕДЕНИЯ ЗВУКА
# ============================================================================

class SoundPlayer:
    """Кроссплатформенный воспроизводитель звуков"""
    
    def __init__(self):
        self.system = platform.system()
        
    def play(self, sound_path):
        """Воспроизвести звук в отдельном потоке"""
        if not os.path.exists(sound_path):
            self.play_system_beep()
            return
        
        thread = threading.Thread(target=self._play_sound_thread, args=(sound_path,), daemon=True)
        thread.start()
    
    def _play_sound_thread(self, sound_path):
        """Поток воспроизведения звука"""
        try:
            if self.system == "Darwin":  # macOS
                subprocess.run(["afplay", sound_path], capture_output=True, timeout=30)
            elif self.system == "Linux":
                # Пробуем разные плееры
                players = ["paplay", "aplay", "cvlc", "mplayer"]
                for player in players:
                    try:
                        subprocess.run([player, sound_path], capture_output=True, timeout=30)
                        break
                    except FileNotFoundError:
                        continue
            elif self.system == "Windows":
                # Используем встроенный звук Windows через winsound или PowerShell
                try:
                    import winsound
                    winsound.PlaySound(sound_path, winsound.SND_FILENAME)
                except ImportError:
                    # Fallback для headless систем
                    subprocess.run(["powershell", "-c", 
                                   f"(New-Object Media.SoundPlayer '{sound_path}').PlaySync()"],
                                  capture_output=True, timeout=30)
        except Exception as e:
            print(f"[Sound] Ошибка воспроизведения: {e}")
            self.play_system_beep()
    
    def play_system_beep(self):
        """Системный бип если файл не найден"""
        try:
            if self.system == "Darwin":
                subprocess.run(["osascript", "-e", 'beep'], capture_output=True)
            elif self.system == "Linux":
                print("\a", end="", flush=True)  # Terminal bell
            elif self.system == "Windows":
                import winsound
                winsound.Beep(1000, 200)
        except Exception:
            pass  # Тихо игнорируем ошибки звука


# ============================================================================
# ОСНОВНОЙ КЛАСС ПРИЛОЖЕНИЯ
# ============================================================================

class DoorGuardApp:
    """Основной класс приложения DoorGuard"""
    
    def __init__(self):
        # Состояние приложения
        self.mode = MODE_SETUP
        self.running = True
        self.fullscreen = False
        self.show_mask_window = False
        self.mask_overlay = False
        self.sound_enabled = True
        self.random_events_enabled = True
        
        # Настройки
        self.config = DEFAULT_CONFIG.copy()
        self.zones = []  # Список зон [(x1, y1, x2, y2), ...] в нормализованных координатах
        
        # Для рисования зон
        self.drawing = False
        self.current_zone_start = None
        self.current_zone_end = None
        
        # Детекция движения
        self.back_sub = None  # Будет инициализирован позже
        self.motion_mask = None
        self.last_alert_time = 0
        self.alert_count = 0
        self.bg_reset_required = False  # Для режима игры
        
        # Случайные события (режим игры)
        self.next_event_time = 0
        self.event_active = False
        self.original_sensitivity = None
        
        # Звук
        self.sound_player = SoundPlayer()
        self.available_sounds = []
        
        # Камера
        self.cap = None
        self.frame_width = 640
        self.frame_height = 480
        
        # Окна OpenCV
        self.main_window = "DoorGuard"
        self.mask_window = "Motion Mask"
        
        # Логирование
        self.log_file = None
        
        # Инициализация
        self._init_directories()
        self._load_config()
        self._load_zones()
        self._scan_sounds()
        self._open_camera()
        self._init_background_subtractor()
        self._init_logging()
        
        # Создаем окна
        cv2.namedWindow(self.main_window, cv2.WINDOW_NORMAL)
        cv2.setMouseCallback(self.main_window, self._mouse_callback)
    
    def _init_directories(self):
        """Создать необходимые директории"""
        for dir_path in [SOUNDS_DIR, IMAGES_DIR]:
            if not os.path.exists(dir_path):
                os.makedirs(dir_path)
                print(f"[Init] Создана директория: {dir_path}")
    
    def _load_config(self):
        """Загрузить конфигурацию из файла"""
        try:
            if os.path.exists(CONFIG_FILE):
                with open(CONFIG_FILE, 'r', encoding='utf-8') as f:
                    loaded = json.load(f)
                    self.config.update(loaded)
                print(f"[Config] Загружена конфигурация из {CONFIG_FILE}")
            else:
                self._save_config()
                print(f"[Config] Создан файл конфигурации {CONFIG_FILE}")
        except Exception as e:
            print(f"[Config] Ошибка загрузки: {e}. Используются настройки по умолчанию.")
            self.config = DEFAULT_CONFIG.copy()
    
    def _save_config(self):
        """Сохранить конфигурацию в файл"""
        try:
            with open(CONFIG_FILE, 'w', encoding='utf-8') as f:
                json.dump(self.config, f, indent=2, ensure_ascii=False)
        except Exception as e:
            print(f"[Config] Ошибка сохранения: {e}")
    
    def _load_zones(self):
        """Загрузить зоны из файла"""
        try:
            if os.path.exists(ZONES_CONFIG_FILE):
                with open(ZONES_CONFIG_FILE, 'r', encoding='utf-8') as f:
                    self.zones = json.load(f)
                print(f"[Zones] Загружено зон: {len(self.zones)}")
            else:
                print("[Zones] Файл зон не найден")
        except Exception as e:
            print(f"[Zones] Ошибка загрузки: {e}")
            self.zones = []
    
    def _save_zones(self):
        """Сохранить зоны в файл"""
        try:
            with open(ZONES_CONFIG_FILE, 'w', encoding='utf-8') as f:
                json.dump(self.zones, f, indent=2)
            print(f"[Zones] Сохранено зон: {len(self.zones)}")
        except Exception as e:
            print(f"[Zones] Ошибка сохранения: {e}")
    
    def _scan_sounds(self):
        """Сканировать папку sounds на наличие аудиофайлов"""
        patterns = ["*.wav", "*.mp3", "*.ogg", "*.aiff"]
        self.available_sounds = []
        for pattern in patterns:
            files = glob.glob(os.path.join(SOUNDS_DIR, pattern))
            self.available_sounds.extend(files)
        self.available_sounds = list(set(self.available_sounds))
        print(f"[Sound] Найдено звуковых файлов: {len(self.available_sounds)}")
    
    def _open_camera(self):
        """Открыть камеру"""
        try:
            # Пробуем открыть первую доступную камеру
            self.cap = cv2.VideoCapture(0)
            if not self.cap.isOpened():
                print("[Camera] Не удалось открыть камеру 0, пробуем другие...")
                for i in range(1, 5):
                    self.cap = cv2.VideoCapture(i)
                    if self.cap.isOpened():
                        print(f"[Camera] Открыта камера {i}")
                        break
                
            if not self.cap.isOpened():
                raise RuntimeError("Не удалось открыть ни одну камеру")
            
            # Получаем разрешение камеры
            self.frame_width = int(self.cap.get(cv2.CAP_PROP_FRAME_WIDTH))
            self.frame_height = int(self.cap.get(cv2.CAP_PROP_FRAME_HEIGHT))
            print(f"[Camera] Разрешение: {self.frame_width}x{self.frame_height}")
            
            # Устанавливаем буферизацию
            self.cap.set(cv2.CAP_PROP_BUFFERSIZE, 1)
            
        except Exception as e:
            print(f"[Camera] Критическая ошибка: {e}")
            # Создаем фиктивную камеру для демонстрации
            self.cap = None
            self.frame_width = 640
            self.frame_height = 480
    
    def _init_background_subtractor(self):
        """Инициализировать вычитатель фона"""
        try:
            self.back_sub = cv2.createBackgroundSubtractorMOG2(
                history=500,
                varThreshold=self.config["sensitivity"],
                detectShadows=True
            )
            print("[BG] Вычитатель фона инициализирован")
        except Exception as e:
            print(f"[BG] Ошибка инициализации: {e}")
            self.back_sub = None
    
    def _reset_background(self):
        """Принудительный сброс фона"""
        if self.back_sub is not None:
            self.back_sub = cv2.createBackgroundSubtractorMOG2(
                history=500,
                varThreshold=self.config["sensitivity"],
                detectShadows=True
            )
            self.bg_reset_required = False
            print("[BG] Фон сброшен")
    
    def _init_logging(self):
        """Инициализировать логирование"""
        try:
            self.log_file = open(ALERTS_LOG_FILE, 'a', encoding='utf-8')
            self._log_event("=== DoorGuard запущен ===")
        except Exception as e:
            print(f"[Log] Ошибка инициализации логов: {e}")
            self.log_file = None
    
    def _log_event(self, message):
        """Записать событие в лог"""
        timestamp = datetime.datetime.now().strftime("%Y-%m-%d %H:%M:%S")
        log_entry = f"[{timestamp}] {message}\n"
        print(log_entry.strip())
        
        if self.log_file:
            try:
                self.log_file.write(log_entry)
                self.log_file.flush()
            except Exception:
                pass
    
    def _mouse_callback(self, event, x, y, flags, param):
        """Обработчик событий мыши для рисования зон"""
        if self.mode != MODE_SETUP:
            return
        
        if event == cv2.EVENT_LBUTTONDOWN:
            self.drawing = True
            self.current_zone_start = (x, y)
            self.current_zone_end = (x, y)
        
        elif event == cv2.EVENT_MOUSEMOVE:
            if self.drawing:
                self.current_zone_end = (x, y)
        
        elif event == cv2.EVENT_LBUTTONUP:
            if self.drawing:
                self.drawing = False
                self.current_zone_end = (x, y)
                
                # Преобразуем в нормализованные координаты
                x1 = min(self.current_zone_start[0], self.current_zone_end[0]) / self.frame_width
                y1 = min(self.current_zone_start[1], self.current_zone_end[1]) / self.frame_height
                x2 = max(self.current_zone_start[0], self.current_zone_end[0]) / self.frame_width
                y2 = max(self.current_zone_start[1], self.current_zone_end[1]) / self.frame_height
                
                # Добавляем зону если она достаточно большая
                if abs(x2 - x1) > 0.05 and abs(y2 - y1) > 0.05:
                    self.zones.append((x1, y1, x2, y2))
                    print(f"[Zone] Добавлена зона: ({x1:.2f}, {y1:.2f}) - ({x2:.2f}, {y2:.2f})")
                
                self.current_zone_start = None
                self.current_zone_end = None
    
    def _get_scaled_coords(self, nx, ny, frame_w, frame_h):
        """Преобразовать нормализованные координаты в пиксели для текущего кадра"""
        return int(nx * frame_w), int(ny * frame_h)
    
    def _check_motion_in_zone(self, mask, zone):
        """Проверить наличие движения в зоне"""
        if self.back_sub is None or mask is None:
            return False
        
        h, w = mask.shape[:2]
        x1, y1, x2, y2 = zone
        
        # Преобразуем нормализованные координаты в пиксели
        px1, py1 = int(x1 * w), int(y1 * h)
        px2, py2 = int(x2 * w), int(y2 * h)
        
        # Ограничиваем координаты
        px1, py1 = max(0, px1), max(0, py1)
        px2, py2 = min(w, px2), min(h, py2)
        
        if px2 <= px1 or py2 <= py1:
            return False
        
        # Вырезаем область зоны из маски
        zone_mask = mask[py1:py2, px1:px2]
        
        # Считаем количество белых пикселей
        white_pixels = cv2.countNonZero(zone_mask)
        zone_area = (px2 - px1) * (py2 - py1)
        
        if zone_area == 0:
            return False
        
        fill_ratio = white_pixels / zone_area
        
        return fill_ratio > self.config["zone_fill_threshold"]
    
    def _trigger_alert(self, zone_idx=None, fake=False):
        """Сработать тревогу"""
        current_time = time.time()
        
        # Проверка кулдауна
        if current_time - self.last_alert_time < self.config["alert_cooldown"]:
            return
        
        self.last_alert_time = current_time
        self.alert_count += 1
        
        if fake:
            self._log_event(f"⚠ ЛОЖНАЯ ТРЕВОГА (событие игры)")
        else:
            zone_info = f" в зоне {zone_idx + 1}" if zone_idx is not None else ""
            self._log_event(f"🚨 ТРЕВОГА! Обнаружено движение{zone_info}")
        
        # Воспроизведение звука
        if self.sound_enabled and not fake:
            self._play_alert_sound()
        
        # В режиме игры требуется сброс фона
        if self.mode == MODE_GAME:
            self.bg_reset_required = True
    
    def _play_alert_sound(self):
        """Воспроизвести звук тревоги"""
        sound_path = self.config.get("selected_sound", "")
        
        if sound_path and os.path.exists(sound_path):
            self.sound_player.play(sound_path)
        elif self.available_sounds:
            self.sound_player.play(self.available_sounds[0])
        else:
            self.sound_player.play_system_beep()
    
    def _trigger_random_event(self):
        """Запустить случайное событие (режим игры)"""
        events = [
            self._event_fake_alarm,
            self._event_camera_glitch,
            self._event_shadow,
            self._event_whisper,
            self._event_sensitivity_spike
        ]
        
        event = random.choice(events)
        event()
    
    def _event_fake_alarm(self):
        """Ложная тревога"""
        self._log_event("🎭 СОБЫТИЕ: Ложная тревога")
        self._trigger_alert(fake=True)
    
    def _event_camera_glitch(self):
        """Глитч камеры"""
        self._log_event("📺 СОБЫТИЕ: Глитч камеры")
        # Эффект будет применен при отрисовке
    
    def _event_shadow(self):
        """Тень"""
        self._log_event("👤 СОБЫТИЕ: Подозрительная тень")
        self._trigger_alert(fake=True)
    
    def _event_whisper(self):
        """Шепот"""
        self._log_event("🔊 СОБЫТИЕ: Звук шепота")
        self.sound_player.play_system_beep()
    
    def _event_sensitivity_spike(self):
        """Скачок чувствительности"""
        self._log_event("📈 СОБЫТИЕ: Скачок чувствительности")
        if self.back_sub:
            self.original_sensitivity = self.config["sensitivity"]
            # Временно повышаем чувствительность
            self.back_sub.setVarThreshold(self.config["sensitivity"] * 0.5)
            
            # Возвращаем через 5 секунд
            def reset():
                time.sleep(5)
                if self.back_sub and self.original_sensitivity:
                    self.back_sub.setVarThreshold(self.original_sensitivity)
            
            threading.Thread(target=reset, daemon=True).start()
    
    def _apply_glitch_effect(self, frame):
        """Применить эффект глитча к кадру"""
        h, w = frame.shape[:2]
        
        # Случайные горизонтальные полосы
        num_bands = random.randint(3, 8)
        glitched = frame.copy()
        
        for _ in range(num_bands):
            y = random.randint(0, h - 10)
            band_height = random.randint(5, 30)
            offset = random.randint(-50, 50)
            
            y_end = min(y + band_height, h)
            
            # Смещаем полосу
            if offset > 0:
                glitched[y:y_end, offset:w] = frame[y:y_end, :w-offset].copy()
            else:
                glitched[y:y_end, :w+offset] = frame[y:y_end, -offset:].copy()
        
        # Цветовой сдвиг
        if random.random() > 0.5:
            channel = random.randint(0, 2)
            glitched[:, :, channel] = np.roll(glitched[:, :, channel], random.randint(-10, 10), axis=0)
        
        return glitched
    
    def _draw_ui(self, frame, status_text):
        """Нарисовать интерфейс поверх кадра"""
        h, w = frame.shape[:2]
        
        # Полупрозрачная панель статуса
        panel_x = 10
        panel_y = h - 220
        panel_w = 320
        panel_h = 210
        
        # Рисуем фон панели
        overlay = frame.copy()
        cv2.rectangle(overlay, (panel_x, panel_y), (panel_x + panel_w, panel_y + panel_h), (0, 0, 0), -1)
        cv2.addWeighted(overlay, 0.7, frame, 0.3, 0, frame)
        
        # Рамка панели
        cv2.rectangle(frame, (panel_x, panel_y), (panel_x + panel_w, panel_y + panel_h), (100, 100, 100), 1)
        
        # Текст статуса
        font = cv2.FONT_HERSHEY_SIMPLEX
        font_scale = 0.55
        line_height = 25
        text_color = (200, 200, 200)
        
        start_y = panel_y + 25
        
        lines = [
            f"DoorGuard v{VERSION}",
            f"Режим: {self.mode}",
            f"Статус: {'Тревога!' if self.bg_reset_required else 'ОК'}",
            f"Зоны: {len(self.zones)}",
            f"Чувствительность: {self.config['sensitivity']:.1f}",
            f"Тревог: {self.alert_count}",
            f"Звук: {'ON' if self.sound_enabled else 'OFF'}",
            f"События: {'ON' if self.random_events_enabled else 'OFF'}"
        ]
        
        for i, line in enumerate(lines):
            y = start_y + i * line_height
            cv2.putText(frame, line, (panel_x + 10, y), font, font_scale, text_color, 1, cv2.LINE_AA)
        
        # Подсказки по горячим клавишам (верхний правый угол)
        hints_y = 20
        hints = "Q-выход | M-режим | F-экран | P-настройки | R-сброс"
        cv2.putText(frame, hints, (w - 450, hints_y), font, 0.45, (150, 150, 150), 1, cv2.LINE_AA)
        
        # Режим SETUP - подсказка
        if self.mode == MODE_SETUP:
            setup_hints = "ЛКМ-рисовать | D-удалить | C-очистить | S-сохранить"
            cv2.putText(frame, setup_hints, (w - 420, hints_y + 20), font, 0.45, (100, 255, 100), 1, cv2.LINE_AA)
    
    def _draw_zones(self, frame, alert_zone=None):
        """Нарисовать зоны на кадре"""
        h, w = frame.shape[:2]
        
        for i, zone in enumerate(self.zones):
            x1, y1 = self._get_scaled_coords(zone[0], zone[1], w, h)
            x2, y2 = self._get_scaled_coords(zone[2], zone[3], w, h)
            
            # Цвет зоны
            if i == alert_zone:
                color = (0, 0, 255)  # Красный для тревоги
                thickness = 3
            else:
                color = (0, 255, 0)  # Зеленый обычный
                thickness = 2
            
            cv2.rectangle(frame, (x1, y1), (x2, y2), color, thickness)
            
            # Номер зоны
            cv2.putText(frame, f"Z{i+1}", (x1 + 5, y1 + 20), 
                       cv2.FONT_HERSHEY_SIMPLEX, 0.5, color, 1, cv2.LINE_AA)
        
        # Текущая рисуемая зона
        if self.drawing and self.current_zone_start and self.current_zone_end:
            cv2.rectangle(frame, self.current_zone_start, self.current_zone_end, (255, 255, 0), 2)
    
    def _process_frame(self, frame):
        """Обработать кадр и вернуть результат"""
        if frame is None:
            # Создаем черный кадр если камера недоступна
            frame = np.zeros((self.frame_height, self.frame_width, 3), dtype=np.uint8)
            cv2.putText(frame, "CAMERA NOT AVAILABLE", (50, self.frame_height // 2),
                       cv2.FONT_HERSHEY_SIMPLEX, 1, (0, 0, 255), 2)
            return frame, None
        
        # Масштабируем кадр для отображения если нужно
        display_frame = frame.copy()
        
        # Детекция движения
        motion_detected = False
        alert_zone = None
        self.motion_mask = None
        
        if self.back_sub is not None and self.mode in [MODE_GUARD, MODE_GAME]:
            # Применяем вычитание фона
            self.motion_mask = self.back_sub.apply(frame)
            
            # Морфологические операции для очистки шума
            kernel = cv2.getStructuringElement(cv2.MORPH_ELLIPSE, (3, 3))
            self.motion_mask = cv2.morphologyEx(self.motion_mask, cv2.MORPH_OPEN, kernel)
            self.motion_mask = cv2.dilate(self.motion_mask, kernel, iterations=2)
            
            # Проверяем зоны
            for i, zone in enumerate(self.zones):
                if self._check_motion_in_zone(self.motion_mask, zone):
                    motion_detected = True
                    alert_zone = i
                    self._trigger_alert(zone_idx=i)
                    break
            
            # Находим контуры для визуализации
            contours, _ = cv2.findContours(self.motion_mask, cv2.RETR_EXTERNAL, cv2.CHAIN_APPROX_SIMPLE)
            
            # Рисуем контуры с минимальной площадью
            for contour in contours:
                if cv2.contourArea(contour) > self.config["contour_area_threshold"]:
                    x, y, w, h = cv2.boundingRect(contour)
                    cv2.rectangle(display_frame, (x, y), (x + w, y + h), (0, 255, 255), 2)
        
        # Режим игры - случайные события
        if self.mode == MODE_GAME and self.random_events_enabled:
            current_time = time.time()
            
            if not self.event_active and current_time >= self.next_event_time:
                self._trigger_random_event()
                # Планируем следующее событие
                interval = random.uniform(
                    self.config["min_event_interval"],
                    self.config["max_event_interval"]
                )
                self.next_event_time = current_time + interval
        
        # Наложение маски
        if self.mask_overlay and self.motion_mask is not None:
            # Конвертируем маску в цветную
            mask_color = cv2.cvtColor(self.motion_mask, cv2.COLOR_GRAY2BGR)
            # Накладываем с прозрачностью
            display_frame = cv2.addWeighted(display_frame, 0.7, mask_color, 0.3, 0)
        
        # Эффект глитча
        if self.mode == MODE_GAME and random.random() < 0.02:  # 2% шанс
            display_frame = self._apply_glitch_effect(display_frame)
        
        # Рисуем зоны
        self._draw_zones(display_frame, alert_zone)
        
        # Индикатор необходимости сброса фона
        if self.bg_reset_required:
            cv2.putText(display_frame, "PRESS R TO RESET BACKGROUND", 
                       (display_frame.shape[1] // 2 - 200, 50),
                       cv2.FONT_HERSHEY_SIMPLEX, 1, (0, 0, 255), 3, cv2.LINE_AA)
        
        # Рисуем UI
        status = "ALERT" if self.bg_reset_required else "MONITORING"
        self._draw_ui(display_frame, status)
        
        return display_frame, self.motion_mask
    
    def _open_settings_window(self):
        """Открыть окно настроек"""
        settings_win = tk.Tk()
        settings_win.title("DoorGuard - Настройки")
        settings_win.geometry("500x600")
        settings_win.resizable(True, True)
        
        # Делаем модальным (по возможности)
        settings_win.transient()
        settings_win.grab_set()
        
        # Создаем вкладки
        notebook = ttk.Notebook(settings_win)
        notebook.pack(fill='both', expand=True, padx=10, pady=10)
        
        # Вкладка "Основные"
        main_frame = ttk.Frame(notebook)
        notebook.add(main_frame, text="Основные")
        
        # Вкладка "Звук"
        sound_frame = ttk.Frame(notebook)
        notebook.add(sound_frame, text="Звук")
        
        # Вкладка "События"
        event_frame = ttk.Frame(notebook)
        notebook.add(event_frame, text="События")
        
        # ==================== ОСНОВНЫЕ НАСТРОЙКИ ====================
        
        row = 0
        
        # Чувствительность
        ttk.Label(main_frame, text="Чувствительность (varThreshold):").grid(row=row, column=0, sticky='w', pady=5)
        sens_var = tk.DoubleVar(value=self.config["sensitivity"])
        sens_slider = ttk.Scale(main_frame, from_=5, to=50, variable=sens_var, orient='horizontal', length=300)
        sens_slider.grid(row=row, column=1, padx=10, pady=5)
        sens_label = ttk.Label(main_frame, text=f"{self.config['sensitivity']:.1f}")
        sens_label.grid(row=row, column=2)
        
        def update_sens(val):
            sens_label.config(text=f"{float(val):.1f}")
        sens_slider.config(command=update_sens)
        row += 1
        
        # Порог площади контура
        ttk.Label(main_frame, text="Мин. площадь контура:").grid(row=row, column=0, sticky='w', pady=5)
        area_var = tk.IntVar(value=self.config["contour_area_threshold"])
        area_slider = ttk.Scale(main_frame, from_=100, to=5000, variable=area_var, orient='horizontal', length=300)
        area_slider.grid(row=row, column=1, padx=10, pady=5)
        area_label = ttk.Label(main_frame, text=f"{self.config['contour_area_threshold']}")
        area_label.grid(row=row, column=2)
        
        def update_area(val):
            area_label.config(text=f"{int(float(val))}")
        area_slider.config(command=update_area)
        row += 1
        
        # Заполнение зоны
        ttk.Label(main_frame, text="Порог заполнения зоны (%):").grid(row=row, column=0, sticky='w', pady=5)
        fill_var = tk.DoubleVar(value=self.config["zone_fill_threshold"] * 100)
        fill_slider = ttk.Scale(main_frame, from_=1, to=50, variable=fill_var, orient='horizontal', length=300)
        fill_slider.grid(row=row, column=1, padx=10, pady=5)
        fill_label = ttk.Label(main_frame, text=f"{self.config['zone_fill_threshold'] * 100:.0f}%")
        fill_label.grid(row=row, column=2)
        
        def update_fill(val):
            fill_label.config(text=f"{float(val):.0f}%")
        fill_slider.config(command=update_fill)
        row += 1
        
        # Кулдаун
        ttk.Label(main_frame, text="Кулдаун тревоги (сек):").grid(row=row, column=0, sticky='w', pady=5)
        cooldown_var = tk.DoubleVar(value=self.config["alert_cooldown"])
        cooldown_slider = ttk.Scale(main_frame, from_=1, to=30, variable=cooldown_var, orient='horizontal', length=300)
        cooldown_slider.grid(row=row, column=1, padx=10, pady=5)
        cooldown_label = ttk.Label(main_frame, text=f"{self.config['alert_cooldown']:.1f}")
        cooldown_label.grid(row=row, column=2)
        
        def update_cooldown(val):
            cooldown_label.config(text=f"{float(val):.1f}")
        cooldown_slider.config(command=update_cooldown)
        row += 1
        
        # Наложение маски
        mask_var = tk.BooleanVar(value=self.mask_overlay)
        ttk.Checkbutton(main_frame, text="Наложение маски на видео", variable=mask_var).grid(row=row, column=0, columnspan=3, sticky='w', pady=10)
        row += 1
        
        # ==================== НАСТРОЙКИ ЗВУКА ====================
        
        row = 0
        
        # Включить звук
        sound_en_var = tk.BooleanVar(value=self.sound_enabled)
        ttk.Checkbutton(sound_frame, text="Включить звук", variable=sound_en_var).grid(row=row, column=0, columnspan=2, sticky='w', pady=10)
        row += 1
        
        # Выбор звука
        ttk.Label(sound_frame, text="Выберите звук:").grid(row=row, column=0, sticky='w', pady=5)
        sound_listbox = tk.Listbox(sound_frame, height=8, width=50)
        sound_listbox.grid(row=row, column=0, columnspan=2, padx=10, pady=5)
        
        for sound in self.available_sounds:
            sound_listbox.insert(tk.END, os.path.basename(sound))
        
        if self.config.get("selected_sound", ""):
            try:
                idx = self.available_sounds.index(self.config["selected_sound"])
                sound_listbox.selection_set(idx)
                sound_listbox.activate(idx)
            except ValueError:
                pass
        
        row += 1
        
        # Кнопка теста звука
        def test_sound():
            selection = sound_listbox.curselection()
            if selection:
                idx = selection[0]
                self.sound_player.play(self.available_sounds[idx])
            else:
                self.sound_player.play_system_beep()
        
        ttk.Button(sound_frame, text="Тест звука", command=test_sound).grid(row=row, column=0, pady=10)
        row += 1
        
        # ==================== НАСТРОЙКИ СОБЫТИЙ ====================
        
        row = 0
        
        # Случайные события
        events_en_var = tk.BooleanVar(value=self.random_events_enabled)
        ttk.Checkbutton(event_frame, text="Случайные события (режим игры)", variable=events_en_var).grid(row=row, column=0, columnspan=2, sticky='w', pady=10)
        row += 1
        
        # Мин интервал
        ttk.Label(event_frame, text="Мин. интервал событий (сек):").grid(row=row, column=0, sticky='w', pady=5)
        min_int_var = tk.DoubleVar(value=self.config["min_event_interval"])
        min_int_slider = ttk.Scale(event_frame, from_=1, to=30, variable=min_int_var, orient='horizontal', length=300)
        min_int_slider.grid(row=row, column=1, padx=10, pady=5)
        min_int_label = ttk.Label(event_frame, text=f"{self.config['min_event_interval']:.1f}")
        min_int_label.grid(row=row, column=2)
        
        def update_min_int(val):
            min_int_label.config(text=f"{float(val):.1f}")
        min_int_slider.config(command=update_min_int)
        row += 1
        
        # Макс интервал
        ttk.Label(event_frame, text="Макс. интервал событий (сек):").grid(row=row, column=0, sticky='w', pady=5)
        max_int_var = tk.DoubleVar(value=self.config["max_event_interval"])
        max_int_slider = ttk.Scale(event_frame, from_=5, to=120, variable=max_int_var, orient='horizontal', length=300)
        max_int_slider.grid(row=row, column=1, padx=10, pady=5)
        max_int_label = ttk.Label(event_frame, text=f"{self.config['max_event_interval']:.1f}")
        max_int_label.grid(row=row, column=2)
        
        def update_max_int(val):
            max_int_label.config(text=f"{float(val):.1f}")
        max_int_slider.config(command=update_max_int)
        row += 1
        
        # ==================== КНОПКИ ====================
        
        def apply_settings():
            # Сохраняем настройки
            self.config["sensitivity"] = sens_var.get()
            self.config["contour_area_threshold"] = int(area_var.get())
            self.config["zone_fill_threshold"] = fill_var.get() / 100
            self.config["alert_cooldown"] = cooldown_var.get()
            self.config["min_event_interval"] = min_int_var.get()
            self.config["max_event_interval"] = max_int_var.get()
            
            self.mask_overlay = mask_var.get()
            self.sound_enabled = sound_en_var.get()
            self.random_events_enabled = events_en_var.get()
            
            # Выбранный звук
            selection = sound_listbox.curselection()
            if selection:
                self.config["selected_sound"] = self.available_sounds[selection[0]]
            
            # Обновляем чувствительность вычитателя фона
            if self.back_sub:
                self.back_sub.setVarThreshold(self.config["sensitivity"])
            
            # Сохраняем конфиг
            self._save_config()
            
            messagebox.showinfo("Настройки", "Настройки применены и сохранены!")
            settings_win.destroy()
        
        # Кнопки внизу главной вкладки
        btn_frame = ttk.Frame(main_frame)
        btn_frame.grid(row=row+10, column=0, columnspan=3, pady=20)
        
        ttk.Button(btn_frame, text="Применить", command=apply_settings).pack(side='left', padx=10)
        ttk.Button(btn_frame, text="Отмена", command=settings_win.destroy).pack(side='left', padx=10)
        
        # Запускаем цикл Tkinter
        settings_win.mainloop()
    
    def run(self):
        """Главный цикл приложения"""
        print(f"\n{'='*50}")
        print(f"DoorGuard v{VERSION} запущен")
        print(f"Режим по умолчанию: {self.mode}")
        print(f"Нажмите 'M' для смены режима")
        print(f"Нажмите 'Q' для выхода")
        print(f"{'='*50}\n")
        
        while self.running:
            try:
                # Чтение кадра
                if self.cap is not None and self.cap.isOpened():
                    ret, frame = self.cap.read()
                    if not ret:
                        frame = None
                else:
                    frame = None
                
                # Обработка кадра
                display_frame, motion_mask = self._process_frame(frame)
                
                # Показываем основной кадр
                cv2.imshow(self.main_window, display_frame)
                
                # Показываем окно маски если включено
                if self.show_mask_window and motion_mask is not None:
                    cv2.imshow(self.mask_window, motion_mask)
                else:
                    cv2.destroyWindow(self.mask_window)
                
                # Обработка клавиш
                key = cv2.waitKey(1) & 0xFF
                
                if key == ord('q'):
                    self.running = False
                    break
                
                elif key == ord('m'):
                    # Смена режима
                    modes = [MODE_SETUP, MODE_GUARD, MODE_GAME]
                    current_idx = modes.index(self.mode)
                    self.mode = modes[(current_idx + 1) % len(modes)]
                    print(f"[Mode] Переключен режим: {self.mode}")
                    
                    # Сбрасываем фон при переходе в режим охраны
                    if self.mode in [MODE_GUARD, MODE_GAME]:
                        self._reset_background()
                
                elif key == ord('f'):
                    # Полный экран
                    self.fullscreen = not self.fullscreen
                    if self.fullscreen:
                        cv2.setWindowProperty(self.main_window, cv2.WND_PROP_FULLSCREEN, cv2.WINDOW_FULLSCREEN)
                    else:
                        cv2.setWindowProperty(self.main_window, cv2.WND_PROP_FULLSCREEN, cv2.WINDOW_NORMAL)
                    print(f"[Display] Полный экран: {self.fullscreen}")
                
                elif key == ord('p'):
                    # Открыть настройки
                    self._open_settings_window()
                
                elif key == ord('r'):
                    # Сброс фона
                    self._reset_background()
                
                elif key == ord('o'):
                    # Наложение маски
                    self.mask_overlay = not self.mask_overlay
                    print(f"[Overlay] Наложение маски: {self.mask_overlay}")
                
                elif key == ord('v'):
                    # Окно маски
                    self.show_mask_window = not self.show_mask_window
                    print(f"[Mask] Окно маски: {self.show_mask_window}")
                
                elif key == ord('z'):
                    # Звук
                    self.sound_enabled = not self.sound_enabled
                    print(f"[Sound] Звук: {self.sound_enabled}")
                
                elif key == ord('e'):
                    # Случайные события
                    self.random_events_enabled = not self.random_events_enabled
                    print(f"[Events] Случайные события: {self.random_events_enabled}")
                
                # Клавиши только для режима SETUP
                if self.mode == MODE_SETUP:
                    if key == ord('d'):
                        # Удалить последнюю зону
                        if self.zones:
                            self.zones.pop()
                            print(f"[Zone] Удалена зона. Осталось: {len(self.zones)}")
                    
                    elif key == ord('c'):
                        # Очистить все зоны
                        self.zones = []
                        print("[Zone] Все зоны очищены")
                    
                    elif key == ord('s'):
                        # Сохранить зоны
                        self._save_zones()
                
            except KeyboardInterrupt:
                print("\n[Exit] Прервано пользователем")
                self.running = False
                break
            
            except Exception as e:
                print(f"[Error] Ошибка в главном цикле: {e}")
                time.sleep(0.1)
        
        # Завершение работы
        self._cleanup()
    
    def _cleanup(self):
        """Очистка ресурсов"""
        print("\n[Cleanup] Завершение работы...")
        
        if self.log_file:
            try:
                self._log_event("=== DoorGuard остановлен ===")
                self.log_file.close()
            except Exception:
                pass
        
        if self.cap is not None:
            self.cap.release()
        
        cv2.destroyAllWindows()
        
        print("[Cleanup] Готово")


# ============================================================================
# ТОЧКА ВХОДА
# ============================================================================

def main():
    """Точка входа в приложение"""
    try:
        app = DoorGuardApp()
        app.run()
    except Exception as e:
        print(f"[Fatal] Критическая ошибка: {e}")
        import traceback
        traceback.print_exc()
    finally:
        print("\nDoorGuard завершен")


if __name__ == "__main__":
    main()
