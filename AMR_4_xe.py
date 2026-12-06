"""Mô phỏng 4 xe AMR trên bản đồ 50 × 50.

1. Quản lý đơn hàng và phân công nhiệm vụ thông minh.
2. Tìm kiếm đường đi ngắn nhất và điều phối lưu thông không xung đột.
3. Điều hướng vận hành và phối hợp tránh va chạm thời gian thực.
4. Giám sát năng lượng và điều phối sạc tự động.

Chạy giao diện: python AMR_4_xe_hoc_hoi_an_toan_hon.py
Kiểm thử: python AMR_4_xe_hoc_hoi_an_toan_hon.py --check"""


from __future__ import annotations

import json
import math
import os
from pathlib import Path
from tempfile import NamedTemporaryFile
from argparse import ArgumentParser
from collections import defaultdict, deque
from dataclasses import dataclass
from heapq import heappop, heappush
from itertools import count
from random import Random
from time import perf_counter
from typing import Callable, Dict, List, Optional, Set, Tuple


# Chức năng 2. Bản đồ kho, BFS và Cooperative A*.

MAP_SCALE = 3  # Hệ số tọa độ gốc 150x150 đã đổi về 50x50 (1 ô = 3 ô cũ)


WIDTH, HEIGHT = 50, 50


SHELVES: List[Tuple[int, int, int, int]] = [
    # Bản đồ mới (ảnh 3): tường gom theo hàng, tọa độ ô 50x50 (y tăng lên trên)
    (0, 0, 50, 1),
    (0, 1, 2, 1),
    (37, 1, 3, 1),
    (48, 1, 2, 1),
    (0, 2, 1, 1),
    (37, 2, 2, 1),
    (49, 2, 1, 1),
    (0, 3, 1, 1),
    (37, 3, 2, 1),
    (49, 3, 1, 1),
    (0, 4, 1, 1),
    (12, 4, 7, 1),
    (23, 4, 1, 1),
    (25, 4, 1, 1),
    (29, 4, 2, 1),
    (33, 4, 2, 1),
    (37, 4, 2, 1),
    (49, 4, 1, 1),
    (0, 5, 1, 1),
    (12, 5, 7, 1),
    (23, 5, 3, 1),
    (30, 5, 1, 1),
    (33, 5, 1, 1),
    (37, 5, 2, 1),
    (42, 5, 4, 1),
    (49, 5, 1, 1),
    (0, 6, 1, 1),
    (8, 6, 2, 1),
    (11, 6, 1, 1),
    (17, 6, 2, 1),
    (22, 6, 5, 1),
    (30, 6, 4, 1),
    (37, 6, 2, 1),
    (42, 6, 4, 1),
    (49, 6, 1, 1),
    (0, 7, 1, 1),
    (7, 7, 1, 1),
    (10, 7, 1, 1),
    (17, 7, 2, 1),
    (22, 7, 1, 1),
    (24, 7, 1, 1),
    (26, 7, 1, 1),
    (29, 7, 1, 1),
    (31, 7, 2, 1),
    (34, 7, 1, 1),
    (37, 7, 2, 1),
    (42, 7, 2, 1),
    (49, 7, 1, 1),
    (0, 8, 1, 1),
    (6, 8, 1, 1),
    (11, 8, 1, 1),
    (17, 8, 2, 1),
    (22, 8, 5, 1),
    (30, 8, 4, 1),
    (37, 8, 2, 1),
    (42, 8, 2, 1),
    (49, 8, 1, 1),
    (0, 9, 1, 1),
    (5, 9, 1, 1),
    (8, 9, 2, 1),
    (12, 9, 1, 1),
    (17, 9, 2, 1),
    (24, 9, 1, 1),
    (31, 9, 2, 1),
    (37, 9, 2, 1),
    (43, 9, 2, 1),
    (49, 9, 1, 1),
    (0, 10, 1, 1),
    (4, 10, 1, 1),
    (7, 10, 1, 1),
    (10, 10, 1, 1),
    (13, 10, 1, 1),
    (17, 10, 2, 1),
    (38, 10, 2, 1),
    (44, 10, 2, 1),
    (49, 10, 1, 1),
    (0, 11, 1, 1),
    (5, 11, 1, 1),
    (12, 11, 1, 1),
    (17, 11, 2, 1),
    (39, 11, 2, 1),
    (45, 11, 2, 1),
    (49, 11, 1, 1),
    (0, 12, 1, 1),
    (6, 12, 1, 1),
    (11, 12, 1, 1),
    (17, 12, 2, 1),
    (21, 12, 3, 1),
    (25, 12, 3, 1),
    (40, 12, 2, 1),
    (46, 12, 2, 1),
    (49, 12, 1, 1),
    (0, 13, 1, 1),
    (7, 13, 1, 1),
    (10, 13, 1, 1),
    (15, 13, 4, 1),
    (21, 13, 1, 1),
    (25, 13, 1, 1),
    (27, 13, 1, 1),
    (33, 13, 2, 1),
    (41, 13, 2, 1),
    (47, 13, 3, 1),
    (0, 14, 1, 1),
    (8, 14, 2, 1),
    (15, 14, 4, 1),
    (21, 14, 3, 1),
    (25, 14, 3, 1),
    (32, 14, 3, 1),
    (42, 14, 2, 1),
    (48, 14, 2, 1),
    (0, 15, 1, 1),
    (12, 15, 5, 1),
    (23, 15, 1, 1),
    (25, 15, 1, 1),
    (31, 15, 3, 1),
    (43, 15, 2, 1),
    (49, 15, 1, 1),
    (0, 16, 1, 1),
    (12, 16, 5, 1),
    (21, 16, 1, 1),
    (23, 16, 1, 1),
    (25, 16, 1, 1),
    (27, 16, 1, 1),
    (30, 16, 3, 1),
    (44, 16, 1, 1),
    (49, 16, 1, 1),
    (0, 17, 1, 1),
    (12, 17, 2, 1),
    (21, 17, 3, 1),
    (25, 17, 3, 1),
    (30, 17, 2, 1),
    (49, 17, 1, 1),
    (0, 18, 2, 1),
    (12, 18, 2, 1),
    (49, 18, 1, 1),
    (0, 19, 14, 1),
    (35, 19, 8, 1),
    (49, 19, 1, 1),
    (0, 20, 14, 1),
    (17, 20, 3, 1),
    (23, 20, 9, 1),
    (35, 20, 8, 1),
    (49, 20, 1, 1),
    (0, 21, 1, 1),
    (17, 21, 3, 1),
    (23, 21, 9, 1),
    (40, 21, 3, 1),
    (45, 21, 2, 1),
    (49, 21, 1, 1),
    (0, 22, 1, 1),
    (17, 22, 2, 1),
    (30, 22, 2, 1),
    (41, 22, 2, 1),
    (45, 22, 2, 1),
    (49, 22, 1, 1),
    (0, 23, 1, 1),
    (17, 23, 2, 1),
    (41, 23, 2, 1),
    (45, 23, 2, 1),
    (49, 23, 1, 1),
    (0, 24, 1, 1),
    (9, 24, 1, 1),
    (11, 24, 1, 1),
    (17, 24, 2, 1),
    (41, 24, 2, 1),
    (45, 24, 2, 1),
    (49, 24, 1, 1),
    (0, 25, 1, 1),
    (10, 25, 1, 1),
    (12, 25, 1, 1),
    (17, 25, 2, 1),
    (41, 25, 2, 1),
    (45, 25, 2, 1),
    (49, 25, 1, 1),
    (0, 26, 1, 1),
    (3, 26, 4, 1),
    (11, 26, 1, 1),
    (13, 26, 1, 1),
    (17, 26, 2, 1),
    (30, 26, 2, 1),
    (41, 26, 2, 1),
    (45, 26, 2, 1),
    (49, 26, 1, 1),
    (0, 27, 1, 1),
    (3, 27, 4, 1),
    (17, 27, 2, 1),
    (30, 27, 2, 1),
    (41, 27, 2, 1),
    (45, 27, 2, 1),
    (49, 27, 1, 1),
    (0, 28, 1, 1),
    (5, 28, 2, 1),
    (17, 28, 2, 1),
    (30, 28, 2, 1),
    (41, 28, 2, 1),
    (45, 28, 2, 1),
    (49, 28, 1, 1),
    (0, 29, 1, 1),
    (5, 29, 2, 1),
    (30, 29, 2, 1),
    (41, 29, 2, 1),
    (45, 29, 2, 1),
    (49, 29, 1, 1),
    (0, 30, 1, 1),
    (5, 30, 2, 1),
    (30, 30, 2, 1),
    (41, 30, 2, 1),
    (45, 30, 2, 1),
    (49, 30, 1, 1),
    (0, 31, 1, 1),
    (5, 31, 8, 1),
    (30, 31, 2, 1),
    (41, 31, 2, 1),
    (45, 31, 2, 1),
    (49, 31, 1, 1),
    (0, 32, 1, 1),
    (5, 32, 8, 1),
    (17, 32, 2, 1),
    (30, 32, 2, 1),
    (41, 32, 2, 1),
    (45, 32, 2, 1),
    (49, 32, 1, 1),
    (0, 33, 1, 1),
    (11, 33, 2, 1),
    (17, 33, 8, 1),
    (29, 33, 3, 1),
    (41, 33, 2, 1),
    (45, 33, 2, 1),
    (49, 33, 1, 1),
    (0, 34, 1, 1),
    (11, 34, 2, 1),
    (17, 34, 8, 1),
    (29, 34, 3, 1),
    (40, 34, 3, 1),
    (45, 34, 2, 1),
    (49, 34, 1, 1),
    (0, 35, 2, 1),
    (10, 35, 3, 1),
    (35, 35, 8, 1),
    (45, 35, 2, 1),
    (49, 35, 1, 1),
    (0, 36, 13, 1),
    (35, 36, 8, 1),
    (49, 36, 1, 1),
    (0, 37, 13, 1),
    (49, 37, 1, 1),
    (0, 38, 1, 1),
    (49, 38, 1, 1),
    (0, 39, 1, 1),
    (49, 39, 1, 1),
    (0, 40, 1, 1),
    (27, 40, 12, 1),
    (49, 40, 1, 1),
    (0, 41, 1, 1),
    (27, 41, 19, 1),
    (49, 41, 1, 1),
    (0, 42, 1, 1),
    (5, 42, 13, 1),
    (22, 42, 7, 1),
    (39, 42, 7, 1),
    (49, 42, 1, 1),
    (0, 43, 1, 1),
    (5, 43, 13, 1),
    (22, 43, 6, 1),
    (43, 43, 3, 1),
    (49, 43, 1, 1),
    (0, 44, 1, 1),
    (5, 44, 2, 1),
    (11, 44, 2, 1),
    (26, 44, 2, 1),
    (44, 44, 2, 1),
    (49, 44, 1, 1),
    (0, 45, 1, 1),
    (11, 45, 2, 1),
    (26, 45, 2, 1),
    (33, 45, 6, 1),
    (44, 45, 2, 1),
    (49, 45, 1, 1),
    (0, 46, 1, 1),
    (11, 46, 2, 1),
    (26, 46, 2, 1),
    (33, 46, 13, 1),
    (49, 46, 1, 1),
    (0, 47, 1, 1),
    (11, 47, 2, 1),
    (26, 47, 2, 1),
    (49, 47, 1, 1),
    (0, 48, 2, 1),
    (10, 48, 3, 1),
    (26, 48, 3, 1),
    (48, 48, 2, 1),
    (0, 49, 50, 1),
]


BASE_BLOCKED: Set[Tuple[int, int]] = {
    (x, y)
    for lx, by, w, h in SHELVES
    for x in range(lx, lx + w)
    for y in range(by, by + h)
}


STARTS: List[Tuple[int, int]] = [
    (13, 47), (16, 47), (19, 47), (22, 47)  # 4 ô đỗ nghỉ màu tím (bãi đỗ)
]


DEFAULT_CHARGING_SLOTS: List[Tuple[int, int]] = [(21, 29), (26, 29), (21, 25), (26, 25)]  # S1..S4 (ô xanh trên ảnh)


CHARGING_SLOTS: List[Tuple[int, int]] = list(DEFAULT_CHARGING_SLOTS)  # Có thể đổi bằng click


PICKUPS: List[Tuple[int, int]] = [(3, 48), (6, 48), (9, 47), (9, 45)]  # kho A, B, C, D (vạch cam)


PICKUP_PRODUCTS: List[str] = ["A", "B", "C", "D"]


PICKUP: Tuple[int, int] = PICKUPS[0]


DROPOFF_CANDIDATES: List[Tuple[int, int]] = [
    (30, 44), (8, 34), (47, 9), (13, 6)  # 4 điểm giao cố định (ô xanh lá trên ảnh)
]


DROPOFF_LAYOUTS = {
    "Bản đồ gốc": tuple(DROPOFF_CANDIDATES),
    "Bản đồ 2": ((16, 37), (39, 28), (6, 16), (34, 3)),
    "Bản đồ 3": ((40, 47), (12, 23), (34, 35), (22, 3)),
    "Bản đồ 4": ((37, 12), (4, 24), (46, 39), (19, 16)),
}


DEFAULT_LAYOUT = "Bản đồ gốc"


DROPOFF_PRODUCTS: List[str] = ["A", "B", "C", "D"]


C1_CELLS: Set[Tuple[int, int]] = set()  # bản đồ mới không có cửa C1


C2_CELLS: Set[Tuple[int, int]] = set()  # bản đồ mới không có cửa C2


for _pt in STARTS + CHARGING_SLOTS + PICKUPS + DROPOFF_CANDIDATES:
    BASE_BLOCKED.discard(_pt)


COLORS = ["#2563eb", "#ea580c", "#059669", "#7c3aed"]


SERVICE = 2


HORIZON = 560


CAPACITY = 8


STEP_SECONDS = 0.18


METERS_PER_CELL = 2


def manhattan(a: Tuple[int, int], b: Tuple[int, int]) -> int:
    return abs(a[0] - b[0]) + abs(a[1] - b[1])


def position_at(route: List[Tuple[int, int]], tick: int) -> Tuple[int, int]:
    return route[min(tick, len(route) - 1)]


def route_distance(route: List[Tuple[int, int]]) -> int:
    return sum(a != b for a, b in zip(route, route[1:]))


ROUTE_RETRY_TICKS = 6  # chờ bao nhiêu nhịp trước khi thử lập lại đường đã thất bại


AISLE_CELLS: Set[Tuple[int, int]] = {
    (x, y) for x in (16, 17) for y in range(24, 34) if (x, y) not in BASE_BLOCKED
}


MAX_PICKUP_CONSEC = 3


@dataclass
class Job:
    kind: str  # "pickup" | "dropoff" | "manual" | "charge"
    station: Optional[int]
    order_id: Optional[int]
    service_tick: int


class Reservations:
    def __init__(self):
        self.cells: Dict[int, Set[Tuple[int, int]]] = defaultdict(set)
        self.edges: Dict[int, Set[Tuple[Tuple[int, int], Tuple[int, int]]]] = defaultdict(set)
        self.tail: Dict[Tuple[int, int], int] = {}  # ô đỗ lâu dài -> tick bắt đầu bị chiếm

    def reserve(self, route: List[Tuple[int, int]], last_tick: int = HORIZON):
        n = min(len(route), min(last_tick, HORIZON) + 1)
        for tick in range(n):
            cell = route[tick]
            self.cells[tick].add(cell)
            if tick:
                self.edges[tick].add((route[tick - 1], cell))
        if last_tick >= HORIZON and len(route) - 1 <= HORIZON:
            end = route[-1]
            t0 = len(route) - 1
            if t0 < self.tail.get(end, t0 + 1):
                self.tail[end] = t0

    def occupied_at(self, cell: Tuple[int, int], tick: int) -> bool:
        return cell in self.cells[tick] or (cell in self.tail and self.tail[cell] <= tick)

    def allows(self, source: Tuple[int, int], target: Tuple[int, int], arrival: int) -> bool:
        return not self.occupied_at(target, arrival) and (target, source) not in self.edges[arrival]


def space_time_astar(
    start: Tuple[int, int],
    goal: Tuple[int, int],
    start_tick: int,
    reservations: Reservations,
    forbidden: Set[Tuple[int, int]],
    dwell: int,
    h_map: Dict[Tuple[int, int], int],
    park: bool = False,
    max_expansions: int = 25000,
    congestion_map: Optional[Dict[Tuple[int, int], float]] = None,
) -> List[Tuple[int, int]]:
    if park and reservations.occupied_at(goal, HORIZON):
        raise RuntimeError("Ô đích đang bị giữ chỗ.")
    if start in forbidden or goal in forbidden:
        raise RuntimeError("Điểm đầu hoặc đích nằm trong vùng cấm.")

    expansions = 0
    initial = (start, start_tick)
    sequence = count()
    h0 = h_map.get(start, manhattan(start, goal))
    queue = [(start_tick + h0, h0, 0, next(sequence), initial)]
    costs = {initial: 0.0}
    parents: Dict[Tuple[Tuple[int, int], int], Optional[Tuple[Tuple[int, int], int]]] = {initial: None}

    while queue:
        expansions += 1
        if expansions > max_expansions:
            break
        _, _, cost, _, state = heappop(queue)
        if cost != costs[state]:
            continue
        cell, tick = state
        if (
            cell == goal
            and tick + dwell <= HORIZON
            and all(reservations.allows(cell, cell, t) for t in range(tick + 1, HORIZON + 1 if park else tick + dwell + 1))
        ):
            route = []
            while state is not None:
                route.append(state[0])
                state = parents[state]
            return list(reversed(route)) + [goal] * dwell

        if tick >= HORIZON:
            continue

        x, y = cell
        arrival = tick + 1
        for target in ((x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1), cell):
            tx, ty = target
            next_state = (target, arrival)
            if not (0 <= tx < WIDTH and 0 <= ty < HEIGHT):
                continue
            if target in forbidden:
                continue
            if not reservations.allows(cell, target, arrival):
                continue
            penalty = 0.35 * min(5, congestion_map.get(target, 0)) if congestion_map and target != cell else 0.0
            new_cost = cost + 1.0 + penalty
            if new_cost >= costs.get(next_state, math.inf):
                continue
            costs[next_state] = new_cost
            parents[next_state] = state
            rem = h_map.get(target, manhattan(target, goal))
            heappush(queue, (new_cost + rem, rem, new_cost, next(sequence), next_state))

    raise RuntimeError(f"Không tìm được đường từ {start} đến {goal}.")


def compute_bfs_map(goal: Tuple[int, int], blocked: Set[Tuple[int, int]]) -> Dict[Tuple[int, int], int]:
    """Tính khoảng cách BFS 2D né tường/kệ để làm Heuristic chính xác cho CA*."""
    dists: Dict[Tuple[int, int], int] = {goal: 0}
    q = deque([goal])
    while q:
        cx, cy = q.popleft()
        nd = dists[(cx, cy)] + 1
        for nx, ny in ((cx + 1, cy), (cx - 1, cy), (cx, cy + 1), (cx, cy - 1)):
            if 0 <= nx < WIDTH and 0 <= ny < HEIGHT and (nx, ny) not in blocked and (nx, ny) not in dists:
                dists[(nx, ny)] = nd
                q.append((nx, ny))
    return dists


class TimDuong:
    def current_blocked(self, ) -> Set[Tuple[int, int]]:
        b = (set(BASE_BLOCKED) - self.user_remove) | self.user_add | self.temp_obstacles
        if self.c1_blocked:
            b |= C1_CELLS
        if self.c2_blocked:
            b |= C2_CELLS
        return b

    def get_bfs(self, goal: Tuple[int, int]) -> Dict[Tuple[int, int], int]:
        key = (goal, self.c1_blocked, self.c2_blocked)
        if key in self._bfs_cache:
            return self._bfs_cache[key]
        dists = compute_bfs_map(goal, self.current_blocked())
        self._bfs_cache[key] = dists
        return dists

    def make_route(self, index: int, target: Tuple[int, int], service: int = 0, return_home: bool = False):
        key = (index, target, service, return_home)
        t_fail = self._route_fail.get(key)
        if t_fail is not None and self.tick - t_fail < ROUTE_RETRY_TICKS:
            raise RuntimeError("Chờ thử lại đường.")
        try:
            return self._make_route_impl(index, target, service, return_home)
        except RuntimeError:
            self._route_fail[key] = self.tick
            raise

    def _make_route_impl(self, index: int, target: Tuple[int, int], service: int = 0, return_home: bool = False):
        robot = self.robots[index]
        blk = self.current_blocked()
        forbidden = blk | (set(STARTS) - {STARTS[index]})
        reservations = self._reservations_for(robot)
        if target in forbidden:
            raise RuntimeError("Ô đích bị chặn.")
        if not return_home and reservations.occupied_at(target, HORIZON):
            raise RuntimeError("Ô đích đã có xe giữ chỗ lâu dài.")
        route = space_time_astar(robot.route[0], target, 0, reservations, forbidden, service, self.get_bfs(target), park=not return_home, congestion_map=self.congestion_map)
        finish = len(route) - 1
        if return_home:
            leg = space_time_astar(target, STARTS[index], finish, reservations, forbidden, 0, self.get_bfs(STARTS[index]), park=True)
            route.extend(leg[1:])
        return route, finish

    def paint_cell(self, cell: Tuple[int, int], fill: bool) -> Tuple[bool, str]:
        """Điền (fill=True) hoặc xóa (fill=False) một ô vật cản trên ma trận 50x50."""
        x, y = cell
        if not (0 <= x < WIDTH and 0 <= y < HEIGHT):
            return False, "Ngoài bản đồ."
        protected = set(STARTS) | set(CHARGING_SLOTS) | C1_CELLS | C2_CELLS
        protected |= {st.cell for st in self.stations} | set(PICKUPS) | set(self.dropoff_cells)
        if cell in protected:
            return False, "Ô này là trạm, sạc, bãi đỗ, trụ hoặc cửa — không đổi được."
        if any(cell == r.route[0] for r in self.robots):
            return False, "Có xe đang đứng ở ô này."
        is_blocked = cell in self.current_blocked()
        if fill == is_blocked:
            return True, ""
        if fill:
            self.user_remove.discard(cell)
            if cell not in BASE_BLOCKED:
                self.user_add.add(cell)
        else:
            self.user_add.discard(cell)
            if cell in BASE_BLOCKED:
                self.user_remove.add(cell)
        # Kiểm tra vẫn liên thông tới bãi đỗ và các trạm; nếu không thì hoàn tác
        reach = compute_bfs_map(STARTS[0], self.current_blocked())
        must = set(STARTS) | set(CHARGING_SLOTS) | {st.cell for st in self.stations}
        if not all(p in reach for p in must):
            if fill:
                self.user_add.discard(cell)
            else:
                self.user_remove.discard(cell)
            return False, "Không được chặn đường: sẽ làm mất liên thông tới trạm/bãi."
        self._bfs_cache.clear()
        self._replan_affected_robots()
        return True, ""

    def station_cell_ok(self, idx: int, cell: Tuple[int, int]) -> Tuple[bool, str]:
        """Kiểm tra ô có dùng làm trạm lấy/giao được không."""
        x, y = cell
        if not (0 <= x < WIDTH and 0 <= y < HEIGHT):
            return False, "Ngoài bản đồ."
        if cell in self.current_blocked():
            return False, "Ô này là vật cản."
        if cell in AISLE_CELLS or cell in C1_CELLS or cell in C2_CELLS:
            return False, "Ô này là khe hẹp hoặc cửa, không đặt trạm được."
        if cell in CHARGING_SLOTS or cell in STARTS:
            return False, "Ô này đã dành cho trụ, sạc hoặc bãi đỗ."
        for j, st in enumerate(self.stations):
            if j != idx and st.cell == cell:
                return False, f"Ô này đã là trạm {st.name}."
        if any(cell == r.route[0] for r in self.robots):
            return False, "Có xe đang đứng ở ô này."
        reach = compute_bfs_map(cell, self.current_blocked())
        if STARTS[0] not in reach or CHARGING_SLOTS[0] not in reach:
            return False, "Ô này không nối được tới bãi đỗ hoặc trạm sạc."
        return True, ""

    def set_charger_cell(self, idx: int, cell: Tuple[int, int]) -> Tuple[bool, str]:
        """Đổi vị trí trạm sạc S(idx+1). Xe đang đi sạc tới trạm này sẽ được tính lại đường."""
        x, y = cell
        if not (0 <= x < WIDTH and 0 <= y < HEIGHT):
            return False, "Ngoài bản đồ."
        if cell in self.current_blocked():
            return False, "Ô này là vật cản."
        if cell in AISLE_CELLS or cell in C1_CELLS or cell in C2_CELLS:
            return False, "Ô này là khe hẹp hoặc cửa, không đặt trạm sạc được."
        if cell in STARTS or cell in PICKUPS or cell in self.dropoff_cells:
            return False, "Ô này đã dành cho trạm khác."
        for j, c in enumerate(CHARGING_SLOTS):
            if j != idx and c == cell:
                return False, f"Ô này đã là S{j+1}."
        if any(cell == r.route[0] for r in self.robots):
            return False, "Có xe đang đứng ở ô này."
        reach = compute_bfs_map(cell, self.current_blocked())
        if STARTS[0] not in reach:
            return False, "Ô này không nối được tới bãi đỗ."
        if any(r.charge_slot_idx == idx and r.charging_state == "CHARGING" for r in self.robots):
            return False, "Đợi xe sạc đầy trước khi dời trạm."
        old = CHARGING_SLOTS[idx]
        CHARGING_SLOTS[idx] = cell
        for i, r in enumerate(self.robots):
            if r.charge_slot_idx != idx or r.charging_state not in ("TO_CHARGE", "CHARGING"):
                continue
            try:
                route, end = self.make_route(i, cell, 0, return_home=False)
                r.route = route
                r.replan_target = None
                r.job = Job("charge", None, None, end)
            except RuntimeError:
                r.charging_state = "WAITING_CHARGE"
                r.charge_slot_idx = None
                r.job = None
                r.route = [r.route[0]]
                r.reason = "Đổi trạm sạc, chờ ô mới"
        self._bfs_cache.clear()
        return True, f"Đã đặt S{idx+1} tại {cell} (trước đó {old})."

    def set_station_cell(self, idx: int, cell: Tuple[int, int]) -> Tuple[bool, str]:
        """Đổi vị trí trạm lấy/giao. Xe đang đi tới trạm cũ sẽ được tính lại đường."""
        ok, msg = self.station_cell_ok(idx, cell)
        if not ok:
            return False, msg
        st = self.stations[idx]
        old = st.cell
        st.cell = cell
        for i, r in enumerate(self.robots):
            if r.job is None or r.job.station != idx or r.job.kind not in ("pickup", "dropoff"):
                continue
            try:
                route, end = self.make_route(i, cell, SERVICE, return_home=False)
                r.route = route
                r.job.service_tick = end
                r.reason = f"Đổi đích sang {st.name}"
            except RuntimeError:
                r.job = None
                r.route = [r.route[0]]
                r.reason = "Trạm đổi vị trí, chờ việc mới"
        self._bfs_cache.clear()
        return True, f"Đã đặt {st.name} tại {cell} (trước đó {old})."

    def toggle_incident_obstacle(self):
        """Đặt hoặc gỡ cụm vật cản sự cố ngay trên hành lang chính để ép đội xe đổi đường."""
        if self.temp_obstacles:
            self.temp_obstacles.clear()
            self._bfs_cache.clear()
            self.notice = "Đã dọn sạch vật cản sự cố!"
            self._replan_affected_robots()
            return
        candidates = [(36, 19), (29, 21), (22, 22), (39, 31)]
        blk_now = self.current_blocked() | {r.route[0] for r in self.robots}
        for cx, cy in candidates:
            patch = {(cx + dx, cy + dy) for dx in range(3) for dy in range(3)}
            if not (patch & blk_now):
                self.temp_obstacles = patch
                self._bfs_cache.clear()
                self.notice = f"Sự cố vật cản tại ({cx},{cy})! Đội xe tự tính đường tránh."
                self._replan_affected_robots()
                return

    def _replan_affected_robots(self):
        blk = self.current_blocked()
        for i, r in enumerate(self.robots):
            if len(r.route) <= 1 or r.job is None:
                continue
            # Nếu tuyến hiện tại đi vào vùng cấm hoặc muốn tối ưu lại khi mở C1
            if any(cell in blk for cell in r.route[1:]) or not self.c1_blocked:
                target = r.replan_target or r.route[-1]
                if r.job.kind in ("pickup", "dropoff") and r.job.station is not None:
                    target = self.stations[r.job.station].cell
                try:
                    route, end = self.make_route(i, target, SERVICE if r.job.station is not None else 0, return_home=False)
                    r.route = route
                    r.replan_target = None
                    r.job.service_tick = end
                    r.reason = "Đổi lịch qua C2" if self.c1_blocked else "Tối ưu lại qua C1"
                    self.replans += 1
                except RuntimeError:
                    r.route = [r.route[0]]
                    r.replan_target = target
                    r.reason = "Chờ đường"

    def _reservations_for(self, robot: Robot) -> Reservations:
        """Giữ chỗ của các xe khác. Xe đang đổ hàng ở một ô chỉ chiếm ô đó đến khi xong việc."""
        res = Reservations()
        for other in self.robots:
            if other is robot:
                continue
            # Giữ chỗ toàn bộ tuyến dự kiến của các xe khác
            res.reserve(other.route)
        return res

    def _try_detour(self, i: int, r: Robot, target: Tuple[int, int]) -> bool:
        """Tính lại đường vòng bằng CA*."""
        blk = self.current_blocked() - {r.route[0]}
        blk |= set(STARTS) - {STARTS[i]}
        res = Reservations()
        for other in self.robots:
            if other is not r:
                res.reserve(other.route)
        service = SERVICE if (r.job is not None and r.job.station is not None) else 0
        try:
            detour = space_time_astar(r.route[0], target, 0, res, blk, service, self.get_bfs(target), park=True, congestion_map=self.congestion_map)
        except RuntimeError:
            return False
        r.replan_target = None
        r.route = detour
        if r.job is not None:
            r.job.service_tick = len(detour) - 1
        r.reason = "Đi đường vòng"
        self.replans += 1
        return True


# Chức năng 4. Kiểm tra năng lượng và điều phối sạc.

BATTERY_MAX = 900.0


COST_EMPTY = BATTERY_MAX * 0.01 / 5  # 1% pin cho mỗi 5 ô đã đi


COST_LOADED = COST_EMPTY


CHARGE_RATE = 8.0


RESERVE_RATIO = 0.05


LOW_BATTERY_RATIO = 0.15


COST_ACCEL = 0.0  # không trừ pin khi đứng/khởi động


COST_TURN = 0.0


def nearest_charge_steps(cell: Tuple[int, int], get_bfs: Callable) -> float:
    return min(get_bfs(slot).get(cell, math.inf) for slot in CHARGING_SLOTS)


def consume_step_battery(robot: Robot, new_heading: Tuple[int, int]):
    """Trừ pin theo tải trọng + phụ phí đề-pa sau khi dừng & rẽ góc (mô hình sát thực tế)."""
    base = COST_LOADED if robot.loaded else COST_EMPTY
    accel = COST_ACCEL if robot.was_stopped else 0.0
    turn = COST_TURN if new_heading != robot.heading else 0.0
    robot.battery = max(0.0, robot.battery - (base + accel + turn))


def manage_charging_queue(
    robots: List[Robot],
    tick: int,
    charge_mode: str,
    blocked: Set[Tuple[int, int]],
    get_bfs: Callable[[Tuple[int, int]], dict],
    stopping: bool = False,
):
    for r in robots:
        need_charge = nearest_charge_steps(r.route[0], get_bfs) * COST_EMPTY + BATTERY_MAX * RESERVE_RATIO
        if (
            not stopping
            and r.charging_state == "NONE"
            and r.automatic
            and not r.loaded
            and len(r.route) <= 1
            and r.job is None
            and (r.battery <= BATTERY_MAX * LOW_BATTERY_RATIO or r.battery <= need_charge * 1.15)
        ):
            r.charging_state = "WAITING_CHARGE"
            r.charge_request_tick = tick
            r.reason = "Chờ ô sạc"

    used = {r.charge_slot_idx for r in robots if r.charging_state in ("TO_CHARGE", "CHARGING") and r.charge_slot_idx is not None}
    free_slots = [idx for idx in range(len(CHARGING_SLOTS)) if idx not in used]
    waiting = [i for i, r in enumerate(robots) if r.charging_state == "WAITING_CHARGE"]

    if waiting and free_slots:
        if charge_mode == "FCFS":
            waiting.sort(key=lambda i: (robots[i].charge_request_tick, i))
        else:
            waiting.sort(key=lambda i: robots[i].battery - min(manhattan(robots[i].route[0], CHARGING_SLOTS[s]) for s in free_slots) * COST_EMPTY)

        for r_idx in waiting:
            rb = robots[r_idx]
            distances = {j: get_bfs(CHARGING_SLOTS[j]).get(rb.route[0], math.inf) for j in free_slots}
            candidates = sorted(free_slots, key=distances.__getitem__)
            if stopping:
                candidates = [r_idx] if r_idx in free_slots else []
            reservations = Reservations()
            for other in robots:
                if other is not rb:
                    reservations.reserve(other.route)
            step_cost = COST_LOADED if rb.loaded else COST_EMPTY
            arrive_margin = BATTERY_MAX * RESERVE_RATIO
            assigned = False
            # Lượt 1: chỉ nhận ô sạc mà xe còn đủ dự trữ an toàn khi tới nơi.
            # Lượt 2 (dự phòng): nếu không ô nào đạt, nhận ô đi được để tránh xe kẹt không được sạc.
            for require_margin in (True, False):
                for slot_idx in candidates:
                    if distances[slot_idx] * step_cost > rb.battery:
                        continue
                    slot_cell = CHARGING_SLOTS[slot_idx]
                    forbidden = blocked | (set(CHARGING_SLOTS) - {slot_cell}) | (set(STARTS) - {STARTS[r_idx]})
                    try:
                        route = space_time_astar(rb.route[0], slot_cell, 0, reservations, forbidden, 0, get_bfs(slot_cell), park=True)
                    except RuntimeError:
                        continue
                    spent = route_distance(route) * step_cost
                    if spent > rb.battery:
                        continue
                    if require_margin and rb.battery - spent < arrive_margin:
                        continue
                    free_slots.remove(slot_idx)
                    rb.route = route
                    rb.replan_target = None
                    rb.job = Job("charge", None, None, len(route) - 1)
                    rb.charging_state = "TO_CHARGE"
                    rb.charge_slot_idx = slot_idx
                    rb.reason = f"Vào sạc S{slot_idx+1}"
                    assigned = True
                    break
                if assigned:
                    break


class SacPin:
    def _has_battery(
        self,
        robot: Robot,
        target: Tuple[int, int],
        route: Optional[List[Tuple[int, int]]] = None,
    ) -> bool:
        start = robot.route[0]
        first_leg = self.get_bfs(target).get(start, math.inf) if route is None else route_distance(route)
        to_charge = nearest_charge_steps(target, self.get_bfs)
        first_cost = COST_LOADED if robot.loaded else COST_EMPTY
        # Dự phòng 10% quãng đường: trạm gần nhất có thể đang bận, xe thực tế đi xa hơn và có thể phải đi vòng.
        energy = first_leg * first_cost + to_charge * COST_EMPTY * 1.10
        return robot.battery + 1e-9 >= energy + BATTERY_MAX * RESERVE_RATIO

    def _can_pickup(self, i: int, pickup: Station, route: Optional[List[Tuple[int, int]]] = None) -> bool:
        robot = self.robots[i]
        to_pickup = self.get_bfs(pickup.cell).get(robot.route[0]) if route is None else route_distance(route)
        if to_pickup is None:
            return False
        for destination in self.stations:
            if destination.kind != "dropoff" or destination.product != pickup.product:
                continue
            loaded_steps = self.get_bfs(destination.cell).get(pickup.cell)
            return_steps = nearest_charge_steps(destination.cell, self.get_bfs)
            if loaded_steps is None:
                continue
            cost = (to_pickup + return_steps) * COST_EMPTY + loaded_steps * COST_LOADED
            if robot.battery >= cost + BATTERY_MAX * RESERVE_RATIO:
                return True
        return False

    def _can_deliver(self, robot: Robot, target: Tuple[int, int]) -> bool:
        """Kiểm tra đủ pin để giao hàng và tới trạm sạc gần nhất."""
        return self._has_battery(robot, target)

    def request_stop(self):
        if self.stopping:
            return
        self.stopping = True
        self.charged_for_stop.clear()
        self.pending_manual.clear()
        for r in self.robots:
            r.manual_hold = False
            if r.charging_state in ("TO_CHARGE", "CHARGING"):
                continue
            r.route = [r.route[0]]
            r.job = None
            r.replan_target = None
            r.charging_state = "WAITING_CHARGE"
            r.charge_request_tick = self.tick
            r.reason = "Chờ sạc trước khi về bãi"
        self.notice = "Đội xe đang sạc đầy và về bãi."
        self.dispatch()

    def parked_after_stop(self) -> bool:
        return self.stopping and len(self.charged_for_stop) == len(self.robots) and all(
            r.route == [STARTS[i]] for i, r in enumerate(self.robots)
        )

    def _send_charged_robots_home(self):
        for i in sorted(self.charged_for_stop):
            r = self.robots[i]
            if len(r.route) > 1 or r.route[0] == STARTS[i] or r.job is not None:
                continue
            try:
                route, end = self.make_route(i, STARTS[i])
            except RuntimeError:
                r.reason = "Chờ đường về bãi"
                continue
            r.route = route
            r.job = Job("park", None, None, end)
            r.reason = "Sạc đầy, đang về bãi"

    def _manage_charging_queue(self):
        manage_charging_queue(
            self.robots, self.tick, self.charge_mode, self.current_blocked(), self.get_bfs, self.stopping
        )

    def _send_unable_to_work_to_charge(self):
        """Xe rỗng rảnh không đủ pin để đi lấy hàng ở bất kỳ trạm nào: đi sạc luôn, không đứng chờ vô hạn."""
        products = {
            self.stations[o.station_idx].product for o in self.orders
            if o.status == "WAITING" and self.stations[o.station_idx].stock < CAPACITY
        }
        pickups = [st for st in self.stations if st.kind == "pickup" and st.product in products and st.stock > 0]
        for i, r in enumerate(self.robots):
            if r.loaded or r.charging_state != "NONE" or r.manual_hold or not r.automatic:
                continue
            if r.job is not None or len(r.route) > 1:
                continue
            if not pickups or r.battery >= BATTERY_MAX * 0.75 or any(self._can_pickup(i, st) for st in pickups):
                continue
            r.charging_state = "WAITING_CHARGE"
            r.charge_request_tick = self.tick
            r.reason = "Không đủ pin để lấy hàng, đi sạc"

    def _charge_loaded_robots(self):
        """Sạc xe đang giữ hàng nếu không còn đủ pin cho chuyến giao."""
        for r in self.robots:
            if not r.loaded or r.charging_state != "NONE" or r.manual_hold:
                continue
            if r.job is not None:
                if r.job.kind != "dropoff" or r.job.station is None:
                    continue
                station = self.stations[r.job.station]
                route = r.route if r.replan_target is None else None
                distance = (
                    route_distance(route) if route is not None
                    else self.get_bfs(station.cell).get(r.route[0], math.inf)
                )
                required = distance * COST_LOADED + nearest_charge_steps(station.cell, self.get_bfs) * COST_EMPTY
            else:
                required = min(
                    (
                        self.get_bfs(st.cell).get(r.route[0], math.inf) * COST_LOADED
                        + nearest_charge_steps(st.cell, self.get_bfs) * COST_EMPTY
                        for st in self.stations if st.kind == "dropoff" and st.product == r.cargo
                    ),
                    default=math.inf,
                )
            required += BATTERY_MAX * RESERVE_RATIO
            if required > BATTERY_MAX or r.battery >= required:
                continue
            r.job = None
            r.route = [r.route[0]]
            r.replan_target = None
            r.charging_state = "WAITING_CHARGE"
            r.charge_request_tick = self.tick
            r.reason = "Pin thấp, giữ hàng và chờ sạc"

    def _recall_low_battery(self):
        """Xe rỗng đang đi lấy hàng mà pin xuống dưới ngưỡng hoặc sát mức quay về trạm sạc gần nhất: hủy việc và đi sạc ngay."""
        for r in self.robots:
            if r.loaded or r.charging_state != "NONE" or r.manual_hold:
                continue
            if r.job is None or r.job.kind not in ("pickup", "manual"):
                continue
            to_charge = nearest_charge_steps(r.route[0], self.get_bfs)
            need_charge = to_charge * COST_EMPTY + BATTERY_MAX * RESERVE_RATIO
            if r.battery > BATTERY_MAX * LOW_BATTERY_RATIO and r.battery > need_charge * 1.15:
                continue
            r.job = None
            r.route = [r.route[0]]
            r.charging_state = "WAITING_CHARGE"
            r.charge_request_tick = self.tick
            r.reason = "Pin thấp, đi sạc"


    def _charge_at_station(self, i: int, robot: Robot) -> bool:
        """Nạp pin nếu xe đã đến ô sạc được cấp."""
        slot = robot.charge_slot_idx
        if robot.charging_state not in ("TO_CHARGE", "CHARGING") or slot is None:
            return False
        if robot.route[0] != CHARGING_SLOTS[slot]:
            return False

        robot.charging_state = "CHARGING"
        robot.battery = min(BATTERY_MAX, robot.battery + CHARGE_RATE)
        if robot.battery >= BATTERY_MAX:
            robot.charging_state = "NONE"
            robot.charge_slot_idx = None
            robot.job = None
            self.charge_cycles += 1
            robot.reason = "Sạc đầy, chờ việc"
            if self.stopping:
                self.charged_for_stop.add(i)
        return True


# Chức năng 1. Quản lý đơn, phân công nhiệm vụ và dự báo thời gian giao.

@dataclass
class Station:
    name: str
    kind: str
    cell: Tuple[int, int]
    stock: int
    consec_pickups: int = 0
    product: Optional[str] = None  # A/B/C/D: kho chứa hoặc điểm nhận loại hàng này


@dataclass
class Order:
    order_id: int
    station_idx: int
    due_tick: int
    status: str = "WAITING"  # WAITING | ASSIGNED | DELIVERED
    assigned_robot: Optional[int] = None
    assign_tick: Optional[int] = None
    nn_features: Optional[List[float]] = None


class NeuralETAPredictor:
    """
    Mạng Nơ-ron Đa tầng MLP 3->6->1 (Hopgood Ch. 8) học trực tuyến (Online Backprop):
    - Đầu vào: [khoảng_cách_chuẩn, mật_độ_kẹt_cục_bộ, tỷ_lệ_pin]
    - Đầu ra: Thời gian giao dự kiến (tick), dùng trong Min-Cost Flow để giảm trễ hạn.
    """

    def __init__(self, seed: int = 7, lr: float = 0.08):
        rng = Random(seed + 101)
        self.lr = lr
        self.n_in = 3
        self.n_hid = 6
        self.w1 = [[rng.uniform(-0.35, 0.35) for _ in range(self.n_in)] for _ in range(self.n_hid)]
        self.b1 = [0.0] * self.n_hid
        self.w2 = [rng.uniform(-0.35, 0.35) for _ in range(self.n_hid)]
        self.b2 = 0.35
        self.samples = 0
        self.mae = 0.0
        self.replay = deque(maxlen=128)
        self.replay_rng = rng

    def state(self):
        return {name: getattr(self, name) for name in ("w1", "b1", "w2", "b2", "samples", "mae")} | {
            "replay": list(self.replay)
        }

    def restore(self, data):
        def vector(values, size):
            if len(values) != size:
                raise ValueError("Sai kích thước mô hình ETA")
            result = [float(value) for value in values]
            if not all(math.isfinite(value) for value in result):
                raise ValueError("Giá trị ETA không hợp lệ")
            return result

        w1 = [vector(row, self.n_in) for row in data["w1"]]
        if len(w1) != self.n_hid:
            raise ValueError("Sai số nơ-ron ẩn")
        b1, w2 = (vector(data[name], self.n_hid) for name in ("b1", "w2"))
        b2, mae = vector([data["b2"], data["mae"]], 2)
        samples = int(data["samples"])
        replay = [(vector(x, self.n_in), int(ticks)) for x, ticks in data["replay"][-128:]]
        if samples < len(replay) or mae < 0 or any(ticks < 1 for _, ticks in replay):
            raise ValueError("Sai thống kê ETA")
        self.w1, self.b1, self.w2, self.b2 = w1, b1, w2, b2
        self.samples, self.mae = samples, mae
        self.replay.extend(replay)

    def _forward(self, x: List[float]) -> Tuple[List[float], float]:
        hid = [
            math.tanh(sum(self.w1[h][k] * x[k] for k in range(self.n_in)) + self.b1[h])
            for h in range(self.n_hid)
        ]
        out = sum(self.w2[h] * hid[h] for h in range(self.n_hid)) + self.b2
        return hid, max(0.05, min(2.5, out))

    def predict_ticks(self, x: List[float], fallback_d: int) -> float:
        _, out = self._forward(x)
        nn_ticks = out * 120.0
        if self.samples < 3:
            w = self.samples / 3.0
            return w * nn_ticks + (1.0 - w) * max(1.0, fallback_d * 1.15)
        return max(1.0, nn_ticks)

    def train_step(self, x: List[float], actual_ticks: int) -> Tuple[float, float]:
        pred_ticks = self.predict_ticks(x, round(x[0] * 100))
        prior = self.replay_rng.sample(list(self.replay), min(7, len(self.replay)))
        batch = [(list(x), actual_ticks), *prior]
        rate = self.lr / len(batch)
        old_w2 = self.w2[:]
        gradients = [(features, *self._forward(features), ticks) for features, ticks in batch]
        for features, hidden, output, ticks in gradients:
            error = output - max(0.05, min(2.5, ticks / 120.0))
            for h in range(self.n_hid):
                hidden_error = error * old_w2[h] * (1.0 - hidden[h] ** 2)
                self.w2[h] -= rate * error * hidden[h]
                for k in range(self.n_in):
                    self.w1[h][k] -= rate * hidden_error * features[k]
                self.b1[h] -= rate * hidden_error
            self.b2 -= rate * error
        self.replay.append((list(x), actual_ticks))
        self.samples += 1
        abs_err = abs(pred_ticks - actual_ticks)
        self.mae = abs_err if self.samples == 1 else (0.8 * self.mae + 0.2 * abs_err)
        return pred_ticks, abs_err


def min_cost_flow_assignment(
    robot_indices: List[int],
    order_indices: List[int],
    cost_matrix: Dict[Tuple[int, int], int],
) -> Dict[int, int]:
    if not robot_indices or not order_indices:
        return {}
    n_r, n_o = len(robot_indices), len(order_indices)
    src, sink = 0, 1 + n_r + n_o
    total_v = sink + 1
    adj: List[List[List[int]]] = [[] for _ in range(total_v)]

    def add_edge(u: int, v: int, cap: int, cost: int):
        adj[u].append([v, cap, cost, len(adj[v])])
        adj[v].append([u, 0, -cost, len(adj[u]) - 1])

    for i, r_idx in enumerate(robot_indices):
        add_edge(src, 1 + i, 1, 0)
        for j, o_idx in enumerate(order_indices):
            if (r_idx, o_idx) in cost_matrix:
                add_edge(1 + i, 1 + n_r + j, 1, cost_matrix[(r_idx, o_idx)])
    for j in range(n_o):
        add_edge(1 + n_r + j, sink, 1, 0)

    inf = 10**9
    while True:
        dist = [inf] * total_v
        pv, pe, in_q = [-1] * total_v, [-1] * total_v, [False] * total_v
        dist[src] = 0
        q = deque([src])
        while q:
            u = q.popleft()
            in_q[u] = False
            for idx_e, (v, cap, cost, _) in enumerate(adj[u]):
                if cap > 0 and dist[u] + cost < dist[v]:
                    dist[v] = dist[u] + cost
                    pv[v], pe[v] = u, idx_e
                    if not in_q[v]:
                        q.append(v)
                        in_q[v] = True
        if dist[sink] == inf:
            break
        cur = sink
        while cur != src:
            u, e = pv[cur], pe[cur]
            rev = adj[u][e][3]
            adj[u][e][1] -= 1
            adj[cur][rev][1] += 1
            cur = u

    matches: Dict[int, int] = {}
    for i, r_idx in enumerate(robot_indices):
        for v, cap, _, _ in adj[1 + i]:
            if 1 + n_r <= v < sink and cap == 0:
                matches[r_idx] = order_indices[v - (1 + n_r)]
                break
    return matches


class PhanCong:
    def _nn_features(self, r_idx: int, destination: Tuple[int, int]) -> List[float]:
        r = self.robots[r_idx]
        pos = r.route[0]
        d_norm = min(1.0, manhattan(pos, destination) / 100.0)
        local_cong = sum(
            cnt for (cx, cy), cnt in self.congestion_map.items()
            if abs(cx - destination[0]) + abs(cy - destination[1]) <= 6
        )
        cong_norm = min(1.0, local_cong / 25.0)
        bat_ratio = max(0.0, min(1.0, r.battery / BATTERY_MAX))
        return [d_norm, cong_norm, bat_ratio]

    def dispatch(self):
        if not self.stopping:
            self._charge_loaded_robots()
        active_orders = {r.job.order_id for r in self.robots if r.job is not None}
        for idx, order in enumerate(self.orders):
            if order.status == "ASSIGNED" and idx not in active_orders:
                order.status = "WAITING"
                order.assigned_robot = None
        if self.stopping:
            self._send_charged_robots_home()
            self._manage_charging_queue()
            return
        self._recall_low_battery()
        self._send_unable_to_work_to_charge()
        self._manage_charging_queue()
        idle = [i for i, r in enumerate(self.robots) if r.charging_state == "NONE" and r.automatic and r.job is None]
        if not idle:
            return

        # 1. Giao hàng cho các xe đang có hàng
        loaded_r = [i for i in idle if self.robots[i].loaded]
        waiting_orders = [idx for idx, o in enumerate(self.orders) if o.status == "WAITING" and (CAPACITY - self.stations[o.station_idx].stock - self.claims(o.station_idx)) > 0]

        if loaded_r and waiting_orders:
            if self.dispatch_mode == "MIN_COST_FLOW":
                cost_m: Dict[Tuple[int, int], int] = {}
                for r_i in loaded_r:
                    for o_i in waiting_orders:
                        st_idx = self.orders[o_i].station_idx
                        if self.stations[st_idx].product == self.robots[r_i].cargo and self._can_deliver(self.robots[r_i], self.stations[st_idx].cell):
                            d = manhattan(self.robots[r_i].route[0], self.stations[st_idx].cell)
                            feats = self._nn_features(r_i, self.stations[st_idx].cell)
                            pred_t = int(round(self.nn_eta.predict_ticks(feats, d)))
                            late_pen = max(0, (self.tick + pred_t) - self.orders[o_i].due_tick) * 5
                            cost_m[(r_i, o_i)] = pred_t + late_pen
                for r_i, o_i in min_cost_flow_assignment(loaded_r, waiting_orders, cost_m).items():
                    st_idx = self.orders[o_i].station_idx
                    try:
                        route, end = self.make_route(r_i, self.stations[st_idx].cell, SERVICE, return_home=False)
                        if not self._has_battery(self.robots[r_i], self.stations[st_idx].cell, route=route):
                            continue
                        self.robots[r_i].route = route
                        self.robots[r_i].job = Job("dropoff", st_idx, o_i, end)
                        self.robots[r_i].reason = f"Giao Đơn #{self.orders[o_i].order_id}"
                        self.orders[o_i].status = "ASSIGNED"
                        self.orders[o_i].assigned_robot = r_i
                        self.orders[o_i].assign_tick = self.tick
                        self.orders[o_i].nn_features = self._nn_features(r_i, self.stations[st_idx].cell)
                    except RuntimeError:
                        continue
            else:
                for r_i in loaded_r:
                    for o_i in waiting_orders:
                        if self.orders[o_i].status != "WAITING":
                            continue
                        st_idx = self.orders[o_i].station_idx
                        if self.stations[st_idx].product != self.robots[r_i].cargo or not self._can_deliver(self.robots[r_i], self.stations[st_idx].cell):
                            continue
                        try:
                            route, end = self.make_route(r_i, self.stations[st_idx].cell, SERVICE, return_home=False)
                            if not self._has_battery(self.robots[r_i], self.stations[st_idx].cell, route=route):
                                continue
                            self.robots[r_i].route = route
                            self.robots[r_i].job = Job("dropoff", st_idx, o_i, end)
                            self.robots[r_i].reason = f"Giao Đơn #{self.orders[o_i].order_id}"
                            self.orders[o_i].status = "ASSIGNED"
                            self.orders[o_i].assigned_robot = r_i
                            self.orders[o_i].assign_tick = self.tick
                            self.orders[o_i].nn_features = self._nn_features(r_i, self.stations[st_idx].cell)
                            break
                        except RuntimeError:
                            continue

        # Xe rảnh đang đỗ ở điểm giao cần nhường chỗ cho xe có đơn tới đó.
        needed_dropoffs = {
            self.stations[self.orders[o_i].station_idx].cell
            for o_i in waiting_orders if self.orders[o_i].status == "WAITING"
            for r_i in loaded_r
            if self.robots[r_i].job is None
            and self.robots[r_i].cargo == self.stations[self.orders[o_i].station_idx].product
        }
        for i in idle:
            r = self.robots[i]
            if r.job is not None or r.manual_hold or r.route[0] not in needed_dropoffs:
                continue
            if r.loaded and any(st.cell == r.route[0] and st.product == r.cargo for st in self.stations):
                continue
            if not self._retreat_one_cell(i, r):
                continue
            r.replan_target = None
            r.reason = "Nhường điểm giao"

        # 2. Lấy hàng cho các xe rỗng (giới hạn tối đa 3 xe lấy liên tiếp / cùng lúc tại 1 trạm)
        pickup_idxs = [idx for idx, st in enumerate(self.stations) if st.kind == "pickup"]
        empty_r = [i for i in idle if not self.robots[i].loaded and self.robots[i].job is None and not self.robots[i].manual_hold]
        for r_i in empty_r:
            demand = {
                self.stations[self.orders[o_i].station_idx].product
                for o_i in waiting_orders if self.orders[o_i].status == "WAITING"
            }
            # Xe đã lấy hoặc đang đi lấy có thể phục vụ các đơn đang chờ.
            supplied = {r.cargo for r in self.robots if r.loaded and r.job is None}
            supplied.update(
                self.stations[r.job.station].product for r in self.robots
                if r.job is not None and r.job.kind == "pickup" and r.job.station is not None
            )
            demand -= supplied
            avail_p = [
                p for p in pickup_idxs
                if self.stations[p].product in demand and self.stations[p].stock - self.claims(p) > 0
                and self.claims(p) < 3
                and self.stations[p].consec_pickups < 3
            ]
            if not avail_p:
                for p in pickup_idxs:
                    self.stations[p].consec_pickups = 0
                avail_p = [
                    p for p in pickup_idxs
                    if self.stations[p].product in demand and self.stations[p].stock - self.claims(p) > 0 and self.claims(p) < 3
                ]
            if not avail_p:
                break
            avail_p.sort(key=lambda p: manhattan(self.robots[r_i].route[0], self.stations[p].cell))
            for p_idx in avail_p:
                p_cell = self.stations[p_idx].cell
                if not self._can_pickup(r_i, self.stations[p_idx]):
                    continue
                try:
                    route, end = self.make_route(r_i, p_cell, SERVICE, return_home=False)
                    if not self._can_pickup(r_i, self.stations[p_idx], route):
                        continue
                    self.robots[r_i].route = route
                    self.robots[r_i].job = Job("pickup", p_idx, None, end)
                    self.robots[r_i].reason = f"Đi {self.stations[p_idx].name}"
                    self.stations[p_idx].consec_pickups += 1
                    for q in pickup_idxs:
                        if q != p_idx:
                            self.stations[q].consec_pickups = 0
                    break
                except RuntimeError:
                    continue

    def add_urgent_order(self):
        if self.stopping:
            return
        drop_idxs = [idx for idx, st in enumerate(self.stations) if st.kind == "dropoff"]
        st_idx = self.rng.choice(drop_idxs)
        self.orders.append(Order(self.next_order_id, st_idx, due_tick=self.tick + 110))
        self.notice = f"Phát sinh Đơn Gấp #{self.next_order_id} → Giao {st_idx}!"
        self.next_order_id += 1
        self.dispatch()

    def claims(self, station_idx: int) -> int:
        return sum(r.job is not None and r.job.station == station_idx for r in self.robots)

    def stock_bounds(self, station_idx: int) -> Tuple[int, int]:
        c = self.claims(station_idx)
        return (c, CAPACITY) if self.stations[station_idx].kind == "pickup" else (0, CAPACITY - c)

    def change_stock(self, station_idx: int, stock: int):
        low, high = self.stock_bounds(station_idx)
        self.stations[station_idx].stock = max(low, min(high, stock))


    def _complete_job(self, i: int, robot: Robot):
        job = robot.job
        if job is None or job.kind == "charge" or robot.replan_target is not None:
            return
        job.service_tick -= 1
        if job.service_tick > 0:
            return

        if job.station is not None:
            st = self.stations[job.station]
            if job.kind == "pickup":
                if not self._can_pickup(i, st):
                    robot.job = None
                    robot.charging_state = "WAITING_CHARGE"
                    robot.charge_request_tick = self.tick
                    robot.reason = "Thiếu pin cho chuyến giao, đi sạc trước khi lấy"
                    return
                st.stock = max(0, st.stock - 1)
                robot.loaded = True
                robot.cargo = st.product
                robot.reason = "Đã lấy hàng"
            elif job.kind == "dropoff":
                st.stock = min(CAPACITY, st.stock + 1)
                robot.loaded = False
                robot.cargo = None
                robot.orders_done += 1
                self.deliveries += 1
                if job.order_id is not None:
                    o = self.orders[job.order_id]
                    o.status = "DELIVERED"
                    if self.tick <= o.due_tick:
                        self.on_time_deliveries += 1
                    else:
                        self.late_deliveries += 1
                    if o.assign_tick is not None and o.nn_features is not None:
                        actual_t = max(1, self.tick - o.assign_tick)
                        pred_t, _ = self.nn_eta.train_step(o.nn_features, actual_t)
                        if self.nn_eta.samples == 1 or self.nn_eta.samples % 3 == 0:
                            self.explanations.append(
                                f"[T{self.tick:03d}] NN-MLP: Học Đơn #{o.order_id} (thực {actual_t}t, dự báo {pred_t:.0f}t, MAE={self.nn_eta.mae:.1f})"
                            )
                robot.reason = "Giao xong, chờ đơn"
        robot.job = None

    def _refresh_orders(self):
        # Tự động bổ sung đơn hàng & làm mới tồn kho để đội xe chạy liên tục nhiều lượt
        if self.auto_orders and not self.stopping:
            waiting_stations = {o.station_idx for o in self.orders if o.status == "WAITING"}
            for i in waiting_stations:
                if self.stations[i].stock >= CAPACITY:
                    self.stations[i].stock -= 3
            waiting_cnt = sum(1 for o in self.orders if o.status == "WAITING")
            while waiting_cnt < 4:
                drop_sts = [st for st in self.stations if st.kind == "dropoff"]
                if all(st.stock >= CAPACITY - 1 for st in drop_sts):
                    for st in drop_sts:
                        st.stock = max(0, st.stock - 3)
                avail_st = [j for j, st in enumerate(self.stations) if st.kind == "dropoff" and st.stock < CAPACITY - 1]
                if avail_st:
                    st_idx = self.rng.choice(avail_st)
                    self.orders.append(Order(self.next_order_id, st_idx, due_tick=self.tick + 180))
                    self.next_order_id += 1
                    waiting_cnt += 1
                else:
                    break
            for st in self.stations:
                if st.kind == "pickup" and st.stock <= 1:
                    st.stock = CAPACITY


# Chức năng 3. Nhường đường, giãn cách và kiểm tra xung đột.

COMM_RADIUS = 8


ROBOT_PRIORITY_LEVEL: List[int] = [1, 2, 3, 4]


def _robot_priority(r: Robot, idx: int) -> Tuple[int, float, int]:
    """Ưu tiên nhường đường theo mức cài đặt (mức lớn hơn được ưu tiên), rồi xét có hàng và pin thấp khi cùng mức."""
    return (ROBOT_PRIORITY_LEVEL[idx], 1 if r.loaded else 0, -r.battery)


def check_comm_and_headway(robots: List[Robot], stopped: Set[int], comm_yield_counter: List[int]):
    """
    1) Giao tiếp bán kính <= COMM_RADIUS (8 ô): xe chia sẻ 5 bước dự kiến tiếp theo.
       Nếu phát hiện xung đột sắp tới (trùng ô hoặc đối đầu trong 2..4 bước), xe ưu tiên thấp hơn chủ động nhường 1 nhịp sớm.
    2) Giãn cách an toàn >= 3 ô (6 m) khi bám đuôi cùng làn (tự thoát nếu chờ >= 3 nhịp).
    """
    n = len(robots)
    for i in range(n):
        r = robots[i]
        if i in stopped or r.stall_ticks >= 3 or len(r.route) <= 1 or r.route[1] == r.route[0]:
            continue
        nxt = r.route[1]
        near_goals = {STARTS[i], *CHARGING_SLOTS} | C1_CELLS | C2_CELLS
        if nxt in near_goals or r.route[0] in (C1_CELLS | C2_CELLS) or len(r.route) <= 3:
            continue

        # Giao tiếp chia sẻ 5 bước dự kiến với các xe trong bán kính <= 8 ô
        yielded = False
        for j in range(n):
            if j == i:
                continue
            other = robots[j]
            if manhattan(r.route[0], other.route[0]) <= COMM_RADIUS and r.stall_ticks < 2:
                other_window = [position_at(other.route, k) for k in range(1, min(6, len(other.route)))]
                # Đồng bộ thời điểm: chỉ nhường nếu ô kế tiếp trùng đúng bước t+1 hoặc t+2 của xe ưu tiên cao hơn
                if nxt in other_window[:2] and _robot_priority(other, j) > _robot_priority(r, i):
                    stopped.add(i)
                    r.reason = f"Nhường Xe {j+1} (giao tiếp)"
                    r.comm_yields += 1
                    comm_yield_counter[0] += 1
                    yielded = True
                    break
        if yielded:
            continue

        # Giãn cách >= 3 ô cùng làn
        dx_r, dy_r = nxt[0] - r.route[0][0], nxt[1] - r.route[0][1]
        for j, other in enumerate(robots):
            if j == i:
                continue
            if (r.route[0][0] != other.route[0][0]) and (r.route[0][1] != other.route[0][1]):
                continue
            d_nxt = manhattan(nxt, other.route[0])
            d_cur = manhattan(r.route[0], other.route[0])
            if d_nxt <= 2 and d_nxt < d_cur:
                onxt = position_at(other.route, 1)
                odx, ody = onxt[0] - other.route[0][0], onxt[1] - other.route[0][1]
                if ((dx_r * odx + dy_r * ody) > 0 or (odx == 0 and ody == 0)) and (j < i or (odx == 0 and ody == 0) or j in stopped):
                    stopped.add(i)
                    r.reason = "Giãn cách xe"
                    break


def cascade_stop_conflicts(robots: List[Robot], stopped: Set[int]):
    """Lan truyền dừng dây chuyền (Fixed-point cascade) đảm bảo 0 xung đột."""
    before = [r.route[0] for r in robots]
    changed = True
    while changed:
        changed = False
        cur_after = [before[i] if i in stopped else position_at(robots[i].route, 1) for i in range(len(robots))]
        for j in range(len(robots)):
            if j in stopped:
                continue
            for i in range(len(robots)):
                if i != j and (cur_after[j] == cur_after[i] or (cur_after[j] == before[i] and cur_after[i] == before[j])):
                    if i in stopped or ROBOT_PRIORITY_LEVEL[j] < ROBOT_PRIORITY_LEVEL[i]:
                        stopped.add(j)
                        changed = True
                        break


class AnToan:
    def _retreat_one_cell(self, i: int, r: Robot) -> bool:
        """Lùi xe tới ô trống gần nhất (có thể nhiều ô) để nhường đường cho xe đang kẹt. Đường sẽ được tính lại sau khi lùi."""
        start_cell = r.route[0]
        occupied = {o.route[0] for o in self.robots if o is not r} | {position_at(o.route, 1) for o in self.robots if o is not r}
        blk = self.current_blocked() | (set(STARTS) - {STARTS[i]})
        from collections import deque as _dq
        parent = {start_cell: None}
        q = _dq([start_cell])
        goal = None
        while q and goal is None:
            cx, cy = q.popleft()
            for nx, ny in ((cx + 1, cy), (cx - 1, cy), (cx, cy + 1), (cx, cy - 1)):
                cand = (nx, ny)
                if cand in parent or not (0 <= nx < WIDTH and 0 <= ny < HEIGHT):
                    continue
                if cand in blk:
                    continue
                parent[cand] = (cx, cy)
                if cand not in occupied:
                    goal = cand
                    break
                q.append(cand)
        if goal is None:
            return False
        path = []
        cur = goal
        while cur != start_cell:
            path.append(cur)
            cur = parent[cur]
        path.reverse()
        r.replan_target = r.replan_target or r.route[-1]
        r.route = [start_cell] + path
        r.reason = "Lùi nhường đường"
        return True

    def _safe_step(self):
        """Xét nhường đường và kiểm tra bước đi của cả đội."""
        static_blk = self.current_blocked()
        stopped: Set[int] = {i for i, r in enumerate(self.robots) if r.manual_hold}

        # Chức năng 3: Giao tiếp bán kính <= 8 ô & Giãn cách >= 3 ô cùng làn
        check_comm_and_headway(self.robots, stopped, self.comm_yield_count)

        # Phá thế bế tắc: xe đứng quá lâu thì tính đường vòng tránh xe đang đứng (kể cả đối đầu hai chiều)
        for i in range(len(self.robots)):
            r = self.robots[i]
            if r.manual_hold or r.job is None or len(r.route) <= 1 or r.stall_ticks < 3:
                continue
            tgt = r.replan_target or r.route[-1]
            if r.route[0] == tgt and r.route[1] == tgt:
                continue
            if r.stall_ticks >= 12 and self._retreat_one_cell(i, r):
                stopped.discard(i)
            elif self._try_detour(i, r, tgt):
                stopped.discard(i)
            elif r.stall_ticks >= 6 and self._retreat_one_cell(i, r):
                stopped.discard(i)

        for i, r in enumerate(self.robots):
            nxt = position_at(r.route, 1)
            if nxt != r.route[0] and nxt in static_blk:
                stopped.add(i)
        cascade_stop_conflicts(self.robots, stopped)
        for i in stopped:
            r = self.robots[i]
            r.route.insert(1, r.route[0])
            if not r.manual_hold and "Nhường" not in r.reason and "Giãn cách" not in r.reason:
                r.reason = "Chờ bước đi an toàn"
            if r.job is not None:
                r.job.service_tick += 1

        before = [r.route[0] for r in self.robots]
        after = [position_at(r.route, 1) for r in self.robots]
        if (
            len(set(after)) != len(after)
            or any(a in static_blk and a != b for a, b in zip(after, before))
            or any(manhattan(a, b) > 1 for a, b in zip(before, after))
            or any(a != b and (b, a) in zip(before, after) for a, b in zip(before, after))
        ):
            raise RuntimeError("Lịch di chuyển có xung đột.")
        return before, after


# Mô phỏng và giao diện

@dataclass
class Robot:
    route: List[Tuple[int, int]]
    loaded: bool
    cargo: Optional[str] = None  # loại hàng đang chở (A/B/C/D)
    heading: Tuple[int, int] = (-1, 0)
    automatic: bool = True
    manual_hold: bool = False
    stall_ticks: int = 0
    was_stopped: bool = False
    comm_yields: int = 0
    job: Optional[Job] = None
    orders_done: int = 0
    battery: float = BATTERY_MAX
    distance_cells: int = 0
    charging_state: str = "NONE"  # NONE | WAITING_CHARGE | TO_CHARGE | CHARGING
    charge_slot_idx: Optional[int] = None
    charge_request_tick: int = 0
    wait_steps: int = 0
    charge_wait_steps: int = 0
    # Thuộc tính trạng thái hiển thị và điều khiển
    reason: str = ""
    replan_target: Optional[Tuple[int, int]] = None


class Warehouse(PhanCong, TimDuong, AnToan, SacPin):
    def __init__(
        self,
        seed: Optional[int] = 7,
        dispatch_mode: str = "MIN_COST_FLOW",
        charge_mode: str = "MIN_BATTERY",
        layout_name: str = DEFAULT_LAYOUT,
        learning_path: Optional[Path] = None,
    ):
        self.rng = Random(seed)
        # Blackboard dùng chung (Hopgood Ch. 9.2 & 14.4) + CBR ô hay kẹt (Ch. 6.3) + Explanation (Ch. 2.11)
        self.congestion_map: Dict[Tuple[int, int], float] = defaultdict(float)
        self.explanations: deque = deque(maxlen=25)
        self.nn_eta = NeuralETAPredictor(seed=7 if seed is None else seed)
        self.learning_path = Path(learning_path) if learning_path is not None else None
        self.layout_name = layout_name
        self._learned_layouts = {}
        self._load_learning()
        self._route_fail: Dict[tuple, int] = {}
        CHARGING_SLOTS[:] = DEFAULT_CHARGING_SLOTS
        self.dispatch_mode = dispatch_mode
        self.charge_mode = charge_mode
        self.stopping = False
        self.charged_for_stop: Set[int] = set()
        self.auto_orders = True

        self.c1_blocked = False
        self.c2_blocked = False
        self.temp_obstacles: Set[Tuple[int, int]] = set()
        self.user_add: Set[Tuple[int, int]] = set()     # ô người dùng tự điền thành vật cản
        self.user_remove: Set[Tuple[int, int]] = set()  # ô vật cản gốc người dùng đã xóa
        self.dropoff_cells = DROPOFF_LAYOUTS[layout_name]
        self._bfs_cache: Dict[Tuple[Tuple[int, int], bool, bool], Dict[Tuple[int, int], int]] = {}

        self.stations = [Station(f"Kho {prod}", "pickup", cell, 6, product=prod) for cell, prod in zip(PICKUPS, PICKUP_PRODUCTS)]
        self.stations.extend(
            Station(f"Giao {idx} ({prod})", "dropoff", cell, 0, product=prod)
            for idx, (cell, prod) in enumerate(zip(self.dropoff_cells, DROPOFF_PRODUCTS), start=1)
        )

        self.robots: List[Robot] = [
            Robot([STARTS[i]], loaded=False, battery=BATTERY_MAX)
            for i in range(4)
        ]

        self.tick = 0
        self.orders: List[Order] = []
        self.next_order_id = 1
        self.pending_manual: Dict[int, Tuple[int, int]] = {}
        self.deliveries = 0
        self.on_time_deliveries = 0
        self.late_deliveries = 0
        self.replans = 0
        self.charge_cycles = 0
        self.comm_yield_count = [0]
        self.total_wait_steps = 0
        self.total_charge_wait_steps = 0
        self.notice = "Hệ thống 4 robot · 4 chức năng sẵn sàng."

        targets = [idx for idx, st in enumerate(self.stations) if st.kind == "dropoff"]
        self.rng.shuffle(targets)
        # Hai đợt, mỗi đợt một đơn cho mỗi điểm giao.
        for _ in range(2):
            for st_idx in targets[:4]:
                self.orders.append(Order(self.next_order_id, st_idx, due_tick=220))
                self.next_order_id += 1
            self.dispatch()

    def _load_learning(self):
        if self.learning_path is None:
            return
        try:
            data = json.loads(self.learning_path.read_text(encoding="utf-8"))
            if data["version"] != 1:
                raise ValueError("Phiên bản dữ liệu học không tương thích")
            layouts = {}
            for layout, rows in data["congestion"].items():
                cells = []
                for x, y, value in rows:
                    if not (0 <= x < WIDTH and 0 <= y < HEIGHT and math.isfinite(value) and 0 < value <= 10):
                        raise ValueError("Ô ùn tắc không hợp lệ")
                    cells.append((int(x), int(y), value))
                layouts[layout] = cells
            self.nn_eta.restore(data["eta"])
            self._learned_layouts = layouts
            self.congestion_map.update({(x, y): value for x, y, value in layouts.get(self.layout_name, [])})
        except FileNotFoundError:
            pass
        except (OSError, ValueError, TypeError, KeyError, OverflowError) as error:
            print(f"Không tải được dữ liệu học: {error}")

    def save_learning(self):
        if self.learning_path is None:
            return
        self._learned_layouts[self.layout_name] = [(x, y, score) for (x, y), score in self.congestion_map.items()]
        data = {"version": 1, "eta": self.nn_eta.state(), "congestion": self._learned_layouts}
        temporary = None
        try:
            with NamedTemporaryFile(mode="w", encoding="utf-8", dir=self.learning_path.parent, delete=False) as stream:
                temporary = Path(stream.name)
                json.dump(data, stream, allow_nan=False)
            os.replace(temporary, self.learning_path)
        except (OSError, ValueError) as error:
            print(f"Không lưu được dữ liệu học: {error}")
        finally:
            if temporary is not None:
                temporary.unlink(missing_ok=True)

    def advance(self):
        self.tick += 1
        for i, r in enumerate(self.robots):
            if r.replan_target is None:
                continue
            if r.job is None:
                r.replan_target = None
            elif len(r.route) <= 1 and not r.manual_hold:
                target = r.replan_target
                if self._try_detour(i, r, target):
                    r.replan_target = None
        before, after = self._safe_step()
        for cell, score in list(self.congestion_map.items()):
            if score < 0.06:
                del self.congestion_map[cell]
            else:
                self.congestion_map[cell] = 0.9 * score
        previous_samples = self.nn_eta.samples

        for i, robot in enumerate(self.robots):
            moved = before[i] != after[i]
            if moved:
                robot.stall_ticks = 0
                new_h = (after[i][0] - before[i][0], after[i][1] - before[i][1])
                consume_step_battery(robot, new_h)
                robot.heading = new_h
                robot.was_stopped = False
                robot.distance_cells += 1
            else:
                robot.was_stopped = True
                if len(robot.route) > 1 and (robot.job is None or robot.job.service_tick > SERVICE):
                    robot.stall_ticks += 1
                    robot.wait_steps += 1
                    if not robot.manual_hold and robot.charging_state != "WAITING_CHARGE":
                        cell = before[i]
                        self.congestion_map[cell] = min(10.0, self.congestion_map[cell] + 1.0)
                    self.total_wait_steps += 1
            if robot.charging_state == "WAITING_CHARGE":
                robot.charge_wait_steps += 1
                self.total_charge_wait_steps += 1
            if len(robot.route) > 1:
                robot.route.pop(0)

            if self._charge_at_station(i, robot):
                continue
            self._complete_job(i, robot)

        for idx, target in self.pending_manual.items():
            robot = self.robots[idx]
            if self.stopping or robot.charging_state != "NONE":
                continue
            try:
                route, end = self.make_route(idx, target, SERVICE, return_home=False)
                robot.route = route
                robot.charging_state = "NONE"
                robot.charge_slot_idx = None
                robot.replan_target = None
                robot.job = Job("manual", None, None, end)
                robot.automatic = False
                robot.reason = f"Đi tới {target}"
                self.notice = f"Xe {idx+1} chạy thủ công tới {target}."
            except RuntimeError as err:
                self.notice = f"Xe {idx+1}: {err}"
        self.pending_manual.clear()
        self._refresh_orders()
        self.dispatch()
        if self.nn_eta.samples != previous_samples or self.tick % 50 == 0:
            self.save_learning()

    def toggle_robot_hold(self, idx: int) -> bool:
        r = self.robots[idx]
        if self.stopping:
            return r.manual_hold
        r.manual_hold = not r.manual_hold
        r.reason = "Tạm dừng riêng" if r.manual_hold else "Chạy tiếp"
        self.notice = f"Xe {idx+1}: {'ĐÃ TẠM DỪNG riêng.' if r.manual_hold else 'Tiếp tục chạy.'}"
        return r.manual_hold

    def send_robot_pickup(self, idx: int):
        r = self.robots[idx]
        if self.stopping:
            return
        if r.loaded or r.charging_state != "NONE":
            self.notice = f"Xe {idx+1} cần giao hàng hoặc hoàn tất sạc trước khi lấy thêm."
            return
        r.manual_hold = False
        r.automatic = True
        pickup_idxs = [j for j, st in enumerate(self.stations) if st.kind == "pickup" and st.stock > 0]
        if not pickup_idxs:
            self.notice = "Tất cả trạm Lấy hàng đều đang cạn!"
            return
        pickup_idxs.sort(key=lambda j: manhattan(r.route[0], self.stations[j].cell))
        for p_idx in pickup_idxs:
            try:
                rt, end = self.make_route(idx, self.stations[p_idx].cell, SERVICE, return_home=False)
                r.route = rt
                r.replan_target = None
                r.job = Job("pickup", p_idx, None, end)
                r.reason = f"Lệnh → {self.stations[p_idx].name}"
                self.notice = f"Xe {idx+1} được điều đi {self.stations[p_idx].name}."
                return
            except RuntimeError:
                continue
        self.notice = f"Xe {idx+1} chưa tìm được đường tới trạm Lấy hàng."

    def send_robot_charge(self, idx: int):
        r = self.robots[idx]
        if self.stopping:
            return
        if r.loaded:
            self.notice = f"Xe {idx+1} còn hàng. Hãy giao hoặc bàn giao hàng trước khi sạc."
            return
        r.manual_hold = False
        r.job = None
        if r.charging_state == "NONE":
            r.charging_state = "WAITING_CHARGE"
        self._manage_charging_queue()
        self.notice = f"Xe {idx+1} đã được đưa vào hàng chờ sạc pin."

    def send_robot_home(self, idx: int):
        r = self.robots[idx]
        if self.stopping or r.charging_state != "NONE":
            return
        r.manual_hold = False
        r.automatic = True
        r.job = None
        r.charging_state = "NONE"
        r.charge_slot_idx = None
        try:
            rt, _ = self.make_route(idx, STARTS[idx], 0, return_home=False)
            r.route = rt
            r.reason = "Lệnh về bãi"
            self.notice = f"Xe {idx+1} đang quay về bãi đỗ."
        except RuntimeError as err:
            self.notice = f"Xe {idx+1}: {err}"

    def status_text(self, r: Robot) -> str:
        if r.charging_state == "CHARGING":
            return f"Đang sạc S{(r.charge_slot_idx or 0)+1}"
        if r.charging_state == "TO_CHARGE":
            return f"Vào sạc S{(r.charge_slot_idx or 0)+1}"
        if r.charging_state == "WAITING_CHARGE":
            return "Chờ ô sạc"
        if r.job:
            return {"park": "Về bãi", "pickup": "Đi lấy", "dropoff": "Đi giao", "manual": "Chỉ đích"}.get(r.job.kind, "Đang chạy")
        if r.loaded and len(r.route) <= 1:
            return r.reason if r.reason.startswith("Pin thấp") else f"Có hàng {r.cargo}, chờ giao"
        return "Về bãi" if len(r.route) > 1 else ("Chờ việc" if r.automatic else "Dừng tay")


def open_window(seed: Optional[int] = 7, learning_path: Optional[Path] = None):
    import tkinter as tk
    from tkinter import ttk

    model = Warehouse(seed=seed, learning_path=learning_path)
    root = tk.Tk()
    root.title("Điều phối 4 Robot Giao Hàng (Ma trận 2D · 4 chức năng)")
    root.geometry("1420x860")
    root.configure(bg="#f1f5f9")
    style = ttk.Style()
    style.theme_use("clam")
    style.configure("TFrame", background="#f8fafc")
    style.configure("TLabelframe", background="#f8fafc", foreground="#0f172a")
    style.configure("TLabelframe.Label", background="#f8fafc", foreground="#0f172a", font=("Segoe UI", 9, "bold"))
    style.configure("TLabel", background="#f8fafc", foreground="#0f172a", font=("Segoe UI", 9))
    style.configure("TRadiobutton", background="#f8fafc", foreground="#0f172a", font=("Segoe UI", 9))
    style.configure("TCheckbutton", background="#f8fafc", foreground="#0f172a", font=("Segoe UI", 9))

    # Thanh tiêu đề
    top = tk.Frame(root, bg="#0f172a", height=44)
    top.pack(fill="x")
    tk.Label(
        top,
        text="HỆ THỐNG ĐIỀU PHỐI 4 ROBOT TỰ HÀNH · 4 CHỨC NĂNG (50×50 ô)",
        bg="#0f172a", fg="#f8fafc", font=("Segoe UI", 12, "bold"),
    ).pack(side="left", padx=14, pady=8)
    summary_lbl = tk.Label(top, text="", bg="#0f172a", fg="#38bdf8", font=("Segoe UI", 10, "bold"))
    summary_lbl.pack(side="right", padx=14)

    body = tk.Frame(root, bg="#e2e8f0")
    body.pack(fill="both", expand=True)

    viewport = tk.Canvas(body, bg="#f8fafc", highlightthickness=0)
    viewport.pack(side="left", fill="both", expand=True, padx=4, pady=4)

    right = ttk.Frame(body, width=370, padding=8)
    right.pack(side="right", fill="y", padx=(0, 4), pady=4)
    right.pack_propagate(False)

    paused, fraction = False, 0.0
    last_time = perf_counter()

    def toggle_pause():
        nonlocal paused, fraction
        paused = not paused
        fraction = 0.0
        btn_play.configure(text="Tiếp tục" if paused else "Tạm dừng")

    def reset_sim():
        nonlocal model, fraction, paused
        model.save_learning()
        model = Warehouse(seed=seed, dispatch_mode=var_disp.get(), layout_name=var_layout.get(), learning_path=learning_path)
        fraction, paused = 0.0, False
        btn_play.configure(text="Tạm dừng")

    def section(title):
        box = ttk.LabelFrame(right, text=title, padding=7)
        box.pack(fill="x", pady=(0, 6))
        return box

    controls = ttk.Frame(right)
    controls.pack(fill="x", pady=(0, 8))
    btn_play = ttk.Button(controls, text="Tạm dừng", command=toggle_pause)
    btn_play.pack(side="left", fill="x", expand=True, padx=(0, 4))
    ttk.Button(controls, text="Đặt lại", command=reset_sim).pack(side="left", fill="x", expand=True)
    root.bind("<space>", lambda _event: toggle_pause())

    orders = section("1. Quản lý đơn và phân công thông minh")
    orders_lbl = ttk.Label(orders)
    orders_lbl.pack(anchor="w")
    dispatch_row = ttk.Frame(orders)
    dispatch_row.pack(fill="x", pady=(4, 0))
    var_disp = tk.StringVar(value=model.dispatch_mode)

    def apply_dispatch_mode():
        model.dispatch_mode = var_disp.get()

    for label, mode in (("Min-Cost Flow", "MIN_COST_FLOW"), ("Greedy", "GREEDY")):
        ttk.Radiobutton(dispatch_row, text=label, variable=var_disp, value=mode,
                        command=apply_dispatch_mode).pack(side="left", padx=(0, 6))
    ttk.Button(dispatch_row, text="Đơn gấp", command=lambda: model.add_urgent_order()).pack(side="right")

    routes = section("2. Tìm đường và điều phối không xung đột")
    ttk.Label(routes, text="BFS + Cooperative A*").pack(anchor="w")
    routes_lbl = ttk.Label(routes)
    routes_lbl.pack(anchor="w", pady=(2, 0))

    layout_row = ttk.Frame(routes)
    layout_row.pack(fill="x", pady=(4, 0))
    ttk.Label(layout_row, text="Bản đồ:").pack(side="left", padx=(0, 5))
    var_layout = tk.StringVar(value=DEFAULT_LAYOUT)
    layout_picker = ttk.Combobox(
        layout_row, textvariable=var_layout, values=tuple(DROPOFF_LAYOUTS),
        state="readonly", width=15,
    )
    layout_picker.pack(side="left")
    layout_picker.bind("<<ComboboxSelected>>", lambda _event: reset_sim())

    safety = section("3. Phối hợp tránh va chạm thời gian thực")
    priority_order = sorted(range(4), key=ROBOT_PRIORITY_LEVEL.__getitem__, reverse=True)
    priority_text = " > ".join(f"xe {i + 1}" for i in priority_order)
    avoidance_rules = (
        f"• Trong {COMM_RADIUS} ô: nếu ô kế tiếp trùng một trong hai bước tới "
        "của xe ưu tiên cao hơn, xe ưu tiên thấp chờ một nhịp.",
        f"• Thứ tự ưu tiên: {priority_text}.",
        "• Cùng làn: có thể chờ nếu bước tới làm khoảng cách giảm còn dưới 3 ô.",
        "• Trước khi đi: chặn trùng ô hoặc đổi chỗ đối đầu. "
        "Nếu một xe dừng chắn lối, xe định vào ô đó cũng phải chờ.",
    )
    ttk.Label(safety, text="\n".join(avoidance_rules), wraplength=330,
              justify="left").pack(fill="x")

    energy = section("4. Giám sát năng lượng và sạc tự động")
    veh_labels = []
    for i in range(4):
        row = ttk.Frame(energy)
        row.pack(fill="x", pady=2)
        ttk.Label(row, text=f"Xe {i+1}", foreground=COLORS[i], width=6).pack(side="left")
        label = ttk.Label(row)
        label.pack(side="left", padx=4)
        veh_labels.append(label)

    notice_lbl = ttk.Label(right, wraplength=330, justify="left")
    notice_lbl.pack(fill="x", pady=(2, 0))

    cam_center = [(WIDTH - 1) / 2, (HEIGHT - 1) / 2]
    user_zoom = 1.0
    drag_x = drag_y = 0
    cell_px = 4.0

    def on_2d_press(event):
        nonlocal drag_x, drag_y
        drag_x, drag_y = event.x, event.y

    def on_2d_drag(event):
        nonlocal drag_x, drag_y
        dx, dy = event.x - drag_x, event.y - drag_y
        cam_center[0] = max(0.0, min(WIDTH - 1.0, cam_center[0] - dx / cell_px))
        cam_center[1] = max(0.0, min(HEIGHT - 1.0, cam_center[1] + dy / cell_px))
        drag_x, drag_y = event.x, event.y

    def on_2d_wheel(event):
        nonlocal user_zoom
        factor = 1.12 if event.delta > 0 else 0.89
        user_zoom = max(0.7, min(6.0, user_zoom * factor))

    viewport.bind("<ButtonPress-1>", on_2d_press)
    viewport.bind("<B1-Motion>", on_2d_drag)
    viewport.bind("<MouseWheel>", on_2d_wheel)

    c1_xs = [x for x, _ in C1_CELLS]
    c1_ys = [y for _, y in C1_CELLS]
    c2_xs = [x for x, _ in C2_CELLS]
    c2_ys = [y for _, y in C2_CELLS]
    BOX_HALF = 0.5  # Mỗi ô màu (đỏ, xanh, tím, vàng) đúng bằng một ô ma trận

    def draw():
        nonlocal cell_px
        viewport.delete("scene")
        ch_xs = [x for x, _ in CHARGING_SLOTS]
        ch_ys = [y for _, y in CHARGING_SLOTS]
        w, h = max(viewport.winfo_width(), 400), max(viewport.winfo_height(), 400)
        positions = [r.route[0] for r in model.robots]
        cell_px = min((w - 60) / WIDTH, (h - 50) / HEIGHT) * user_zoom
        ox = w / 2 - cam_center[0] * cell_px
        oy = h / 2 + cam_center[1] * cell_px

        def m2p(x: float, y: float):
            return ox + x * cell_px, oy - y * cell_px

        # 1. Nền ma trận 50x50 + lưới tọa độ
        x0_p, y0_p = m2p(-0.5, HEIGHT - 0.5)
        x1_p, y1_p = m2p(WIDTH - 0.5, -0.5)
        viewport.create_rectangle(x0_p, y0_p, x1_p, y1_p, fill="#ffffff", outline="#334155", width=2, tags="scene")

        for gx in range(0, WIDTH):
            px, _ = m2p(gx, 0)
            col_g = "#64748b" if gx % 10 == 0 else ("#94a3b8" if gx % 5 == 0 else "#cbd5e1")
            w_g = 1.4 if gx % 10 == 0 else 1.0
            viewport.create_line(px, y0_p, px, y1_p, fill=col_g, width=w_g, tags="scene")
            if gx % 10 == 0:
                viewport.create_text(px, y1_p + 10, text=str(gx), fill="#334155", font=("Segoe UI", 8, "bold"), tags="scene")
        for gy in range(0, HEIGHT):
            _, py = m2p(0, gy)
            col_g = "#64748b" if gy % 10 == 0 else ("#94a3b8" if gy % 5 == 0 else "#cbd5e1")
            w_g = 1.4 if gy % 10 == 0 else 1.0
            viewport.create_line(x0_p, py, x1_p, py, fill=col_g, width=w_g, tags="scene")
            if gy % 10 == 0:
                viewport.create_text(x0_p - 14, py, text=str(gy), fill="#334155", font=("Segoe UI", 8, "bold"), tags="scene")

        # 2. Vật cản tĩnh (Kệ và tường bao)
        blocked_now = (set(BASE_BLOCKED) - model.user_remove) | model.user_add
        for gy in range(HEIGHT):
            gx = 0
            while gx < WIDTH:
                if (gx, gy) in blocked_now:
                    start_x = gx
                    while gx < WIDTH and (gx, gy) in blocked_now:
                        gx += 1
                    ax, ay = m2p(start_x - 0.5, gy + 0.5)
                    bx, by = m2p(gx - 0.5, gy - 0.5)
                    viewport.create_rectangle(ax, ay, bx, by, fill="#111827", outline="", tags="scene")
                else:
                    gx += 1

        # Vật cản sự cố tạm thời (nếu có)
        for ox_t, oy_t in model.temp_obstacles:
            ax, ay = m2p(ox_t - 0.5, oy_t + 0.5)
            bx, by = m2p(ox_t + 0.5, oy_t - 0.5)
            viewport.create_rectangle(ax, ay, bx, by, fill="#dc2626", outline="#7f1d1d", width=1, tags="scene")

        # Cửa và khu sạc
        if C1_CELLS:
            ax, ay = m2p(min(c1_xs) - 0.5, max(c1_ys) + 0.5)
            bx, by = m2p(max(c1_xs) + 0.5, min(c1_ys) - 0.5)
            viewport.create_rectangle(ax, ay, bx, by, fill="#dcfce7", outline="#16a34a", width=1.5, tags="scene")
            viewport.create_text(*m2p(sum(c1_xs) / len(c1_xs), sum(c1_ys) / len(c1_ys)), text="C1", fill="#15803d", font=("Segoe UI", 8, "bold"), tags="scene")

        if C2_CELLS:
            ax, ay = m2p(min(c2_xs) - 0.5, max(c2_ys) + 0.5)
            bx, by = m2p(max(c2_xs) + 0.5, min(c2_ys) - 0.5)
            viewport.create_rectangle(ax, ay, bx, by, fill="#dcfce7", outline="#16a34a", width=1.5, tags="scene")
            viewport.create_text(*m2p(sum(c2_xs) / len(c2_xs), sum(c2_ys) / len(c2_ys)), text="C2", fill="#15803d", font=("Segoe UI", 8, "bold"), tags="scene")

        # Khu sạc pin màu xanh dương (tỉ lệ nhỏ gọn vừa khít ô S1..S4)
        c_ax, c_ay = m2p(min(ch_xs) - 0.75, max(ch_ys) + 1.05)
        c_bx, c_by = m2p(max(ch_xs) + 0.75, min(ch_ys) - 0.75)
        viewport.create_rectangle(c_ax, c_ay, c_bx, c_by, fill="#e0f2fe", outline="#0284c7", width=1.5, tags="scene")
        viewport.create_text(*m2p((min(ch_xs) + max(ch_xs)) / 2, max(ch_ys) + 0.72), text="⚡ SẠC", fill="#0369a1", font=("Segoe UI", 7, "bold"), tags="scene")
        for idx_s, (sx, sy) in enumerate(CHARGING_SLOTS, 1):
            ax, ay = m2p(sx - 0.40, sy + 0.40)
            bx, by = m2p(sx + 0.40, sy - 0.40)
            viewport.create_rectangle(ax, ay, bx, by, fill="#bae6fd", outline="#0284c7", width=1.4, tags="scene")
            viewport.create_text(*m2p(sx, sy), text=f"S{idx_s}", fill="#0369a1", font=("Segoe UI", 7, "bold"), tags="scene")

        # 4 ô đỗ nghỉ màu tím (xuất phát & nghỉ sau khi sạc xong)
        for idx_b, (bx_s, by_s) in enumerate(STARTS, 1):
            ax, ay = m2p(bx_s - BOX_HALF, by_s + BOX_HALF)
            bx, by = m2p(bx_s + BOX_HALF, by_s - BOX_HALF)
            viewport.create_rectangle(ax, ay, bx, by, fill="#f3e8ff", outline="#7c3aed", width=1, tags="scene")
            viewport.create_text(*m2p(bx_s, by_s), text=f"B{idx_b}", fill="#6d28d9", font=("Segoe UI", 8, "bold"), tags="scene")
        # 4. 4 kho lấy hàng và 4 điểm giao (Cần hàng -> Đỏ; Đủ hàng -> Xanh)
        pending_st = {o.station_idx for o in model.orders if o.status in ("WAITING", "ASSIGNED")}
        for idx_st, st in enumerate(model.stations):
            x, y = st.cell
            needs_cargo = (st.stock <= 1) if st.kind == "pickup" else (st.stock == 0 or idx_st in pending_st)
            col = "#dc2626" if needs_cargo else "#16a34a"
            bg = "#fee2e2" if needs_cargo else "#dcfce7"
            ax, ay = m2p(x - BOX_HALF, y + BOX_HALF)
            bx, by = m2p(x + BOX_HALF, y - BOX_HALF)
            viewport.create_rectangle(ax, ay, bx, by, fill=bg, outline=col, width=2, tags="scene")
            sx_p, sy_p = m2p(x, y + 2.5)
            if needs_cargo:
                viewport.create_polygon(sx_p, sy_p - 16, sx_p - 8, sy_p - 2, sx_p + 8, sy_p - 2, fill="#dc2626", outline="#ffffff", width=1, tags="scene")
                viewport.create_text(sx_p, sy_p - 7, text="!", fill="#ffffff", font=("Segoe UI", 8, "bold"), tags="scene")
                viewport.create_text(sx_p, sy_p + 6, text=f"{st.name} · CẦN HÀNG", fill="#b91c1c", font=("Segoe UI", 8, "bold"), tags="scene")
            else:
                viewport.create_oval(sx_p - 6, sy_p - 15, sx_p + 6, sy_p - 3, fill="#16a34a", outline="#ffffff", width=1, tags="scene")
                viewport.create_text(sx_p, sy_p - 9, text="✓", fill="#ffffff", font=("Segoe UI", 7, "bold"), tags="scene")
                viewport.create_text(sx_p, sy_p + 6, text=f"{st.name} ({st.stock}/{CAPACITY})", fill="#15803d", font=("Segoe UI", 8, "bold"), tags="scene")

        # 5. Quỹ đạo dự kiến nét đứt trên ma trận 2D
        for i, r in enumerate(model.robots):
            if len(r.route) > 1:
                coords = m2p(*positions[i]) + tuple(v for pt in r.route[1:] for v in m2p(*pt))
                viewport.create_line(*coords, fill=COLORS[i], dash=(5, 4), width=1.6, tags="scene")

        # 7. 4 Xe AMR cam-đen (nhìn từ trên 2D xoay đúng hướng di chuyển)
        for i, (x, y) in enumerate(positions):
            rb = model.robots[i]
            hx, hy = rb.heading
            fx, fy = (hx, hy) if (hx != 0 or hy != 0) else (1, 0)
            rx, ry = -fy, fx

            def r2p(lx: float, ly: float):
                return m2p(x + lx * 0.42 * fx + ly * 0.42 * rx, y + lx * 0.42 * fy + ly * 0.42 * ry)

            def rpoly(pts_local, fill, outline="#0f172a", w_l=1):
                viewport.create_polygon(*[v for pt in pts_local for v in r2p(*pt)], fill=fill, outline=outline, width=w_l, tags="scene")

            c_ax, c_ay = m2p(x - 0.5, y + 0.5)
            c_bx, c_by = m2p(x + 0.5, y - 0.5)
            viewport.create_rectangle(c_ax, c_ay, c_bx, c_by, fill="#fed7aa", outline=COLORS[i], width=1.4, tags="scene")
            # 4 bánh xe đen ở 4 góc
            for wlx, wly in [(-0.75, -0.78), (-0.75, 0.78), (0.70, -0.78), (0.70, 0.78)]:
                rpoly([(wlx - 0.22, wly - 0.10), (wlx + 0.22, wly - 0.10), (wlx + 0.22, wly + 0.10), (wlx - 0.22, wly + 0.10)], "#111827", "#64748b")
            # 2 đĩa LiDAR đỏ góc trước-trái & sau-phải
            r_lid = max(1.5, cell_px * 0.11)
            for llx, lly in [(1.02, -0.74), (-1.02, 0.74)]:
                lxp, lyp = r2p(llx, lly)
                viewport.create_oval(lxp - r_lid, lyp - r_lid, lxp + r_lid, lyp + r_lid, fill="#ef4444", outline="#991b1b", tags="scene")
            # Cản trước đen + Thân vỏ cam
            rpoly([(1.02, -0.68), (1.18, -0.68), (1.18, 0.68), (1.02, 0.68)], "#111827")
            rpoly([(-1.05, -0.72), (1.05, -0.72), (1.05, 0.72), (-1.05, 0.72)], "#f97316", "#1e293b", 1.2)
            # Dải màu nhận diện xe
            rpoly([(-1.02, -0.68), (-0.82, -0.68), (-0.82, 0.68), (-1.02, 0.68)], COLORS[i], "#ffffff")
            # Bảng điều khiển mũi vát (khung xám + màn hình LCD xanh + nút đỏ)
            rpoly([(0.42, -0.34), (0.90, -0.34), (0.90, 0.34), (0.42, 0.34)], "#94a3b8", "#334155")
            rpoly([(0.50, -0.18), (0.82, -0.18), (0.82, 0.18), (0.50, 0.18)], "#1d4ed8", "#0f172a")
            # Kiện hàng vàng trên lưng khi xe đang chở hàng
            if rb.loaded:
                rpoly([(-0.76, -0.42), (0.04, -0.42), (0.04, 0.42), (-0.76, 0.42)], "#facc15", "#713f12", 1.2)

            # Huy hiệu số gọn + thanh pin mảnh ngay trên đầu xe
            pct = round(100 * rb.battery / BATTERY_MAX)
            px, py = m2p(x, y + 1.55)
            badge_col = COLORS[i]
            viewport.create_oval(px - 8, py - 8, px + 8, py + 8, fill=badge_col, outline="#ffffff", width=1.4, tags="scene")
            viewport.create_text(px, py, text=f"{i+1}", fill="#ffffff", font=("Segoe UI", 8, "bold"), tags="scene")
            flag_col = "#dc2626" if rb.loaded else "#ffffff"
            viewport.create_line(px, py - 8, px, py - 24, fill="#334155", width=1.5, tags="scene")
            viewport.create_polygon(px, py - 24, px + 10, py - 20.5, px, py - 17, fill=flag_col, outline="#334155", width=1, tags="scene")
            bar_col = "#16a34a" if pct >= 35 else ("#f59e0b" if pct >= 18 else "#dc2626")
            viewport.create_rectangle(px - 10, py + 10, px + 10, py + 13, fill="#e2e8f0", outline="#64748b", width=0.5, tags="scene")
            viewport.create_rectangle(px - 10, py + 10, px - 10 + max(2, int(20 * pct / 100)), py + 13, fill=bar_col, outline="", tags="scene")

        waiting = sum(order.status == "WAITING" for order in model.orders)
        assigned = sum(order.status == "ASSIGNED" for order in model.orders)
        orders_lbl.configure(text=f"Chờ: {waiting}   ·   Đã gán: {assigned}   ·   Đã giao: {model.deliveries}")
        routes_lbl.configure(text=f"Lập lại tuyến: {model.replans}")
        for robot, label in zip(model.robots, veh_labels):
            pct = 100 * robot.battery / BATTERY_MAX
            label.configure(text=f"{pct:.1f}%  ·  {model.status_text(robot)}")
        summary_lbl.configure(text=f"Tick {model.tick:03d}  ·  Lượt sạc xong: {model.charge_cycles}")
        notice_lbl.configure(text=model.notice)

    def update():
        nonlocal last_time, fraction, paused
        now = perf_counter()
        elapsed = now - last_time
        last_time = now
        if not paused:
            fraction = min(fraction + min(elapsed, 0.1) * 1.5 / STEP_SECONDS, 2.0)
            if fraction >= 1:
                fraction -= 1
                try:
                    model.advance()
                except RuntimeError as err:
                    model.notice = str(err)
                    paused = True
                    btn_play.configure(text="Tiếp tục")
                    fraction = 0.0
        draw()
        root.after(16, update)

    update()
    try:
        root.mainloop()
    finally:
        model.save_learning()


def run_check(seed: int = 7):
    print(f"=== KIỂM THỬ HỆ THỐNG 4 ROBOT - 4 CHỨC NĂNG (seed={seed}) ===")
    for layout in DROPOFF_LAYOUTS:
        w = Warehouse(seed=seed, layout_name=layout)
        for station in w.stations:
            bfs = w.get_bfs(station.cell)
            assert all(base in bfs for base in STARTS), f"Mất liên thông ở {layout}: {station.name}"
    print("  [PASS] BFS: Xe tới được các trạm lấy/giao trên cả 4 bản đồ.")

    for mode in ("GREEDY", "MIN_COST_FLOW"):
        w = Warehouse(seed=seed, dispatch_mode=mode, charge_mode="MIN_BATTERY")
        for t in range(450):
            if t == 120:
                w.add_urgent_order()
            w.advance()
        print(
            f"  [PASS] {mode:14s}: Giao={w.deliveries:2d} | Đúng hạn={w.on_time_deliveries:2d} "
            f"| Đổi lịch={w.replans:2d} | Nhường(8ô)={w.comm_yield_count[0]:2d} | Chờ={w.total_wait_steps:2d} | 0 xung đột"
        )


def run_forever(seed: int = 7, mode: str = "MIN_COST_FLOW", report_every: int = 500, learning_path: Optional[Path] = None):
    """Chạy mô phỏng vô hạn không cần cửa sổ, in thống kê định kỳ. Nhấn Ctrl+C để dừng."""
    w = Warehouse(seed=seed, dispatch_mode=mode, charge_mode="MIN_BATTERY", learning_path=learning_path)
    errors = 0
    print(f"=== CHẠY VÔ HẠN (seed={seed}, {mode}) · Ctrl+C để dừng ===")
    try:
        while True:
            try:
                w.advance()
            except RuntimeError as err:
                errors += 1
                w.notice = str(err)
            if w.tick % report_every == 0:
                max_stall = max(r.stall_ticks for r in w.robots)
                print(
                    f"tick {w.tick:7d} | giao {w.deliveries:5d} | đúng hạn {w.on_time_deliveries:5d} "
                    f"| sạc {w.charge_cycles:4d} | đổi lịch {w.replans:5d} | chờ {w.total_wait_steps:6d} "
                    f"| đứng lâu nhất {max_stall:4d} | lỗi xung đột {errors}"
                )
    except KeyboardInterrupt:
        print(f"\nĐã dừng ở tick {w.tick}. Tổng giao {w.deliveries} đơn.")
    finally:
        w.save_learning()


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Chạy kiểm thử không cần cửa sổ.")
    parser.add_argument("--infinite", action="store_true", help="Chạy vô hạn không cần cửa sổ, in thống kê định kỳ.")
    parser.add_argument("--seed", type=int, default=7, help="Seed cố định.")
    parser.add_argument("--no-memory", action="store_true", help="Học trong lượt hiện tại, không đọc/ghi dữ liệu giữa các lượt.")
    args = parser.parse_args()
    learning_path = None if args.no_memory else Path(__file__).resolve().with_name("AMR_kinh_nghiem.json")
    if args.check:
        run_check(args.seed)
    elif args.infinite:
        run_forever(args.seed, learning_path=learning_path)
    else:
        open_window(args.seed, learning_path=learning_path)


if __name__ == "__main__":
    main()
