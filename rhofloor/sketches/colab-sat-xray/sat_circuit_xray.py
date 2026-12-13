#!/usr/bin/env python3
"""
Sketch 13 — "Turning On the Lights Inside a Tiny Dark Room"
Exact SAT / CP-SAT Circuit Synthesis (MC, B_2, Depth-2 TC^0) on:
  - secp / prime elliptic curves (n != p)
  - Anomalous one-clock elliptic curves (n = p, Smart's attack loophole)
  - Single-clock affine maps (aff_shift, aff_full)
  - Haar-random permutations (rand_perm) & negation-symmetric random permutations (rand_sym)

Designed to run on an ephemeral Google Colab CPU runtime with python-sat (CaDiCaL195)
and Google OR-Tools (CP-SAT). Every synthesized circuit is independently evaluated on
100% of its active domain and verified against exact UNSAT/SAT optimality bounds.
"""

from __future__ import annotations

import argparse
import json
import math
import multiprocessing
import os
import pickle
import platform
import random
import statistics
import sys
import tempfile
import threading
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple


# =============================================================================
# 1. Exact Number Theory, Toy Curve Ladder, Smart p-adic Lift, & Controls
# =============================================================================

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def ec_add(P: Optional[Tuple[int, int]], Q: Optional[Tuple[int, int]], a: int, mod: int) -> Optional[Tuple[int, int]]:
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % mod == 0:
        return None
    if x1 == x2 and y1 == y2:
        num = (3 * x1 * x1 + a) % mod
        den = (2 * y1) % mod
    else:
        num = (y2 - y1) % mod
        den = (x2 - x1) % mod
    lam = (num * pow(den, -1, mod)) % mod
    x3 = (lam * lam - x1 - x2) % mod
    y3 = (lam * (x1 - x3) - y1) % mod
    return (x3, y3)


def ec_mul(k: int, P: Optional[Tuple[int, int]], a: int, mod: int) -> Optional[Tuple[int, int]]:
    R: Optional[Tuple[int, int]] = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, mod)
        Q = ec_add(Q, Q, a, mod)
        k >>= 1
    return R


def enumerate_curve(p: int, a: int, b: int) -> Dict[str, Any]:
    """Exhaustively enumerate E(F_p): y^2 = x^3 + ax + b mod p, verify prime order n, and pick canonical G."""
    assert is_prime(p) and p >= 5
    disc = (4 * a * a * a + 27 * b * b) % p
    assert disc != 0, f"Singular curve p={p}, a={a}, b={b}"
    pts: List[Tuple[int, int]] = []
    valid_xs: List[int] = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        ys = [y for y in range(p) if (y * y) % p == rhs]
        if ys:
            valid_xs.append(x)
            for y in ys:
                pts.append((x, y))
    n = len(pts) + 1
    assert is_prime(n), f"Curve p={p}, a={a}, b={b} has non-prime order n={n}"
    # Deterministic generator: smallest x, smallest even y (or smallest y)
    G = sorted(pts, key=lambda pt: (pt[0], pt[1]))[0]
    assert ec_mul(n, G, a, p) is None
    # Build discrete log table k -> P and P -> k
    k_to_pt: Dict[int, Tuple[int, int]] = {}
    pt_to_k: Dict[Tuple[int, int], int] = {}
    cur = G
    for k in range(1, n):
        assert cur is not None
        k_to_pt[k] = cur
        pt_to_k[cur] = k
        cur = ec_add(cur, G, a, p)
    assert cur is None and len(pt_to_k) == n - 1
    bx = p.bit_length()
    # Verify negation symmetry: f(x, y_sign) = g(x) ^ y_sign
    g_of_x: Dict[int, int] = {}
    for x in valid_xs:
        ys = [y for y in range(p) if (y * y) % p == (x * x * x + a * x + b) % p]
        assert len(ys) == 2 and (ys[0] + ys[1]) % p == 0 and (ys[0] & 1) != (ys[1] & 1)
        for y in ys:
            ysign = y & 1
            k = pt_to_k[(x, y)]
            if ysign == 0:
                g_of_x[x] = k & 1
        for y in ys:
            assert (pt_to_k[(x, y)] & 1) == (g_of_x[x] ^ (y & 1))
    return {
        "p": p,
        "a": a,
        "b": b,
        "n": n,
        "bx": bx,
        "d_comp": bx + 1,
        "G": G,
        "is_anomalous": (n == p),
        "is_glv_a0": (a == 0 and p % 3 == 1),
        "valid_xs": valid_xs,
        "k_to_pt": k_to_pt,
        "pt_to_k": pt_to_k,
        "g_of_x": g_of_x,
    }


def int_to_bits(val: int, width: int) -> Tuple[int, ...]:
    """LSB-first bit tuple of length width."""
    return tuple((val >> i) & 1 for i in range(width))


def build_is_valid_x_instance(curve: Dict[str, Any], total: bool) -> Tuple[int, List[Tuple[Tuple[int, ...], int]]]:
    bx = curve["bx"]
    p = curve["p"]
    vset = set(curve["valid_xs"])
    domain = range(1 << bx) if total else range(p)
    pts = [(int_to_bits(x, bx), 1 if x in vset else 0) for x in domain]
    return bx, pts


def build_curve_lsb_instance(curve: Dict[str, Any], total: bool) -> Tuple[int, List[Tuple[Tuple[int, ...], int]]]:
    """Compressed input (x_0..x_{bx-1}, y_sign) -> lsb(k)."""
    bx = curve["bx"]
    d = bx + 1
    p = curve["p"]
    vset = set(curve["valid_xs"])
    g_of_x = curve["g_of_x"]
    pts: List[Tuple[Tuple[int, ...], int]] = []
    if not total:
        for x in curve["valid_xs"]:
            xb = int_to_bits(x, bx)
            for ysign in (0, 1):
                pts.append((xb + (ysign,), g_of_x[x] ^ ysign))
    else:
        for x in range(1 << bx):
            xb = int_to_bits(x, bx)
            for ysign in (0, 1):
                if x < p and x in vset:
                    pts.append((xb + (ysign,), g_of_x[x] ^ ysign))
                else:
                    pts.append((xb + (ysign,), 0))
    return d, pts


def build_curve_gx_instance(curve: Dict[str, Any]) -> Tuple[int, List[Tuple[Tuple[int, ...], int]]]:
    """Reduced x-only base function g(x) = lsb(k(x, y_even)) on valid_xs (in-curve)."""
    bx = curve["bx"]
    pts = [(int_to_bits(x, bx), curve["g_of_x"][x]) for x in curve["valid_xs"]]
    return bx, pts


def build_affine_lsb_instance(
    n: int, mode: str, total: bool = False, bx_override: Optional[int] = None
) -> Tuple[int, List[Tuple[Tuple[int, ...], int]], Dict[str, int]]:
    """
    Single-clock control on exact order n:
      u(k) = (a * k + c) mod n for k in {1..n-1}  (|active domain| = n - 1).
    Uses non-power-of-2 shift c and golden-ratio odd multiplier a coprime to n.
    """
    assert is_prime(n)
    bx = bx_override if bx_override is not None else n.bit_length()
    # Pick non-power-of-2 shift c ~ 0.37 * n
    c = max(3, int(round(0.37 * n)))
    if (c & (c - 1)) == 0:
        c += 1
    if c >= n:
        c = n - 2
    if mode == "aff_shift":
        a = 1
    elif mode == "aff_full":
        a = max(3, int(round(0.61803398875 * n)))
        if a % 2 == 0:
            a += 1
        while a >= n or a in (1, n - 1) or math.gcd(a, n) != 1:
            a = (a + 2) % n
            if a < 2:
                a = 3
    else:
        raise ValueError(f"Unknown affine mode {mode}")
    u_to_k = {(a * k + c) % n: k for k in range(1, n)}
    pts: List[Tuple[Tuple[int, ...], int]] = []
    if not total:
        for u in sorted(u_to_k.keys()):
            pts.append((int_to_bits(u, bx), u_to_k[u] & 1))
    else:
        for u in range(1 << bx):
            pts.append((int_to_bits(u, bx), (u_to_k[u] & 1) if u in u_to_k else 0))
    ainv = pow(a, -1, n)
    meta = {"n": n, "a": a, "c": c, "a_inv": ainv, "bx": bx}
    return bx, pts, meta


def build_random_perm_instances(
    ref_d: int,
    ref_pts: List[Tuple[Tuple[int, ...], int]],
    n_seeds: int = 5,
    base_seed: int = 13000,
    total_bits: Optional[int] = None,
) -> List[List[Tuple[Tuple[int, ...], int]]]:
    """
    Control C1 (rand_perm): Haar-random permutation of labels on the EXACT same active
    input subset and EXACT same output Hamming weight as ref_pts.
    """
    xs = [x for x, _ in ref_pts]
    ys = [y for _, y in ref_pts]
    out: List[List[Tuple[Tuple[int, ...], int]]] = []
    for s in range(n_seeds):
        rng = random.Random(base_seed + 97 * s + 13 * len(ref_pts) + ref_d)
        perm_ys = list(ys)
        rng.shuffle(perm_ys)
        if total_bits is None:
            out.append(list(zip(xs, perm_ys)))
        else:
            active_map = dict(zip(xs, perm_ys))
            full = []
            for v in range(1 << total_bits):
                xb = int_to_bits(v, total_bits)
                full.append((xb, active_map.get(xb, 0)))
            out.append(full)
    return out


def build_random_sym_instances(
    curve: Dict[str, Any],
    n_seeds: int = 5,
    base_seed: int = 26000,
    total: bool = False,
) -> List[List[Tuple[Tuple[int, ...], int]]]:
    """
    Control C2 (rand_sym): Haar-random negation-symmetric function f(x, y_sign) = g_rand(x) ^ y_sign
    on the EXACT same valid_xs and exact same g(x) Hamming weight as curve!
    Isolates pure negation symmetry from any elliptic-curve structure.
    """
    bx = curve["bx"]
    valid_xs = curve["valid_xs"]
    orig_g = [curve["g_of_x"][x] for x in valid_xs]
    vset = set(valid_xs)
    out: List[List[Tuple[Tuple[int, ...], int]]] = []
    for s in range(n_seeds):
        rng = random.Random(base_seed + 131 * s + 17 * curve["p"] + 3 * curve["n"])
        perm_g = list(orig_g)
        rng.shuffle(perm_g)
        g_map = dict(zip(valid_xs, perm_g))
        pts: List[Tuple[Tuple[int, ...], int]] = []
        if not total:
            for x in valid_xs:
                xb = int_to_bits(x, bx)
                for ysign in (0, 1):
                    pts.append((xb + (ysign,), g_map[x] ^ ysign))
        else:
            for x in range(1 << bx):
                xb = int_to_bits(x, bx)
                for ysign in (0, 1):
                    if x in vset:
                        pts.append((xb + (ysign,), g_map[x] ^ ysign))
                    else:
                        pts.append((xb + (ysign,), 0))
        out.append(pts)
    return out


def build_random_validx_instances(
    curve: Dict[str, Any],
    total: bool,
    n_seeds: int = 5,
    base_seed: int = 39000,
) -> List[List[Tuple[Tuple[int, ...], int]]]:
    """Random subset of [0, p-1] with exact same cardinality as valid_xs."""
    bx = curve["bx"]
    p = curve["p"]
    hw = len(curve["valid_xs"])
    out: List[List[Tuple[Tuple[int, ...], int]]] = []
    for s in range(n_seeds):
        rng = random.Random(base_seed + 151 * s + 19 * p + 7 * hw)
        chosen = set(rng.sample(range(p), hw))
        dom = range(1 << bx) if total else range(p)
        out.append([(int_to_bits(x, bx), 1 if x in chosen else 0) for x in dom])
    return out


# =============================================================================
# 2. Exact F_2 Minimum Algebraic Degree (Sound Lower Bound: MC >= min_deg - 1)
# =============================================================================

def _gf2_is_consistent(rows: List[int], rhs: List[int], ncols: int) -> bool:
    """Check if A x = b has a solution over GF(2) using bitmask Gaussian elimination."""
    pivots: Dict[int, Tuple[int, int]] = {}
    for row, b in zip(rows, rhs):
        r = row
        v = b
        while r:
            msb = r.bit_length() - 1
            if msb in pivots:
                pr, pv = pivots[msb]
                r ^= pr
                v ^= pv
            else:
                pivots[msb] = (r, v)
                break
        else:
            if v != 0:
                return False
    return True


def min_f2_degree(d: int, pts: Sequence[Tuple[Tuple[int, ...], int]]) -> int:
    """
    Exact minimum F_2 polynomial degree of any Boolean function agreeing with pts on D.
    By Boyar-Peralta / LayerSliceMCFloor.f2Degree_le_mcSize_add_one:
      MC(f) >= min_f2_degree(f) - 1  (100% mathematically sound lower bound!).
    """
    ys = [y for _, y in pts]
    if all(y == ys[0] for y in ys):
        return 0
    # Generate monomials by degree
    monos: List[Tuple[int, ...]] = [()]
    for deg in range(1, d + 1):
        # Add all combinations of size deg
        from itertools import combinations
        monos.extend(combinations(range(d), deg))
        rows: List[int] = []
        for xb, _ in pts:
            mask = 0
            for idx, mono in enumerate(monos):
                val = 1
                for j in mono:
                    if xb[j] == 0:
                        val = 0
                        break
                if val:
                    mask |= (1 << idx)
            rows.append(mask)
        if _gf2_is_consistent(rows, ys, len(monos)):
            return deg
    return d


def find_affine_solution_f2(d: int, pts: Sequence[Tuple[Tuple[int, ...], int]]) -> Optional[Tuple[int, List[int]]]:
    """Solve c0 ^ xor_j c_j x_j = y over GF(2), returning (c0, [c_0..c_{d-1}]) if SAT."""
    ncols = d + 1
    pivots: Dict[int, Tuple[int, int]] = {}
    for xb, y in pts:
        r = 1  # bit 0 = constant 1
        for j in range(d):
            if xb[j]:
                r |= (1 << (j + 1))
        v = y
        while r:
            msb = r.bit_length() - 1
            if msb in pivots:
                pr, pv = pivots[msb]
                r ^= pr
                v ^= pv
            else:
                pivots[msb] = (r, v)
                break
        else:
            if v != 0:
                return None
    # Back-substitute (free variables = 0)
    sol = [0] * ncols
    for col in sorted(pivots.keys()):
        r, v = pivots[col]
        val = v
        for j in range(col):
            if (r >> j) & 1:
                val ^= sol[j]
        sol[col] = val
    return sol[0], sol[1:]


# =============================================================================
# 3. Exp 1 Engine: Exact Minimum Multiplicative Complexity (MC) via CaDiCaL195
# =============================================================================

class CNFBuilder:
    def __init__(self) -> None:
        self.next_var = 1
        self.clauses: List[List[int]] = []

    def new_var(self) -> int:
        v = self.next_var
        self.next_var += 1
        return v

    def add(self, clause: List[int]) -> None:
        self.clauses.append(clause)

    def add_and(self, a: int, b: int) -> int:
        z = self.new_var()
        self.clauses.append([-z, a])
        self.clauses.append([-z, b])
        self.clauses.append([z, -a, -b])
        return z

    def add_xor2(self, a: int, b: int) -> int:
        z = self.new_var()
        self.clauses.append([-z, a, b])
        self.clauses.append([-z, -a, -b])
        self.clauses.append([z, -a, b])
        self.clauses.append([z, a, -b])
        return z

    def add_xor_list(self, lits: List[int]) -> Optional[int]:
        """Return var equal to XOR of lits, or None if lits is empty (meaning constant 0)."""
        if not lits:
            return None
        if len(lits) == 1:
            return lits[0]
        cur = lits[0]
        for lit in lits[1:]:
            cur = self.add_xor2(cur, lit)
        return cur

    def enforce_xor_const(self, lits: List[int], target: int) -> None:
        """Enforce XOR(lits) == target (0 or 1)."""
        if not lits:
            if target == 1:
                self.clauses.append([])  # UNSAT
            return
        if len(lits) == 1:
            self.clauses.append([lits[0] if target == 1 else -lits[0]])
            return
        cur = lits[0]
        for lit in lits[1:-1]:
            cur = self.add_xor2(cur, lit)
        last = lits[-1]
        if target == 1:
            self.clauses.append([cur, last])
            self.clauses.append([-cur, -last])
        else:
            self.clauses.append([-cur, last])
            self.clauses.append([cur, -last])

    def add_lex_lt(self, vec_a: List[int], vec_b: List[int], strict: bool, guard: Optional[int] = None) -> None:
        """
        Enforce guard -> (vec_a < vec_b) if strict else (vec_a <= vec_b) lexicographically (index 0 = MSB).
        100% sound Tseitin comparator chain.
        """
        assert len(vec_a) == len(vec_b)
        eq_prev = guard  # None means unconditional True
        for k, (av, bv) in enumerate(zip(vec_a, vec_b)):
            if eq_prev is None:
                # Forbid (av=1, bv=0)
                self.clauses.append([-av, bv])
            else:
                self.clauses.append([-eq_prev, -av, bv])
            if k < len(vec_a) - 1 or strict:
                eq_next = self.new_var()
                if eq_prev is None:
                    self.clauses.append([-eq_next, -av, bv])
                    self.clauses.append([-eq_next, av, -bv])
                    self.clauses.append([-av, -bv, eq_next])
                    self.clauses.append([av, bv, eq_next])
                else:
                    self.clauses.append([-eq_next, eq_prev])
                    self.clauses.append([-eq_next, -av, bv])
                    self.clauses.append([-eq_next, av, -bv])
                    self.clauses.append([-eq_prev, -av, -bv, eq_next])
                    self.clauses.append([-eq_prev, av, bv, eq_next])
                eq_prev = eq_next
        if strict:
            assert eq_prev is not None
            self.clauses.append([-eq_prev])


def _cadical_worker(clauses: List[List[int]], out_file: str) -> None:
    from pysat.solvers import Solver
    with Solver(name="cadical195", bootstrap_with=clauses) as s:
        res = s.solve()
        model = s.get_model() if res is True else None
    with open(out_file, "wb") as f:
        pickle.dump((res, model), f, protocol=pickle.HIGHEST_PROTOCOL)


def solve_cnf_timed(clauses: List[List[int]], timeout_s: float) -> Tuple[Optional[bool], Optional[List[int]], float]:
    """
    Run CaDiCaL195 with a 100%-hard OS-enforced wall-clock timeout.
    Fast path: small CNFs (< 1200 clauses) first try a quick 30k-conflict budget in-process
    (sub-millisecond); anything unresolved or larger runs in a forked child process killed
    hard via SIGKILL at timeout_s so no solve can ever hang.
    """
    from pysat.solvers import Solver

    t0 = time.perf_counter()
    if len(clauses) < 1200:
        with Solver(name="cadical195", bootstrap_with=clauses) as s:
            s.conf_budget(30000)
            res = s.solve_limited()
            if res is not None:
                model = s.get_model() if res is True else None
                return res, model, time.perf_counter() - t0

    rem = max(0.2, timeout_s - (time.perf_counter() - t0))
    fd, tmp_path = tempfile.mkstemp(prefix="sat_xray_", suffix=".pkl")
    os.close(fd)
    ctx = multiprocessing.get_context("fork")
    proc = ctx.Process(target=_cadical_worker, args=(clauses, tmp_path))
    proc.start()
    proc.join(timeout=rem)
    if proc.is_alive():
        proc.kill()
        proc.join()
        try:
            os.remove(tmp_path)
        except OSError:
            pass
        return None, None, time.perf_counter() - t0
    try:
        with open(tmp_path, "rb") as f:
            res, model = pickle.load(f)
    except Exception:
        res, model = None, None
    finally:
        try:
            os.remove(tmp_path)
        except OSError:
            pass
    return res, model, time.perf_counter() - t0


def run_parallel_tasks(fn, items: List[Any], max_workers: int = 5) -> List[Any]:
    """Fork-parallel map for independent SAT tasks (used strictly BEFORE ortools is imported!)."""
    if len(items) <= 1 or max_workers <= 1:
        return [fn(it) for it in items]
    ctx = multiprocessing.get_context("fork")
    results_out: List[Any] = [None] * len(items)
    tmp_files: List[str] = []
    procs: List[Tuple[int, Any, str]] = []

    def _run_one(idx: int, item: Any, path: str) -> None:
        val = fn(item)
        with open(path, "wb") as f:
            pickle.dump(val, f, protocol=pickle.HIGHEST_PROTOCOL)

    active: List[Tuple[int, Any, str]] = []
    queue = list(enumerate(items))
    while queue or active:
        while queue and len(active) < max_workers:
            idx, item = queue.pop(0)
            fd, path = tempfile.mkstemp(prefix="sat_par_", suffix=".pkl")
            os.close(fd)
            p = ctx.Process(target=_run_one, args=(idx, item, path))
            p.start()
            active.append((idx, p, path))
        time.sleep(0.02)
        still_active = []
        for idx, p, path in active:
            if not p.is_alive():
                p.join()
                with open(path, "rb") as f:
                    results_out[idx] = pickle.load(f)
                try:
                    os.remove(path)
                except OSError:
                    pass
            else:
                still_active.append((idx, p, path))
        active = still_active
    return results_out


def verify_and_dissect_mc_circuit(
    d: int,
    pts: Sequence[Tuple[Tuple[int, ...], int]],
    circuit: Dict[str, Any],
    input_names: Optional[List[str]] = None,
) -> Dict[str, Any]:
    """Independently evaluate an extracted MC circuit on 100% of D and analyze its anatomy."""
    gates = circuit["gates"]  # list of (a_mask_list, b_mask_list)
    c0 = circuit["c0"]
    c_vec = circuit["c_vec"]
    m = len(gates)
    if input_names is None:
        input_names = [f"x{j}" for j in range(d)]

    # Verify 100% of active points
    for xb, target_y in pts:
        vals = list(xb)
        for a_vec, b_vec in gates:
            lv = 0
            for k, bit in enumerate(a_vec):
                if bit:
                    lv ^= vals[k]
            rv = 0
            for k, bit in enumerate(b_vec):
                if bit:
                    rv ^= vals[k]
            vals.append(lv & rv)
        ov = c0
        for k, bit in enumerate(c_vec):
            if bit:
                ov ^= vals[k]
        assert ov == target_y, f"MC verification failed on {xb}: got {ov}, expected {target_y}"

    # Anatomy: AND-depth, XOR fan-in, input cone of each signal
    and_depth = [0] * d
    input_cones = [{j} for j in range(d)]
    xor_fanins: List[int] = []
    and_uses_last_input = False
    blueprint_lines: List[str] = []

    def fmt_lin(vec: List[int], const: int = 0) -> str:
        terms = []
        if const:
            terms.append("1")
        for k, bit in enumerate(vec):
            if bit:
                terms.append(input_names[k] if k < d else f"g{k - d + 1}")
        return " ^ ".join(terms) if terms else "0"

    for i, (a_vec, b_vec) in enumerate(gates):
        l_terms = [k for k, bit in enumerate(a_vec) if bit]
        r_terms = [k for k, bit in enumerate(b_vec) if bit]
        xor_fanins.append(len(l_terms))
        xor_fanins.append(len(r_terms))
        d_l = max((and_depth[k] for k in l_terms), default=0)
        d_r = max((and_depth[k] for k in r_terms), default=0)
        and_depth.append(1 + max(d_l, d_r))
        cone = set()
        for k in l_terms + r_terms:
            cone |= input_cones[k]
        input_cones.append(cone)
        if (d - 1) in cone:
            and_uses_last_input = True
        blueprint_lines.append(f"g{i+1} = ({fmt_lin(a_vec)}) & ({fmt_lin(b_vec)})")

    out_terms = [k for k, bit in enumerate(c_vec) if bit]
    xor_fanins.append(len(out_terms) + (1 if c0 else 0))
    total_and_depth = max((and_depth[k] for k in out_terms), default=0)
    blueprint_lines.append(f"out = {fmt_lin(c_vec, c0)}")

    return {
        "verified_points": len(pts),
        "mc": m,
        "and_depth": total_and_depth,
        "xor_fanin_mean": round(sum(xor_fanins) / max(1, len(xor_fanins)), 2),
        "xor_fanin_max": max(xor_fanins, default=0),
        "last_bit_in_and_cone": and_uses_last_input,
        "last_bit_in_output_xor": bool(c_vec[d - 1]) if d > 0 else False,
        "blueprint": " ; ".join(blueprint_lines),
    }


def solve_mc_fixed(
    d: int,
    pts: Sequence[Tuple[Tuple[int, ...], int]],
    m: int,
    timeout_s: float = 15.0,
) -> Tuple[Optional[bool], Optional[Dict[str, Any]], float]:
    """Exact Stoffelen / Boyar-Peralta SAT test for MC <= m."""
    if m == 0:
        t0 = time.perf_counter()
        sol = find_affine_solution_f2(d, pts)
        el = time.perf_counter() - t0
        if sol is None:
            return False, None, el
        return True, {"gates": [], "c0": sol[0], "c_vec": sol[1]}, el

    cnf = CNFBuilder()
    a_vars: List[List[int]] = []
    b_vars: List[List[int]] = []
    for i in range(m):
        ki = d + i
        av = [cnf.new_var() for _ in range(ki)]
        bv = [cnf.new_var() for _ in range(ki)]
        a_vars.append(av)
        b_vars.append(bv)
        # Nonzero a_i and strict lex(a_i) < lex(b_i)
        cnf.add(av)
        cnf.add_lex_lt(av, bv, strict=True)

    c0 = cnf.new_var()
    c_vars = [cnf.new_var() for _ in range(d + m)]

    # Minimality symmetry breaking: last gate used in output, every gate used downstream
    cnf.add([c_vars[d + m - 1]])
    for i in range(m - 1):
        uses = [c_vars[d + i]]
        for j in range(i + 1, m):
            uses.append(a_vars[j][d + i])
            uses.append(b_vars[j][d + i])
        cnf.add(uses)

    # Adjacent independent gate ordering: if gate i+1 does not use gate i, lex(a_i) <= lex(a_{i+1}[:d+i])
    for i in range(m - 1):
        indep = cnf.new_var()
        u_a = a_vars[i + 1][d + i]
        u_b = b_vars[i + 1][d + i]
        # indep <-> (~u_a & ~u_b)
        cnf.add([-indep, -u_a])
        cnf.add([-indep, -u_b])
        cnf.add([indep, u_a, u_b])
        cnf.add_lex_lt(a_vars[i], a_vars[i + 1][: d + i], strict=False, guard=indep)

    # Point evaluation constraints (constant-folded input bits!)
    for xb, target_y in pts:
        g_vals: List[int] = []
        for i in range(m):
            l_lits = [a_vars[i][j] for j in range(d) if xb[j] == 1]
            r_lits = [b_vars[i][j] for j in range(d) if xb[j] == 1]
            for k in range(i):
                l_lits.append(cnf.add_and(a_vars[i][d + k], g_vals[k]))
                r_lits.append(cnf.add_and(b_vars[i][d + k], g_vals[k]))
            lv = cnf.add_xor_list(l_lits)
            rv = cnf.add_xor_list(r_lits)
            if lv is None or rv is None:
                # Gate output is constant 0
                gv = cnf.new_var()
                cnf.add([-gv])
            else:
                gv = cnf.add_and(lv, rv)
            g_vals.append(gv)
        out_lits = [c0] + [c_vars[j] for j in range(d) if xb[j] == 1]
        for k in range(m):
            out_lits.append(cnf.add_and(c_vars[d + k], g_vals[k]))
        cnf.enforce_xor_const(out_lits, target_y)

    res, model, elapsed = solve_cnf_timed(cnf.clauses, timeout_s)
    if res is not True or model is None:
        return res, None, elapsed
    mset = set(v for v in model if v > 0)
    gates = []
    for i in range(m):
        av = [1 if v in mset else 0 for v in a_vars[i]]
        bv = [1 if v in mset else 0 for v in b_vars[i]]
        gates.append((av, bv))
    circuit = {
        "gates": gates,
        "c0": 1 if c0 in mset else 0,
        "c_vec": [1 if v in mset else 0 for v in c_vars],
    }
    return True, circuit, elapsed


def find_exact_mc(
    d: int,
    pts: Sequence[Tuple[Tuple[int, ...], int]],
    timeout_per_m: float = 15.0,
    max_m: int = 8,
    input_names: Optional[List[str]] = None,
) -> Dict[str, Any]:
    """Find exact minimum MC with UNSAT certificate at m-1 and SAT blueprint at m."""
    t_start = time.perf_counter()
    deg_lb = min_f2_degree(d, pts)
    mc_lb = max(0, deg_lb - 1)
    trace: List[Dict[str, Any]] = []
    proven_unsat_up_to = mc_lb - 1  # mathematically proven via f2Degree <= MC + 1!

    for m in range(mc_lb, max_m + 1):
        res, circuit, el = solve_mc_fixed(d, pts, m, timeout_s=timeout_per_m)
        status = "SAT" if res is True else ("UNSAT" if res is False else "TIMEOUT")
        trace.append({"m": m, "status": status, "sec": round(el, 3)})
        if res is True and circuit is not None:
            anatomy = verify_and_dissect_mc_circuit(d, pts, circuit, input_names=input_names)
            exact = (proven_unsat_up_to == m - 1)
            return {
                "status": "EXACT" if exact else "UPPER_BOUND",
                "mc": m,
                "mc_lb": proven_unsat_up_to + 1,
                "min_f2_deg": deg_lb,
                "total_sec": round(time.perf_counter() - t_start, 3),
                "trace": trace,
                "anatomy": anatomy,
            }
        elif res is False:
            proven_unsat_up_to = m
        else:
            # Timed out at m — stop ascending
            return {
                "status": "TIMEOUT",
                "mc": None,
                "mc_lb": proven_unsat_up_to + 1,
                "min_f2_deg": deg_lb,
                "total_sec": round(time.perf_counter() - t_start, 3),
                "trace": trace,
                "anatomy": None,
            }
    return {
        "status": "EXCEEDED_MAX_M",
        "mc": None,
        "mc_lb": proven_unsat_up_to + 1,
        "min_f2_deg": deg_lb,
        "total_sec": round(time.perf_counter() - t_start, 3),
        "trace": trace,
        "anatomy": None,
    }


# =============================================================================
# 4. Exp 2 Engine: Exact Minimum General B_2 Gate Count & Mandatory XOR Fraction
# =============================================================================

B2_NAMES = {
    (0, 0, 0, 0): "CONST0",
    (0, 0, 0, 1): "AND",
    (0, 0, 1, 0): "AND_NB",
    (0, 0, 1, 1): "PROJ_A",
    (0, 1, 0, 0): "AND_NA",
    (0, 1, 0, 1): "PROJ_B",
    (0, 1, 1, 0): "XOR",
    (0, 1, 1, 1): "OR",
    (1, 0, 0, 0): "NOR",
    (1, 0, 0, 1): "XNOR",
    (1, 0, 1, 0): "NOT_B",
    (1, 0, 1, 1): "IMP_BA",
    (1, 1, 0, 0): "NOT_A",
    (1, 1, 0, 1): "IMP_AB",
    (1, 1, 1, 0): "NAND",
    (1, 1, 1, 1): "CONST1",
}


def verify_and_dissect_b2_circuit(
    d: int,
    pts: Sequence[Tuple[Tuple[int, ...], int]],
    gates: List[Tuple[int, int, Tuple[int, int, int, int]]],
    input_names: Optional[List[str]] = None,
    zero_gate_desc: Optional[str] = None,
) -> Dict[str, Any]:
    """Independently verify a B_2 DAG on 100% of D and compute linear/nonlinear gate anatomy."""
    if input_names is None:
        input_names = [f"x{j}" for j in range(d)]
    if len(gates) == 0:
        assert zero_gate_desc is not None
        for xb, target_y in pts:
            if zero_gate_desc == "CONST0":
                pred = 0
            elif zero_gate_desc == "CONST1":
                pred = 1
            else:
                j = int(zero_gate_desc.split("_")[1])
                pred = xb[j]
            assert pred == target_y, f"B_2 (size 0) verification failed on {xb}"
        bp = zero_gate_desc if zero_gate_desc.startswith("CONST") else input_names[int(zero_gate_desc.split("_")[1])]
        return {
            "verified_points": len(pts),
            "size": 0,
            "linear_gates": 0,
            "nonlinear_gates": 0,
            "xor_fraction": 0.0,
            "depth": 0,
            "last_bit_in_nl_cone": False,
            "blueprint": f"out = {bp}",
        }
    for xb, target_y in pts:
        vals = list(xb)
        for j, k, tt in gates:
            a, b = vals[j], vals[k]
            vals.append(tt[(a << 1) | b])
        assert vals[-1] == target_y, f"B_2 verification failed on {xb}: got {vals[-1]}, expected {target_y}"

    depths = [0] * d
    cones = [{j} for j in range(d)]
    lin_cnt = 0
    nl_cnt = 0
    last_bit_in_nl = False
    lines = []
    for i, (j, k, tt) in enumerate(gates):
        op = B2_NAMES[tt]
        is_lin = op in ("XOR", "XNOR")
        if is_lin:
            lin_cnt += 1
        else:
            nl_cnt += 1
        depths.append(1 + max(depths[j], depths[k]))
        cone = cones[j] | cones[k]
        cones.append(cone)
        if (not is_lin) and ((d - 1) in cone):
            last_bit_in_nl = True
        jn = input_names[j] if j < d else f"g{j - d + 1}"
        kn = input_names[k] if k < d else f"g{k - d + 1}"
        lines.append(f"g{i+1} = {op}({jn}, {kn})")

    r = len(gates)
    return {
        "verified_points": len(pts),
        "size": r,
        "linear_gates": lin_cnt,
        "nonlinear_gates": nl_cnt,
        "xor_fraction": round(lin_cnt / r, 3) if r > 0 else 0.0,
        "depth": depths[-1] if r > 0 else 0,
        "last_bit_in_nl_cone": last_bit_in_nl,
        "blueprint": " ; ".join(lines),
    }


def solve_b2_fixed(
    d: int,
    pts: Sequence[Tuple[Tuple[int, ...], int]],
    r: int,
    timeout_s: float = 12.0,
    forbid_xor: bool = False,
    max_xor: Optional[int] = None,
    min_xor: Optional[int] = None,
) -> Tuple[Optional[bool], Optional[List[Tuple[int, int, Tuple[int, int, int, int]]]], float, Optional[str]]:
    """
    Exact Knuth / Kojevnikov-Kulikov-Yaroslavtsev (KKY) B_2 DAG SAT encoding
    with 100%-sound symmetry breaking (t00=0 normalization for internal gates,
    co-lex topological ordering of independent gates, no trivial re-application,
    every internal gate used downstream).
    """
    if r == 0:
        t0 = time.perf_counter()
        # Check constant or projection x_j (size 0)
        ys = [y for _, y in pts]
        if all(y == ys[0] for y in ys):
            return True, [], time.perf_counter() - t0, ("CONST1" if ys[0] == 1 else "CONST0")
        for j in range(d):
            if all(xb[j] == y for xb, y in pts):
                return True, [], time.perf_counter() - t0, f"PROJ_{j}"
        return False, None, time.perf_counter() - t0, None

    cnf = CNFBuilder()
    # Gate i in 0..r-1 produces wire w = d + i
    # Selection vars s[i][(j, k)] for 0 <= j < k < d + i
    s_vars: List[Dict[Tuple[int, int], int]] = []
    pairs_list: List[List[Tuple[int, int]]] = []
    # Truth table vars tt[i] = [t00, t01, t10, t11]; for i < r-1, t00 is fixed 0 (None)
    tt_vars: List[Tuple[Optional[int], int, int, int]] = []
    lin_vars: List[int] = []  # indicator: gate i is XOR or XNOR

    for i in range(r):
        # Co-lex order of pairs (k primary, j secondary)
        plist = [(j, k) for k in range(1, d + i) for j in range(k)]
        pairs_list.append(plist)
        smap = {p: cnf.new_var() for p in plist}
        s_vars.append(smap)
        # Exactly one pair selected (at-least-one + pairwise/sequential at-most-one)
        pvars = [smap[p] for p in plist]
        cnf.add(pvars)
        if len(pvars) <= 8:
            for a_idx in range(len(pvars)):
                for b_idx in range(a_idx + 1, len(pvars)):
                    cnf.add([-pvars[a_idx], -pvars[b_idx]])
        else:
            # Sinz sequential counter AMO (linear size!)
            aux = [cnf.new_var() for _ in range(len(pvars) - 1)]
            cnf.add([-pvars[0], aux[0]])
            for idx in range(1, len(pvars) - 1):
                cnf.add([-pvars[idx], aux[idx]])
                cnf.add([-aux[idx - 1], aux[idx]])
                cnf.add([-pvars[idx], -aux[idx - 1]])
            cnf.add([-pvars[-1], -aux[-1]])

        t00 = cnf.new_var() if i == r - 1 else None
        t01 = cnf.new_var()
        t10 = cnf.new_var()
        t11 = cnf.new_var()
        tt_vars.append((t00, t01, t10, t11))

        if t00 is None:
            # Internal gate (t00=0): forbid 000 (const0), 011 (proj a), 101 (proj b)
            cnf.add([t01, t10, t11])          # not 000
            cnf.add([t01, -t10, -t11])        # not 011 (a)
            cnf.add([-t01, t10, -t11])        # not 101 (b)
            # Linear iff (t01=1, t10=1, t11=0)
            lv = cnf.new_var()
            cnf.add([-lv, t01])
            cnf.add([-lv, t10])
            cnf.add([-lv, -t11])
            cnf.add([lv, -t01, -t10, t11])
            lin_vars.append(lv)
        else:
            # Output gate: allow unary NOT only if r == 1, else forbid all 6 degenerate ops
            if r > 1:
                # Forbid 0000, 1111, 0011, 1100, 0101, 1010
                cnf.add([t00, t01, t10, t11])
                cnf.add([-t00, -t01, -t10, -t11])
                cnf.add([t00, t01, -t10, -t11])
                cnf.add([-t00, -t01, t10, t11])
                cnf.add([t00, -t01, t10, -t11])
                cnf.add([-t00, t01, -t10, t11])
            # Linear iff XOR (0110) or XNOR (1001): t01 != t00, t10 != t00, t11 == t00
            # Equivalently: lv <-> (t00 ^ t01) & (t00 ^ t10) & ~(t00 ^ t11)
            e1 = cnf.add_xor2(t00, t01)
            e2 = cnf.add_xor2(t00, t10)
            e3 = cnf.add_xor2(t00, t11)
            lv = cnf.new_var()
            cnf.add([-lv, e1])
            cnf.add([-lv, e2])
            cnf.add([-lv, -e3])
            cnf.add([lv, -e1, -e2, e3])
            lin_vars.append(lv)

    # Optional XOR-count bounds (for mandatory XOR recruitment certificates!)
    if forbid_xor:
        for lv in lin_vars:
            cnf.add([-lv])
    if max_xor is not None or min_xor is not None:
        from pysat.card import CardEnc, EncType
        top = cnf.next_var - 1
        if max_xor is not None:
            enc = CardEnc.atmost(lits=lin_vars, bound=max_xor, top_id=top, encoding=EncType.seqcounter)
            for cl in enc.clauses:
                cnf.add(cl)
            cnf.next_var = max(cnf.next_var, enc.nv + 1)
            top = cnf.next_var - 1
        if min_xor is not None:
            enc = CardEnc.atleast(lits=lin_vars, bound=min_xor, top_id=top, encoding=EncType.seqcounter)
            for cl in enc.clauses:
                cnf.add(cl)
            cnf.next_var = max(cnf.next_var, enc.nv + 1)

    # Symmetry breaking 1: every internal gate i < r-1 is used by some later gate i' > i
    for i in range(r - 1):
        w = d + i
        uses = []
        for ip in range(i + 1, r):
            for (j, k), sv in s_vars[ip].items():
                if j == w or k == w:
                    uses.append(sv)
        cnf.add(uses)

    # Symmetry breaking 2: no trivial re-application: if gate i uses (j, k), later gate ip cannot use (j, d+i) or (k, d+i)
    for i in range(r - 1):
        w = d + i
        for (j, k), sv in s_vars[i].items():
            for ip in range(i + 1, r):
                if (j, w) in s_vars[ip]:
                    cnf.add([-sv, -s_vars[ip][(j, w)]])
                if (k, w) in s_vars[ip]:
                    cnf.add([-sv, -s_vars[ip][(k, w)]])

    # Symmetry breaking 3: Knuth co-lex order on adjacent internal gates (i, i+1) with i+1 < r-1
    # If gate i+1 does NOT use wire d+i, then index_colex(pair_{i}) <= index_colex(pair_{i+1})
    for i in range(r - 2):
        w = d + i
        # pairs_list[i] is a prefix of pairs_list[i+1] for all pairs with k < w!
        plist_i = pairs_list[i]
        for idx_a, pair_a in enumerate(plist_i):
            sv_a = s_vars[i][pair_a]
            for idx_b in range(idx_a):
                pair_b = plist_i[idx_b]  # strictly smaller co-lex, and k < w so doesn't use w!
                cnf.add([-sv_a, -s_vars[i + 1][pair_b]])

    # Point evaluation constraints (constant-folded input wires & fixed output!)
    for xb, target_y in pts:
        v_vars = [cnf.new_var() for _ in range(r - 1)]  # output gate r-1 is constant target_y
        for i in range(r):
            t00, t01, t10, t11 = tt_vars[i]
            tt_lits = [t00, t01, t10, t11]
            out_is_const = (i == r - 1)
            out_v = None if out_is_const else v_vars[i]
            for (j, k), sv in s_vars[i].items():
                j_const = xb[j] if j < d else None
                k_const = xb[k] if k < d else None
                a_vals = (j_const,) if j_const is not None else (0, 1)
                b_vals = (k_const,) if k_const is not None else (0, 1)
                for a in a_vals:
                    for b in b_vals:
                        prefix = [-sv]
                        if j_const is None:
                            prefix.append(-v_vars[j - d] if a == 1 else v_vars[j - d])
                        if k_const is None:
                            prefix.append(-v_vars[k - d] if b == 1 else v_vars[k - d])
                        tlit = tt_lits[(a << 1) | b]
                        if out_is_const:
                            if tlit is None:
                                # t00 = 0; if target_y == 1, forbid this prefix
                                if target_y == 1:
                                    cnf.add(prefix)
                            else:
                                cnf.add(prefix + ([tlit] if target_y == 1 else [-tlit]))
                        else:
                            assert out_v is not None
                            if tlit is None:
                                # t00 = 0 -> out_v = 0
                                cnf.add(prefix + [-out_v])
                            else:
                                cnf.add(prefix + [-tlit, out_v])
                                cnf.add(prefix + [tlit, -out_v])

    res, model, elapsed = solve_cnf_timed(cnf.clauses, timeout_s)
    if res is not True or model is None:
        return res, None, elapsed, None
    mset = set(v for v in model if v > 0)
    gates: List[Tuple[int, int, Tuple[int, int, int, int]]] = []
    for i in range(r):
        chosen = None
        for pair, sv in s_vars[i].items():
            if sv in mset:
                chosen = pair
                break
        assert chosen is not None
        t00, t01, t10, t11 = tt_vars[i]
        tt = (
            0 if t00 is None else (1 if t00 in mset else 0),
            1 if t01 in mset else 0,
            1 if t10 in mset else 0,
            1 if t11 in mset else 0,
        )
        gates.append((chosen[0], chosen[1], tt))
    return True, gates, elapsed, None


def find_exact_b2(
    d: int,
    pts: Sequence[Tuple[Tuple[int, ...], int]],
    timeout_per_r: float = 12.0,
    max_r: int = 9,
    min_r_hint: int = 0,
    probe_xor_bounds: bool = True,
    input_names: Optional[List[str]] = None,
) -> Dict[str, Any]:
    """Find exact minimum B_2 size and optionally prove min/max XOR count at optimal size r*."""
    t_start = time.perf_counter()
    trace: List[Dict[str, Any]] = []
    proven_unsat_up_to = min_r_hint - 1

    for r in range(min_r_hint, max_r + 1):
        res, gates, el, zero_desc = solve_b2_fixed(d, pts, r, timeout_s=timeout_per_r)
        status = "SAT" if res is True else ("UNSAT" if res is False else "TIMEOUT")
        trace.append({"r": r, "status": status, "sec": round(el, 3)})
        if res is True and gates is not None:
            anatomy = verify_and_dissect_b2_circuit(d, pts, gates, input_names=input_names, zero_gate_desc=zero_desc)
            exact = (proven_unsat_up_to == r - 1)
            xor_probe: Dict[str, Any] = {}
            if probe_xor_bounds and r >= 2:
                # Check if 0 XOR gates is UNSAT (mandatory XOR recruitment!)
                if anatomy["linear_gates"] == 0:
                    xor_probe["min_xor_at_opt"] = 0
                    xor_probe["xor_mandatory_at_opt"] = False
                else:
                    r0, g0, el0, _ = solve_b2_fixed(d, pts, r, timeout_s=min(4.0, timeout_per_r), forbid_xor=True)
                    if r0 is False:
                        xor_probe["xor_mandatory_at_opt"] = True
                        # Find exact min_xor by ascending from 1
                        cur_min = anatomy["linear_gates"]
                        for k_x in range(1, anatomy["linear_gates"]):
                            rk, gk, _, _ = solve_b2_fixed(d, pts, r, timeout_s=min(3.0, timeout_per_r), max_xor=k_x)
                            if rk is True:
                                cur_min = k_x
                                break
                            elif rk is None:
                                cur_min = None
                                break
                        xor_probe["min_xor_at_opt"] = cur_min
                    elif r0 is True:
                        xor_probe["xor_mandatory_at_opt"] = False
                        xor_probe["min_xor_at_opt"] = 0
                    else:
                        xor_probe["xor_mandatory_at_opt"] = "TIMEOUT"
                        xor_probe["min_xor_at_opt"] = None
            return {
                "status": "EXACT" if exact else "UPPER_BOUND",
                "b2_size": r,
                "b2_lb": proven_unsat_up_to + 1,
                "total_sec": round(time.perf_counter() - t_start, 3),
                "trace": trace,
                "anatomy": anatomy,
                "xor_probe": xor_probe,
            }
        elif res is False:
            proven_unsat_up_to = r
        else:
            return {
                "status": "TIMEOUT",
                "b2_size": None,
                "b2_lb": proven_unsat_up_to + 1,
                "total_sec": round(time.perf_counter() - t_start, 3),
                "trace": trace,
                "anatomy": None,
                "xor_probe": {},
            }
    return {
        "status": "EXCEEDED_MAX_R",
        "b2_size": None,
        "b2_lb": proven_unsat_up_to + 1,
        "total_sec": round(time.perf_counter() - t_start, 3),
        "trace": trace,
        "anatomy": None,
        "xor_probe": {},
    }


# =============================================================================
# 5. Exp 3 Engine: Exact Depth-2 TC^0 (MAJ_s / OR_s / XOR_s o LTF) via CP-SAT
# =============================================================================

def verify_and_dissect_tc0(
    d: int,
    pts: Sequence[Tuple[Tuple[int, ...], int]],
    combiner: str,
    ltfs: List[Tuple[List[int], int]],
) -> Dict[str, Any]:
    """Independently verify integer-weight depth-2 TC^0 circuit on 100% of D."""
    s = len(ltfs)
    for xb, target_y in pts:
        votes = 0
        for w, theta in ltfs:
            dot = sum(w[j] * xb[j] for j in range(d))
            if dot >= theta:
                votes += 1
        if combiner == "MAJ":
            pred = 1 if votes >= (s + 1) // 2 else 0
        elif combiner == "OR":
            pred = 1 if votes >= 1 else 0
        elif combiner == "XOR":
            pred = votes & 1
        else:
            raise ValueError(combiner)
        assert pred == target_y, f"TC^0 ({combiner}_{s}) verify failed on {xb}: got {pred}, exp {target_y}"

    last_weights = [w[d - 1] for w, _ in ltfs]
    max_abs_w = max((abs(v) for w, _ in ltfs for v in w), default=0)
    # Check parallelism (for aff_full evenResidue detection!)
    parallel_pairs = 0
    total_pairs = 0
    for i in range(s):
        wi = ltfs[i][0]
        if not any(wi):
            continue
        for j in range(i + 1, s):
            wj = ltfs[j][0]
            if not any(wj):
                continue
            total_pairs += 1
            # Check cross products all 0 (collinear weight vectors!)
            collinear = True
            for a in range(d):
                for b in range(a + 1, d):
                    if wi[a] * wj[b] != wi[b] * wj[a]:
                        collinear = False
                        break
                if not collinear:
                    break
            if collinear:
                parallel_pairs += 1

    return {
        "verified_points": len(pts),
        "width": s,
        "combiner": combiner,
        "max_abs_w": max_abs_w,
        "last_bit_weights": last_weights,
        "opposing_last_bit_signs": (any(v > 0 for v in last_weights) and any(v < 0 for v in last_weights)),
        "parallel_pair_frac": round(parallel_pairs / max(1, total_pairs), 3) if total_pairs > 0 else 1.0,
        "ltfs": [{"w": w, "theta": theta} for w, theta in ltfs],
    }


def solve_tc0_fixed(
    d: int,
    pts: Sequence[Tuple[Tuple[int, ...], int]],
    combiner: str,
    s: int,
    W: int,
    timeout_s: float = 10.0,
    num_workers: int = 4,
) -> Tuple[Optional[bool], Optional[List[Tuple[List[int], int]]], float]:
    """Exact OR-Tools CP-SAT test for combiner_s o LTF with integer weights in [-W, W]."""
    from ortools.sat.python import cp_model

    t0 = time.perf_counter()
    model = cp_model.CpModel()
    N = len(pts)
    theta_lo = -d * W
    theta_hi = d * W + 1

    w_vars = [[model.NewIntVar(-W, W, f"w_{h}_{j}") for j in range(d)] for h in range(s)]
    th_vars = [model.NewIntVar(theta_lo, theta_hi, f"th_{h}") for h in range(s)]
    L_vars = [[model.NewBoolVar(f"L_{h}_{i}") for i in range(N)] for h in range(s)]

    for h in range(s):
        for i, (xb, target_y) in enumerate(pts):
            active_w = [w_vars[h][j] for j in range(d) if xb[j] == 1]
            expr = sum(active_w) if active_w else 0
            if combiner == "OR" and target_y == 0:
                # Direct pruning: every LTF MUST output 0 on every 0-point!
                model.Add(L_vars[h][i] == 0)
                model.Add(expr <= th_vars[h] - 1)
            else:
                model.Add(expr >= th_vars[h]).OnlyEnforceIf(L_vars[h][i])
                model.Add(expr <= th_vars[h] - 1).OnlyEnforceIf(L_vars[h][i].Not())

    # Top combiner constraints
    if combiner == "MAJ":
        thresh = (s + 1) // 2
        for i, (_, target_y) in enumerate(pts):
            col = [L_vars[h][i] for h in range(s)]
            if target_y == 1:
                model.Add(sum(col) >= thresh)
            else:
                model.Add(sum(col) <= thresh - 1)
    elif combiner == "OR":
        for i, (_, target_y) in enumerate(pts):
            if target_y == 1:
                model.Add(sum(L_vars[h][i] for h in range(s)) >= 1)
    elif combiner == "XOR":
        max_q = s // 2
        for i, (_, target_y) in enumerate(pts):
            q = model.NewIntVar(0, max_q, f"q_{i}")
            model.Add(sum(L_vars[h][i] for h in range(s)) - 2 * q == target_y)
    else:
        raise ValueError(combiner)

    # Sound symmetry breaking: sort hidden LTF gates by non-decreasing Hamming weight on D
    sums = [sum(L_vars[h]) for h in range(s)]
    for h in range(s - 1):
        model.Add(sums[h] <= sums[h + 1])
    if combiner in ("OR", "XOR") and s >= 2:
        for h in range(s):
            model.Add(sums[h] >= 1)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = timeout_s
    solver.parameters.num_search_workers = num_workers
    status = solver.Solve(model)
    elapsed = time.perf_counter() - t0

    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        ltfs = []
        for h in range(s):
            w = [int(solver.Value(w_vars[h][j])) for j in range(d)]
            th = int(solver.Value(th_vars[h]))
            ltfs.append((w, th))
        return True, ltfs, elapsed
    elif status == cp_model.INFEASIBLE:
        return False, None, elapsed
    else:
        return None, None, elapsed


def find_exact_tc0(
    d: int,
    pts: Sequence[Tuple[Tuple[int, ...], int]],
    combiner: str,
    W: int = 8,
    timeout_per_s: float = 10.0,
    max_s: int = 11,
    num_workers: int = 4,
) -> Dict[str, Any]:
    """Find exact minimum depth-2 TC^0 width s for combiner in {MAJ, OR, XOR}."""
    t_start = time.perf_counter()
    s_schedule = list(range(1, max_s + 1, 2)) if combiner == "MAJ" else list(range(1, max_s + 1))
    trace: List[Dict[str, Any]] = []
    last_unsat_s = 0

    for s in s_schedule:
        res, ltfs, el = solve_tc0_fixed(d, pts, combiner, s, W, timeout_s=timeout_per_s, num_workers=num_workers)
        st = "SAT" if res is True else ("UNSAT" if res is False else "TIMEOUT")
        trace.append({"s": s, "status": st, "sec": round(el, 3)})
        if res is True and ltfs is not None:
            anatomy = verify_and_dissect_tc0(d, pts, combiner, ltfs)
            exact = (s == s_schedule[0]) or (last_unsat_s == s_schedule[s_schedule.index(s) - 1])
            return {
                "status": "EXACT" if exact else "UPPER_BOUND",
                "combiner": combiner,
                "W": W,
                "width": s,
                "width_lb": (last_unsat_s + (2 if combiner == "MAJ" else 1)) if last_unsat_s > 0 else 1,
                "total_sec": round(time.perf_counter() - t_start, 3),
                "trace": trace,
                "anatomy": anatomy,
            }
        elif res is False:
            last_unsat_s = s
        else:
            return {
                "status": "TIMEOUT",
                "combiner": combiner,
                "W": W,
                "width": None,
                "width_lb": (last_unsat_s + (2 if combiner == "MAJ" else 1)) if last_unsat_s > 0 else 1,
                "total_sec": round(time.perf_counter() - t_start, 3),
                "trace": trace,
                "anatomy": None,
            }
    return {
        "status": "EXCEEDED_MAX_S",
        "combiner": combiner,
        "W": W,
        "width": None,
        "width_lb": last_unsat_s + (2 if combiner == "MAJ" else 1),
        "total_sec": round(time.perf_counter() - t_start, 3),
        "trace": trace,
        "anatomy": None,
    }


# =============================================================================
# 6. Exp 4 Engine: Smart's p-adic Lift Verification & Exact Silicon Crossover
# =============================================================================

def verify_smart_padic_lift(curve: Dict[str, Any]) -> Dict[str, Any]:
    """Live execution and 100% verification of Smart's (1999) p-adic lift on an anomalous curve."""
    assert curve["is_anomalous"]
    p, a, b, G = curve["p"], curve["a"], curve["b"], curve["G"]
    p2 = p * p

    def lift_pt(x: int, y: int, a_l: int, b_l: int) -> Tuple[int, int]:
        diff = (x * x * x + a_l * x + b_l - y * y) % p2
        assert diff % p == 0
        t = ((diff // p) * pow(2 * y, -1, p)) % p
        yt = (y + t * p) % p2
        assert (yt * yt - (x * x * x + a_l * x + b_l)) % p2 == 0
        return (x, yt)

    def psi_over_p(Pt: Tuple[int, int], a_l: int) -> int:
        R = ec_mul(p - 1, Pt, a_l, p2)
        assert R is not None
        dx = (R[0] - Pt[0]) % p2
        dy = (R[1] - Pt[1]) % p2
        assert dx % p == 0 and dy % p != 0
        return ((dx // p) * pow(dy % p, -1, p)) % p

    chosen = None
    for a_l, b_l in [(a, b), (a, b + p), (a + p, b), (a + p, b + p)]:
        Gt = lift_pt(G[0], G[1], a_l, b_l)
        pg = psi_over_p(Gt, a_l)
        if pg != 0:
            chosen = (a_l, b_l, pg)
            break
    assert chosen is not None
    a_l, b_l, psi_G = chosen
    inv_psi_G = pow(psi_G, -1, p)
    for k in range(1, p):
        P = curve["k_to_pt"][k]
        Pt = lift_pt(P[0], P[1], a_l, b_l)
        k_rec = (psi_over_p(Pt, a_l) * inv_psi_G) % p
        assert k_rec == k
    return {
        "p": p,
        "a": a,
        "b": b,
        "a_lift": a_l,
        "b_lift": b_l,
        "canonical_lift_avoided_via_a": (a_l != a),
        "verified_exact_points": p - 1,
    }


def exact_int_mul_cost(k: int, method: str = "schoolbook") -> Tuple[int, int]:
    """
    Exact (MC_AND, B2_total) gate cost of k-bit x k-bit unsigned integer multiplication.
    - Schoolbook Wallace/Dadda + final ripple adder:
      Partial products: k^2 ANDs.
      Bit-heap reduction to 2 rows: (k - 1)^2 - (k - 1) ~ k^2 - 2k full/half adders;
      each full adder has MC = 1 AND, B2 = 5 gates (s = a^b^c, cout = c^((a^c)&(b^c))).
      Final (2k-2)-bit ripple adder: MC = 2k - 2 ANDs, B2 = 5*(2k - 2).
      Total schoolbook: MC = 2*k^2 - 2*k + 1 (exact for k>=2), B2 = 6*k^2 - 6*k.
    - Karatsuba recursion for k > 24: 3 mults of ceil(k/2) + ~4k addition bits (MC = 4k, B2 = 20k).
    """
    if k <= 1:
        return (1, 1)
    if method == "schoolbook" or k <= 24:
        mc = 2 * k * k - 2 * k + 1
        b2 = 6 * k * k - 6 * k
        return (mc, b2)
    elif method == "karatsuba":
        hi = k // 2
        lo = k - hi
        m1 = exact_int_mul_cost(lo, "karatsuba")
        m2 = exact_int_mul_cost(hi, "karatsuba")
        m3 = exact_int_mul_cost(lo + 1, "karatsuba")
        add_mc = 8 * k
        add_b2 = 40 * k
        return (m1[0] + m2[0] + m3[0] + add_mc, m1[1] + m2[1] + m3[1] + add_b2)
    else:
        raise ValueError(method)


def smart_silicon_gate_count(b: int, method: str = "schoolbook", compressed_input: bool = True) -> Dict[str, Any]:
    """
    Explicit straight-line Boolean circuit gate count (MC AND-gates & B_2 total gates)
    for Smart's p-adic lift ECDLP algorithm on a b-bit anomalous prime p.
    Uses:
      - Montgomery modular multiplication mod M (k bits): 2 full k-bit mults + 1 k-bit half-mult
        (~2.5 k-bit integer mults) + 2k-bit subtract/mux (~3k MC, ~15k B2).
      - Jacobian point doubling on E(Z/p^2 Z): 4M + 6S ~ 8.8 mod-p^2 mults (with S = 0.8 M).
      - Mixed Jacobian-affine addition on E(Z/p^2 Z): 8M + 3S ~ 10.4 mod-p^2 mults.
      - Fixed scalar [p-1]P_tilde (mean Hamming weight b/2): (b - 1) doublings + (b/2 - 1) adds
        => ~14.0 * b mod-(p^2) mults (at 2b bits!).
      - Hensel lift + final division mod p (Fermat inversion u^{p-2} mod p: ~1.5*b mod-p mults,
        shared once via Montgomery batch inversion for (2y)^{-1} and dy^{-1} -> 1 inversion + 4 mults!).
      - If compressed_input: decompress y = (x^3+ax+b)^{(p+1)/4} mod p (~1.5*b mod-p mults).
    """
    k_p = b
    k_p2 = 2 * b
    mul_p = exact_int_mul_cost(k_p, method)
    mul_p2 = exact_int_mul_cost(k_p2, method)

    # One modular mult mod p or mod p^2 via Montgomery (2.5 integer mults + reduction/mux)
    modmul_p = (int(2.5 * mul_p[0] + 3 * k_p), int(2.5 * mul_p[1] + 15 * k_p))
    modmul_p2 = (int(2.5 * mul_p2[0] + 3 * k_p2), int(2.5 * mul_p2[1] + 15 * k_p2))

    # Jacobian [p-1]P_tilde mod p^2: (b-1) doublings (8.8M) + (0.5*b - 1) mixed adds (10.4M) + final affine convert (3M)
    n_modmul_p2 = max(10.0, 8.8 * max(1, b - 1) + 10.4 * max(0.0, 0.5 * b - 1.0) + 6.0)
    # Mod-p operations: Hensel + final psi ratio + Fermat inversion (~1.5*b) + optional sqrt decompression (~1.5*b)
    n_modmul_p = 1.5 * b + 8.0 + (1.5 * b + 3.0 if compressed_input else 0.0)

    mc_smart = int(round(n_modmul_p2 * modmul_p2[0] + n_modmul_p * modmul_p[0]))
    b2_smart = int(round(n_modmul_p2 * modmul_p2[1] + n_modmul_p * modmul_p[1]))

    # Brute-force reference bounds for g(x) on (n-1)/2 ~ 2^{b-1} valid x-coordinates (b-bit input, half domain):
    # - Lupanov/Shannon B_2 truth-table complexity for arbitrary (b-1)-bit effective table: ~ 2^{b-1} / (b-1)
    #   (and full b-bit truth table: 2^b / b)
    lupanov_b2_half = (2.0 ** (b - 1)) / max(1.0, b - 1)
    lupanov_b2_full = (2.0 ** b) / max(1.0, b)
    # - Boyar-Peralta / Neciporuk MC scaling for arbitrary b-bit function:
    #   Lower bound ~ 2^{b/2} (half-domain ~ 2^{(b-1)/2}); Upper bound ~ 2^{floor(b/2)} + 2^{ceil(b/2)}
    neciporuk_mc_half = 2.0 ** ((b - 1) / 2.0)
    neciporuk_mc_full = 2.0 ** (b / 2.0)
    neciporuk_mc_upper = (2.0 ** (b // 2)) + (2.0 ** ((b + 1) // 2))

    return {
        "b": b,
        "method": method,
        "compressed_input": compressed_input,
        "n_modmul_p2": round(n_modmul_p2, 1),
        "n_modmul_p": round(n_modmul_p, 1),
        "smart_mc": mc_smart,
        "smart_b2": b2_smart,
        "brute_b2_half_lupanov": round(lupanov_b2_half, 1),
        "brute_b2_full_lupanov": round(lupanov_b2_full, 1),
        "brute_mc_half_lb": round(neciporuk_mc_half, 1),
        "brute_mc_full_lb": round(neciporuk_mc_full, 1),
        "brute_mc_upper": round(neciporuk_mc_upper, 1),
        "smart_beats_brute_b2_half": (mc_smart > 0 and b2_smart < lupanov_b2_half),
        "smart_beats_brute_mc_full": (mc_smart < neciporuk_mc_full),
    }


def compute_crossover_table() -> Dict[str, Any]:
    """Compute exact bitwidth crossovers b*_B2 and b*_MC across schoolbook & Karatsuba."""
    rows_schoolbook_comp = []
    rows_karatsuba_comp = []
    rows_karatsuba_uncomp = []

    crossovers: Dict[str, Optional[int]] = {
        "b2_schoolbook_comp_vs_half": None,
        "b2_karatsuba_comp_vs_half": None,
        "b2_karatsuba_uncomp_vs_half": None,
        "b2_karatsuba_uncomp_vs_full": None,
        "mc_schoolbook_comp_vs_full_lb": None,
        "mc_karatsuba_comp_vs_full_lb": None,
        "mc_karatsuba_uncomp_vs_full_lb": None,
        "mc_karatsuba_uncomp_vs_upper": None,
    }

    sample_bs = [4, 5, 6, 8, 10, 12, 16, 20, 24, 28, 30, 32, 36, 40, 48, 52, 56, 60, 64, 128, 256]
    for b in range(4, 90):
        sc = smart_silicon_gate_count(b, "schoolbook", True)
        kc = smart_silicon_gate_count(b, "karatsuba", True)
        ku = smart_silicon_gate_count(b, "karatsuba", False)
        if crossovers["b2_schoolbook_comp_vs_half"] is None and sc["smart_b2"] < sc["brute_b2_half_lupanov"]:
            crossovers["b2_schoolbook_comp_vs_half"] = b
        if crossovers["b2_karatsuba_comp_vs_half"] is None and kc["smart_b2"] < kc["brute_b2_half_lupanov"]:
            crossovers["b2_karatsuba_comp_vs_half"] = b
        if crossovers["b2_karatsuba_uncomp_vs_half"] is None and ku["smart_b2"] < ku["brute_b2_half_lupanov"]:
            crossovers["b2_karatsuba_uncomp_vs_half"] = b
        if crossovers["b2_karatsuba_uncomp_vs_full"] is None and ku["smart_b2"] < ku["brute_b2_full_lupanov"]:
            crossovers["b2_karatsuba_uncomp_vs_full"] = b
        if crossovers["mc_schoolbook_comp_vs_full_lb"] is None and sc["smart_mc"] < sc["brute_mc_full_lb"]:
            crossovers["mc_schoolbook_comp_vs_full_lb"] = b
        if crossovers["mc_karatsuba_comp_vs_full_lb"] is None and kc["smart_mc"] < kc["brute_mc_full_lb"]:
            crossovers["mc_karatsuba_comp_vs_full_lb"] = b
        if crossovers["mc_karatsuba_uncomp_vs_full_lb"] is None and ku["smart_mc"] < ku["brute_mc_full_lb"]:
            crossovers["mc_karatsuba_uncomp_vs_full_lb"] = b
        if crossovers["mc_karatsuba_uncomp_vs_upper"] is None and ku["smart_mc"] < ku["brute_mc_upper"]:
            crossovers["mc_karatsuba_uncomp_vs_upper"] = b

    for b in sample_bs:
        rows_schoolbook_comp.append(smart_silicon_gate_count(b, "schoolbook", True))
        rows_karatsuba_comp.append(smart_silicon_gate_count(b, "karatsuba", True))
        rows_karatsuba_uncomp.append(smart_silicon_gate_count(b, "karatsuba", False))

    return {
        "crossovers": crossovers,
        "schoolbook_compressed": rows_schoolbook_comp,
        "karatsuba_compressed": rows_karatsuba_comp,
        "karatsuba_uncompressed": rows_karatsuba_uncomp,
    }


# =============================================================================
# 7. Master Experimental Suite (Exps 1–4)
# =============================================================================

def build_curve_catalog() -> Dict[str, Dict[str, Any]]:
    """Curated, exhaustively verified matched-domain ladder for b = 4, 5, 6."""
    specs = {
        # --- b=4 (bx=4) & tiny n=7 anchor ---
        "secp4k1_n7": (13, 0, 7),      # p=13, n=7 (y^2=x^3+7, GLV)
        "anom_n7": (7, 0, 5),          # p=7, n=7 (anomalous, GLV)
        "ec_n11": (13, 7, 6),          # p=13, n=11 (bx=4, n!=p)
        "anom_n11": (11, 1, 5),        # p=11, n=11 (bx=4, n=p)
        "ec_n13": (11, 1, 6),          # p=11, n=13 (bx=4, n!=p)
        "anom_n13": (13, 1, 7),        # p=13, n=13 (bx=4, n=p)
        "secp4_p13_n19": (13, 0, 2),   # p=13, n=19 (bx=4, a=0 GLV, n!=p)
        # --- b=5 (bx=5) ---
        "secp5_p19_n13": (19, 0, 2),   # p=19, n=13 (bx=5, a=0 GLV, n!=p)
        "ec_n19": (17, 2, 2),          # p=17, n=19 (bx=5, n!=p)
        "anom_n19": (19, 0, 10),       # p=19, n=19 (bx=5, a=0 GLV, n=p)
        "ec_n23": (17, 3, 5),          # p=17, n=23 (bx=5, n!=p)
        "anom_n23": (23, 5, 3),        # p=23, n=23 (bx=5, n=p)
        "ec_n29": (23, 1, 4),          # p=23, n=29 (bx=5, n!=p)
        "anom_n29": (29, 1, 11),       # p=29, n=29 (bx=5, n=p)
        "ec_n31": (23, 5, 1),          # p=23, n=31 (bx=5, n!=p)
        "anom_n31": (31, 1, 16),       # p=31, n=31 (bx=5, n=p)
        "secp5_p31_n43": (31, 0, 3),   # p=31, n=43 (bx=5, a=0 GLV, n!=p)
        # --- b=6 (bx=6) ---
        "secp6k1_n31": (43, 0, 7),     # p=43, n=31 (bx=6, y^2=x^3+7, GLV, n!=p)
        "anom_n37": (37, 0, 5),        # p=37, n=37 (bx=6, a=0 GLV, n=p)
        "anom_n43": (43, 1, 14),       # p=43, n=43 (bx=6, n=p)
        "anom6_p61": (61, 0, 7),       # p=61, n=61 (bx=6, y^2=x^3+7, GLV, n=p!)
    }
    catalog: Dict[str, Dict[str, Any]] = {}
    for name, (p, a, b) in specs.items():
        c = enumerate_curve(p, a, b)
        c["name"] = name
        catalog[name] = c
    return catalog


def summarize_seed_vals(vals: List[Optional[int]]) -> Dict[str, Any]:
    clean = [v for v in vals if v is not None]
    if not clean:
        return {"n_solved": 0, "n_total": len(vals), "vals": vals, "mean": None, "min": None, "max": None}
    return {
        "n_solved": len(clean),
        "n_total": len(vals),
        "vals": vals,
        "mean": round(statistics.mean(clean), 2),
        "min": min(clean),
        "max": max(clean),
    }


def save_json(path: str, data: Dict[str, Any]) -> None:
    tmp = path + ".tmp"
    with open(tmp, "w") as f:
        json.dump(data, f, indent=2)
    os.replace(tmp, path)


def run_all_experiments(output_path: str, soft_budget_s: float = 270.0) -> Dict[str, Any]:
    t_global = time.perf_counter()
    num_cpus = os.cpu_count() or 2
    cp_workers = min(8, num_cpus)
    par_workers = min(6, num_cpus)

    import pysat  # Delay ortools import until Exp 3 so Exp 1 & 2 are 100% fork-safe!

    print(f"[INIT] Python {platform.python_version()} | CPUs={num_cpus} (SAT fork-workers={par_workers}, CP-SAT workers={cp_workers})", flush=True)
    print(f"[INIT] pysat={getattr(pysat, '__version__', 'installed')}", flush=True)

    catalog = build_curve_catalog()
    print(f"[INIT] Verified {len(catalog)} curves across b=4..6.", flush=True)

    results: Dict[str, Any] = {
        "meta": {
            "python": platform.python_version(),
            "platform": platform.platform(),
            "cpu_count": num_cpus,
            "cp_workers": cp_workers,
            "ortools_version": None,
            "soft_budget_s": soft_budget_s,
            "curves": {
                k: {
                    "p": v["p"], "a": v["a"], "b": v["b"], "n": v["n"],
                    "bx": v["bx"], "d_comp": v["d_comp"], "G": list(v["G"]),
                    "is_anomalous": v["is_anomalous"], "is_glv_a0": v["is_glv_a0"],
                    "n_valid_x": len(v["valid_xs"]),
                }
                for k, v in catalog.items()
            },
        },
        "exp1_mc": {"isValidSecpX": {}, "lsb_in_curve": {}, "lsb_total": {}},
        "exp2_b2": {"isValidSecpX": {}, "lsb_in_curve": {}, "lsb_total": {}},
        "exp3_tc0": {"isValidSecpX": {}, "lsb_in_curve": {}, "weight_sweep": {}},
        "exp4_crossover": {},
    }

    def elapsed_global() -> float:
        return time.perf_counter() - t_global

    # -------------------------------------------------------------------------
    # EXP 4 FIRST (0.2s): Live Smart p-adic lift verification + Silicon Crossover
    # -------------------------------------------------------------------------
    print("\n=== EXP 4: Smart p-adic Lift Verification & Silicon Crossover ===", flush=True)
    smart_verifs = {}
    for name, c in catalog.items():
        if c["is_anomalous"]:
            smart_verifs[name] = verify_smart_padic_lift(c)
            print(f"  [SMART] {name}: p=n={c['p']} (a_lift={smart_verifs[name]['a_lift']}, b_lift={smart_verifs[name]['b_lift']}) -> 100% ({c['p']-1}/{c['p']-1})", flush=True)
    results["exp4_crossover"] = {
        "smart_verifications": smart_verifs,
        "silicon_crossover": compute_crossover_table(),
    }
    print(f"  [CROSSOVER] {results['exp4_crossover']['silicon_crossover']['crossovers']}", flush=True)
    save_json(output_path, results)

    # -------------------------------------------------------------------------
    # EXP 1: Exact Minimum Multiplicative Complexity (MC) via CaDiCaL195
    # -------------------------------------------------------------------------
    print("\n=== EXP 1: Exact Minimum Multiplicative Complexity (MC) ===", flush=True)

    # 1A: isValidSecpX across b = 4, 5, 6 (both in-field & total Boolean; b=6 curves in parallel!)
    validx_b45 = [
        ("b4_secp4k1_p13", "secp4k1_n7"),
        ("b4_secp4_p13_n19", "secp4_p13_n19"),
        ("b4_anom_p11", "anom_n11"),
        ("b4_anom_p13", "anom_n13"),
        ("b5_secp5_p19_n13", "secp5_p19_n13"),
        ("b5_anom_p19", "anom_n19"),
        ("b5_secp5_p31_n43", "secp5_p31_n43"),
        ("b5_anom_p31", "anom_n31"),
    ]
    for label, cname in validx_b45:
        c = catalog[cname]
        entry: Dict[str, Any] = {"curve": cname, "p": c["p"], "n": c["n"], "bx": c["bx"], "hw": len(c["valid_xs"])}
        for mode_name, total_flag in [("in_field", False), ("total", True)]:
            d, pts = build_is_valid_x_instance(c, total=total_flag)
            res = find_exact_mc(d, pts, timeout_per_m=10.0, max_m=7)
            entry[mode_name] = res
            print(f"  [Exp1A validX] {label} ({mode_name}, d={d}, N={len(pts)}): {res['status']} MC={res['mc']} (lb={res['mc_lb']}, deg={res['min_f2_deg']}) in {res['total_sec']}s", flush=True)
        if cname in ("anom_n13", "anom_n31"):
            for mode_name, total_flag in [("in_field", False), ("total", True)]:
                r_list = build_random_validx_instances(c, total=total_flag, n_seeds=5)
                r_res = run_parallel_tasks(lambda rp: find_exact_mc(c["bx"], rp, timeout_per_m=8.0, max_m=7), r_list, max_workers=par_workers)
                entry[f"rand_{mode_name}"] = {"summary": summarize_seed_vals([r["mc"] for r in r_res]), "runs": r_res}
                print(f"    [rand validX {mode_name}] {label}: {entry[f'rand_{mode_name}']['summary']['vals']} (mean={entry[f'rand_{mode_name}']['summary']['mean']})", flush=True)
        results["exp1_mc"]["isValidSecpX"][label] = entry

    # Run all 3 b=6 validX curves + random controls in parallel across 6 EPYC cores!
    validx_b6 = [
        ("b6_secp6k1_p43", "secp6k1_n31"),
        ("b6_anom_p37", "anom_n37"),
        ("b6_anom6_p61", "anom6_p61"),
    ]
    b6_jobs = []
    for label, cname in validx_b6:
        c = catalog[cname]
        b6_jobs.append((label, "in_field", c["bx"], build_is_valid_x_instance(c, total=False)[1], 15.0))
        b6_jobs.append((label, "total", c["bx"], build_is_valid_x_instance(c, total=True)[1], 55.0))
    b6_done = run_parallel_tasks(lambda job: (job[0], job[1], find_exact_mc(job[2], job[3], timeout_per_m=job[4], max_m=6)), b6_jobs, max_workers=par_workers)
    for label, cname in validx_b6:
        c = catalog[cname]
        results["exp1_mc"]["isValidSecpX"][label] = {"curve": cname, "p": c["p"], "n": c["n"], "bx": c["bx"], "hw": len(c["valid_xs"])}
    for label, mode_name, res in b6_done:
        results["exp1_mc"]["isValidSecpX"][label][mode_name] = res
        print(f"  [Exp1A validX] {label} ({mode_name}, d=6): {res['status']} MC={res['mc']} (lb={res['mc_lb']}, deg={res['min_f2_deg']}) in {res['total_sec']}s", flush=True)
    # b=6 random control matched to secp6k1_p43 (3 seeds in parallel)
    c6 = catalog["secp6k1_n31"]
    for mode_name, total_flag, tmo in [("in_field", False, 15.0), ("total", True, 20.0)]:
        r_list = build_random_validx_instances(c6, total=total_flag, n_seeds=3)
        r_res = run_parallel_tasks(lambda rp: find_exact_mc(c6["bx"], rp, timeout_per_m=tmo, max_m=6), r_list, max_workers=3)
        results["exp1_mc"]["isValidSecpX"]["b6_secp6k1_p43"][f"rand_{mode_name}"] = {
            "summary": summarize_seed_vals([r["mc"] for r in r_res]),
            "runs": r_res,
        }
        print(f"    [rand validX {mode_name}] b6_secp6k1_p43: {results['exp1_mc']['isValidSecpX']['b6_secp6k1_p43'][f'rand_{mode_name}']['summary']}", flush=True)
    save_json(output_path, results)

    # 1B: lsb(k) Matched-Order Ladder (n = 7, 11, 13, 19, 23, 29, 31) — IN-CURVE-ONLY
    matched_rungs = [
        ("n7", 7, [("secp4k1", "secp4k1_n7"), ("anom", "anom_n7")], "secp4k1_n7"),
        ("n11", 11, [("ec_prime", "ec_n11"), ("anom", "anom_n11")], "ec_n11"),
        ("n13", 13, [("ec_prime", "ec_n13"), ("secp_a0_p19", "secp5_p19_n13"), ("anom", "anom_n13")], "ec_n13"),
        ("n19", 19, [("secp_a0_p13", "secp4_p13_n19"), ("ec_prime", "ec_n19"), ("anom_a0", "anom_n19")], "ec_n19"),
        ("n23", 23, [("ec_prime", "ec_n23"), ("anom", "anom_n23")], "ec_n23"),
        ("n29", 29, [("ec_prime", "ec_n29"), ("anom", "anom_n29")], "ec_n29"),
        ("n31", 31, [("ec_prime", "ec_n31"), ("anom", "anom_n31"), ("secp6k1_p43", "secp6k1_n31")], "ec_n31"),
    ]
    for rlabel, n_ord, curve_pairs, ref_cname in matched_rungs:
        rung_out: Dict[str, Any] = {"n": n_ord, "active_pts": n_ord - 1}
        # Curves (full compressed (x, y_sign) AND reduced x-only g(x)!)
        for tag, cname in curve_pairs:
            c = catalog[cname]
            d_comp, pts_comp = build_curve_lsb_instance(c, total=False)
            in_names = [f"x{j}" for j in range(c["bx"])] + ["y_sign"]
            res_comp = find_exact_mc(d_comp, pts_comp, timeout_per_m=12.0, max_m=7, input_names=in_names)
            # Also check reduced g(x) on bx bits directly
            d_gx, pts_gx = build_curve_gx_instance(c)
            res_gx = find_exact_mc(d_gx, pts_gx, timeout_per_m=10.0, max_m=6)
            rung_out[tag] = {
                "curve": cname, "p": c["p"], "bx": c["bx"], "d_comp": d_comp,
                "is_anomalous": c["is_anomalous"], "is_glv_a0": c["is_glv_a0"],
                "compressed": res_comp,
                "gx_only": res_gx,
            }
            ana = res_comp["anatomy"]
            ys_nl = ana["last_bit_in_and_cone"] if ana else None
            print(f"  [Exp1B MC {rlabel}] {tag:12s} (p={c['p']:2d},d={d_comp}): {res_comp['status']} MC={res_comp['mc']} (gx={res_gx['mc']}, deg={res_comp['min_f2_deg']}, y_in_AND={ys_nl}) in {res_comp['total_sec']}s", flush=True)

        # Single-clock controls (aff_shift, aff_full) on exact order n_ord
        for amode in ("aff_shift", "aff_full"):
            d_aff, pts_aff, ameta = build_affine_lsb_instance(n_ord, amode, total=False)
            res_aff = find_exact_mc(d_aff, pts_aff, timeout_per_m=12.0, max_m=7)
            rung_out[amode] = {"meta": ameta, "result": res_aff}
            print(f"  [Exp1B MC {rlabel}] {amode:12s} (n={n_ord:2d},d={d_aff}): {res_aff['status']} MC={res_aff['mc']} (deg={res_aff['min_f2_deg']}) in {res_aff['total_sec']}s", flush=True)

        # Control C: 5 seeds rand_sym + 5 seeds rand_perm on reference curve's exact active domain
        ref_c = catalog[ref_cname]
        d_ref, pts_ref = build_curve_lsb_instance(ref_c, total=False)
        in_names_ref = [f"x{j}" for j in range(ref_c["bx"])] + ["y_sign"]

        rsym_list = build_random_sym_instances(ref_c, n_seeds=5, total=False)
        rsym_runs = run_parallel_tasks(lambda rp: find_exact_mc(d_ref, rp, timeout_per_m=8.0, max_m=6, input_names=in_names_ref), rsym_list, max_workers=par_workers)
        rung_out["rand_sym"] = {"ref_curve": ref_cname, "summary": summarize_seed_vals([r["mc"] for r in rsym_runs]), "runs": rsym_runs}

        rperm_list = build_random_perm_instances(d_ref, pts_ref, n_seeds=5)
        rperm_runs = run_parallel_tasks(lambda rp: find_exact_mc(d_ref, rp, timeout_per_m=8.0, max_m=7, input_names=in_names_ref), rperm_list, max_workers=par_workers)
        rung_out["rand_perm"] = {"ref_curve": ref_cname, "summary": summarize_seed_vals([r["mc"] for r in rperm_runs]), "runs": rperm_runs}
        print(f"  [Exp1B MC {rlabel}] rand_sym={rung_out['rand_sym']['summary']['vals']} (mean={rung_out['rand_sym']['summary']['mean']}) | rand_perm={rung_out['rand_perm']['summary']['vals']} (mean={rung_out['rand_perm']['summary']['mean']})", flush=True)

        results["exp1_mc"]["lsb_in_curve"][rlabel] = rung_out
    save_json(output_path, results)

    # 1C: Total Boolean lsb(k) (0 off-curve!) on b = 4 (n=7,11,13,19_p13) and b = 5 (n=19,23)
    print("\n--- EXP 1C: Total Boolean lsb(k) (0 off-curve) ---", flush=True)
    for label, cname in [
        ("b4_n7_secp4k1", "secp4k1_n7"),
        ("b4_n11_ec", "ec_n11"),
        ("b4_n11_anom", "anom_n11"),
        ("b4_n13_ec", "ec_n13"),
        ("b4_n13_anom", "anom_n13"),
        ("b4_n19_secp", "secp4_p13_n19"),
        ("b5_n19_ec", "ec_n19"),
        ("b5_n19_anom", "anom_n19"),
    ]:
        c = catalog[cname]
        d_tot, pts_tot = build_curve_lsb_instance(c, total=True)
        in_names = [f"x{j}" for j in range(c["bx"])] + ["y_sign"]
        res_tot = find_exact_mc(d_tot, pts_tot, timeout_per_m=10.0, max_m=7, input_names=in_names)
        ana = res_tot["anatomy"]
        ys_nl = ana["last_bit_in_and_cone"] if ana else None
        results["exp1_mc"]["lsb_total"][label] = {"curve": cname, "p": c["p"], "n": c["n"], "d": d_tot, "result": res_tot}
        print(f"  [Exp1C Total MC] {label:16s} (d={d_tot}, N={len(pts_tot)}): {res_tot['status']} MC={res_tot['mc']} (lb={res_tot['mc_lb']}, deg={res_tot['min_f2_deg']}, y_in_AND={ys_nl}) in {res_tot['total_sec']}s", flush=True)
    # Also total Boolean aff_shift/aff_full at n=11, 13, 19
    for n_ord in (11, 13, 19):
        for amode in ("aff_shift", "aff_full"):
            d_aff, pts_aff, ameta = build_affine_lsb_instance(n_ord, amode, total=True)
            res_aff = find_exact_mc(d_aff, pts_aff, timeout_per_m=10.0, max_m=7)
            results["exp1_mc"]["lsb_total"][f"{amode}_n{n_ord}"] = {"meta": ameta, "result": res_aff}
            print(f"  [Exp1C Total MC] {amode}_n{n_ord:2d}       (d={d_aff}, N={len(pts_aff)}): {res_aff['status']} MC={res_aff['mc']} (deg={res_aff['min_f2_deg']}) in {res_aff['total_sec']}s", flush=True)
    save_json(output_path, results)
    print(f"[TIME] After Exp 1: {elapsed_global():.1f}s", flush=True)

    # -------------------------------------------------------------------------
    # EXP 2: Exact Minimum General B_2 Gate Count & Mandatory XOR Fraction
    # -------------------------------------------------------------------------
    print("\n=== EXP 2: Exact Minimum General B_2 Gate Count & XOR Fraction ===", flush=True)

    # 2A: isValidSecpX on b = 4 (in_field & total) and b = 5 (p=19 in_field & total)
    for label, cname in [
        ("b4_secp4k1_p13", "secp4k1_n7"),
        ("b4_secp4_p13_n19", "secp4_p13_n19"),
        ("b4_anom_p11", "anom_n11"),
        ("b4_anom_p13", "anom_n13"),
        ("b5_secp5_p19_n13", "secp5_p19_n13"),
        ("b5_anom_p19", "anom_n19"),
    ]:
        if elapsed_global() > soft_budget_s * 0.65:
            print("  [BUDGET] Skipping remaining Exp2A to stay inside budget.", flush=True)
            break
        c = catalog[cname]
        entry = {"curve": cname, "p": c["p"], "n": c["n"], "bx": c["bx"]}
        for mode_name, total_flag in [("in_field", False), ("total", True)]:
            d, pts = build_is_valid_x_instance(c, total=total_flag)
            res = find_exact_b2(d, pts, timeout_per_r=10.0, max_r=9 if c["bx"] == 4 else 10)
            entry[mode_name] = res
            ana = res["anatomy"]
            xf = ana["xor_fraction"] if ana else None
            xm = res["xor_probe"].get("xor_mandatory_at_opt")
            print(f"  [Exp2A B2 validX] {label:18s} ({mode_name:8s}): {res['status']} B2={res['b2_size']} (lb={res['b2_lb']}, xor_frac={xf}, xor_mand={xm}) in {res['total_sec']}s", flush=True)
        if cname == "anom_n13":
            for mode_name, total_flag in [("in_field", False), ("total", True)]:
                r_list = build_random_validx_instances(c, total=total_flag, n_seeds=5)
                r_runs = run_parallel_tasks(lambda rp: find_exact_b2(c["bx"], rp, timeout_per_r=8.0, max_r=9, probe_xor_bounds=True), r_list, max_workers=par_workers)
                entry[f"rand_{mode_name}"] = {
                    "size_summary": summarize_seed_vals([r["b2_size"] for r in r_runs]),
                    "xor_fracs": [r["anatomy"]["xor_fraction"] if r["anatomy"] else None for r in r_runs],
                    "xor_mand": [r["xor_probe"].get("xor_mandatory_at_opt") for r in r_runs],
                    "runs": r_runs,
                }
                print(f"    [rand B2 validX {mode_name}] sizes={entry[f'rand_{mode_name}']['size_summary']['vals']} xor_mand={entry[f'rand_{mode_name}']['xor_mand']}", flush=True)
        results["exp2_b2"]["isValidSecpX"][label] = entry
    save_json(output_path, results)

    # 2B: lsb(k) B_2 exact synthesis across b = 4 (n=7, 11, 13, 19_p13) and b = 5 (n=13_p19, 19)
    b2_rungs = [
        ("n7", 7, [("secp4k1", "secp4k1_n7"), ("anom", "anom_n7")], "secp4k1_n7", 5),
        ("n11", 11, [("ec_prime", "ec_n11"), ("anom", "anom_n11")], "ec_n11", 5),
        ("n13", 13, [("ec_prime", "ec_n13"), ("secp_a0_p19", "secp5_p19_n13"), ("anom", "anom_n13")], "ec_n13", 5),
        ("n19_b4", 19, [("secp_a0_p13", "secp4_p13_n19")], "secp4_p13_n19", 3),
        ("n19_b5", 19, [("ec_prime", "ec_n19"), ("anom_a0", "anom_n19")], "ec_n19", 3),
    ]
    for rlabel, n_ord, curve_pairs, ref_cname, n_rand in b2_rungs:
        if elapsed_global() > soft_budget_s * 0.72:
            print(f"  [BUDGET] Stopping Exp2B at {rlabel} ({elapsed_global():.1f}s) to reserve time for Exp 3.", flush=True)
            break
        rung_out: Dict[str, Any] = {"n": n_ord}
        for tag, cname in curve_pairs:
            c = catalog[cname]
            d_comp, pts_comp = build_curve_lsb_instance(c, total=False)
            in_names = [f"x{j}" for j in range(c["bx"])] + ["y_sign"]
            res_comp = find_exact_b2(d_comp, pts_comp, timeout_per_r=10.0, max_r=9, input_names=in_names)
            # Also solve reduced g(x) to check exact B2(f) == B2(g) + 1 relation!
            d_gx, pts_gx = build_curve_gx_instance(c)
            res_gx = find_exact_b2(d_gx, pts_gx, timeout_per_r=8.0, max_r=8)
            rung_out[tag] = {"curve": cname, "p": c["p"], "bx": c["bx"], "compressed": res_comp, "gx_only": res_gx}
            ana = res_comp["anatomy"]
            xf = ana["xor_fraction"] if ana else None
            xm = res_comp["xor_probe"].get("xor_mandatory_at_opt")
            print(f"  [Exp2B B2 {rlabel:6s}] {tag:12s}: {res_comp['status']} B2={res_comp['b2_size']} (gx={res_gx['b2_size']}, lb={res_comp['b2_lb']}, xor={xf}, mand={xm}) in {res_comp['total_sec']}s", flush=True)

        if rlabel in ("n7", "n11", "n13", "n19_b5"):
            for amode in ("aff_shift", "aff_full"):
                d_aff, pts_aff, ameta = build_affine_lsb_instance(n_ord, amode, total=False)
                res_aff = find_exact_b2(d_aff, pts_aff, timeout_per_r=10.0, max_r=9)
                rung_out[amode] = {"meta": ameta, "result": res_aff}
                ana = res_aff["anatomy"]
                xf = ana["xor_fraction"] if ana else None
                xm = res_aff["xor_probe"].get("xor_mandatory_at_opt")
                print(f"  [Exp2B B2 {rlabel:6s}] {amode:12s}: {res_aff['status']} B2={res_aff['b2_size']} (lb={res_aff['b2_lb']}, xor={xf}, mand={xm}) in {res_aff['total_sec']}s", flush=True)

        ref_c = catalog[ref_cname]
        d_ref, pts_ref = build_curve_lsb_instance(ref_c, total=False)
        in_names_ref = [f"x{j}" for j in range(ref_c["bx"])] + ["y_sign"]

        rsym_list = build_random_sym_instances(ref_c, n_seeds=n_rand, total=False)
        rsym_runs = run_parallel_tasks(lambda rp: find_exact_b2(d_ref, rp, timeout_per_r=8.0, max_r=9, input_names=in_names_ref), rsym_list, max_workers=par_workers)
        rung_out["rand_sym"] = {
            "ref_curve": ref_cname,
            "summary": summarize_seed_vals([r["b2_size"] for r in rsym_runs]),
            "xor_fracs": [r["anatomy"]["xor_fraction"] if r["anatomy"] else None for r in rsym_runs],
            "xor_mand": [r["xor_probe"].get("xor_mandatory_at_opt") for r in rsym_runs],
            "runs": rsym_runs,
        }

        rperm_list = build_random_perm_instances(d_ref, pts_ref, n_seeds=n_rand)
        rperm_runs = run_parallel_tasks(lambda rp: find_exact_b2(d_ref, rp, timeout_per_r=8.0, max_r=9, input_names=in_names_ref), rperm_list, max_workers=par_workers)
        rung_out["rand_perm"] = {
            "ref_curve": ref_cname,
            "summary": summarize_seed_vals([r["b2_size"] for r in rperm_runs]),
            "xor_fracs": [r["anatomy"]["xor_fraction"] if r["anatomy"] else None for r in rperm_runs],
            "xor_mand": [r["xor_probe"].get("xor_mandatory_at_opt") for r in rperm_runs],
            "runs": rperm_runs,
        }
        print(f"  [Exp2B B2 {rlabel:6s}] rand_sym={rung_out['rand_sym']['summary']['vals']} (xor={rung_out['rand_sym']['xor_fracs']}) | rand_perm={rung_out['rand_perm']['summary']['vals']}", flush=True)
        results["exp2_b2"]["lsb_in_curve"][rlabel] = rung_out
    # 2C: Total Boolean B_2 on b = 4 (n=7, 11, 13)
    for label, cname in [("b4_n7_secp4k1", "secp4k1_n7"), ("b4_n11_ec", "ec_n11"), ("b4_n11_anom", "anom_n11"), ("b4_n13_ec", "ec_n13"), ("b4_n13_anom", "anom_n13")]:
        if elapsed_global() > soft_budget_s * 0.74:
            break
        c = catalog[cname]
        d_tot, pts_tot = build_curve_lsb_instance(c, total=True)
        in_names = [f"x{j}" for j in range(c["bx"])] + ["y_sign"]
        res_tot = find_exact_b2(d_tot, pts_tot, timeout_per_r=10.0, max_r=9, input_names=in_names)
        results["exp2_b2"]["lsb_total"][label] = {"curve": cname, "p": c["p"], "n": c["n"], "d": d_tot, "result": res_tot}
        ana = res_tot["anatomy"]
        print(f"  [Exp2C Total B2] {label:16s}: {res_tot['status']} B2={res_tot['b2_size']} (lb={res_tot['b2_lb']}, xor={ana['xor_fraction'] if ana else None}, y_nl={ana['last_bit_in_nl_cone'] if ana else None}) in {res_tot['total_sec']}s", flush=True)
    save_json(output_path, results)
    print(f"[TIME] After Exp 2: {elapsed_global():.1f}s", flush=True)

    # -------------------------------------------------------------------------
    # EXP 3: Exact Minimum Depth-2 TC^0 Width (MAJ_s, OR_s, XOR_s o LTF) via CP-SAT
    # -------------------------------------------------------------------------
    import ortools
    results["meta"]["ortools_version"] = ortools.__version__
    print(f"\n=== EXP 3: Exact Depth-2 TC^0 (MAJ_s / OR_s / XOR_s o LTF via CP-SAT {ortools.__version__}) ===", flush=True)

    # 3A: isValidSecpX across b = 4, 5, 6 (in_field & total, W = 8)
    tc0_validx_targets = [
        ("b4_secp4k1_p13", "secp4k1_n7"),
        ("b4_secp4_p13_n19", "secp4_p13_n19"),
        ("b4_anom_p11", "anom_n11"),
        ("b4_anom_p13", "anom_n13"),
        ("b5_secp5_p19_n13", "secp5_p19_n13"),
        ("b5_anom_p19", "anom_n19"),
        ("b5_secp5_p31_n43", "secp5_p31_n43"),
        ("b5_anom_p31", "anom_n31"),
        ("b6_secp6k1_p43", "secp6k1_n31"),
        ("b6_anom_p37", "anom_n37"),
        ("b6_anom6_p61", "anom6_p61"),
    ]
    for label, cname in tc0_validx_targets:
        c = catalog[cname]
        d_in, pts_in = build_is_valid_x_instance(c, total=False)
        d_tot, pts_tot = build_is_valid_x_instance(c, total=True)
        tmo = 6.0 if c["bx"] <= 5 else 8.0
        entry = {"curve": cname, "p": c["p"], "n": c["n"], "bx": c["bx"], "hw": len(c["valid_xs"])}
        for mode_name, (d, pts) in [("in_field", (d_in, pts_in)), ("total", (d_tot, pts_tot))]:
            m_out = {}
            for comb in ("MAJ", "OR", "XOR"):
                m_out[comb] = find_exact_tc0(d, pts, comb, W=8, timeout_per_s=tmo, max_s=11, num_workers=cp_workers)
            entry[mode_name] = m_out
            print(
                f"  [Exp3A TC0 validX] {label:18s} ({mode_name:8s}): "
                f"MAJ={m_out['MAJ']['width']}({m_out['MAJ']['status'][:3]}) "
                f"OR={m_out['OR']['width']}({m_out['OR']['status'][:3]}) "
                f"XOR={m_out['XOR']['width']}({m_out['XOR']['status'][:3]})",
                flush=True,
            )
        if cname in ("anom_n13", "anom_n31", "secp6k1_n31"):
            r_list = build_random_validx_instances(c, total=False, n_seeds=3)
            r_maj = [find_exact_tc0(c["bx"], rp, "MAJ", W=8, timeout_per_s=6.0, max_s=11, num_workers=cp_workers) for rp in r_list]
            r_or = [find_exact_tc0(c["bx"], rp, "OR", W=8, timeout_per_s=6.0, max_s=11, num_workers=cp_workers) for rp in r_list]
            entry["rand_in_field"] = {
                "MAJ": summarize_seed_vals([r["width"] for r in r_maj]),
                "OR": summarize_seed_vals([r["width"] for r in r_or]),
            }
            print(f"    [rand TC0 validX in_field] {label}: MAJ={entry['rand_in_field']['MAJ']['vals']} OR={entry['rand_in_field']['OR']['vals']}", flush=True)
        results["exp3_tc0"]["isValidSecpX"][label] = entry
    save_json(output_path, results)

    # 3B: lsb(k) Depth-2 TC^0 across matched-order ladder n = 7, 11, 13, 19, 23, 29, 31 (W = 8)
    for rlabel, n_ord, curve_pairs, ref_cname in matched_rungs:
        if elapsed_global() > soft_budget_s * 0.92:
            print(f"  [BUDGET] Stopping Exp3B at {rlabel} ({elapsed_global():.1f}s) to stay strictly under 6 min.", flush=True)
            break
        rung_out: Dict[str, Any] = {"n": n_ord, "W": 8}
        tmo = 6.0 if n_ord <= 23 else 8.0
        for tag, cname in curve_pairs:
            c = catalog[cname]
            d_comp, pts_comp = build_curve_lsb_instance(c, total=False)
            c_out = {}
            for comb in ("MAJ", "OR", "XOR"):
                c_out[comb] = find_exact_tc0(d_comp, pts_comp, comb, W=8, timeout_per_s=tmo, max_s=11, num_workers=cp_workers)
            rung_out[tag] = {"curve": cname, "p": c["p"], "bx": c["bx"], "d_comp": d_comp, "results": c_out}
            print(
                f"  [Exp3B TC0 {rlabel}] {tag:12s} (W=8): "
                f"MAJ={c_out['MAJ']['width']}({c_out['MAJ']['status'][:3]}) "
                f"OR={c_out['OR']['width']}({c_out['OR']['status'][:3]}) "
                f"XOR={c_out['XOR']['width']}({c_out['XOR']['status'][:3]})",
                flush=True,
            )

        for amode in ("aff_shift", "aff_full"):
            d_aff, pts_aff, ameta = build_affine_lsb_instance(n_ord, amode, total=False)
            a_out = {}
            for comb in ("MAJ", "OR", "XOR"):
                a_out[comb] = find_exact_tc0(d_aff, pts_aff, comb, W=8, timeout_per_s=tmo, max_s=11, num_workers=cp_workers)
            rung_out[amode] = {"meta": ameta, "results": a_out}
            print(
                f"  [Exp3B TC0 {rlabel}] {amode:12s} (W=8): "
                f"MAJ={a_out['MAJ']['width']}({a_out['MAJ']['status'][:3]}) "
                f"OR={a_out['OR']['width']}({a_out['OR']['status'][:3]}) "
                f"XOR={a_out['XOR']['width']}({a_out['XOR']['status'][:3]})",
                flush=True,
            )

        ref_c = catalog[ref_cname]
        d_ref, pts_ref = build_curve_lsb_instance(ref_c, total=False)
        n_s = 3
        rsym_list = build_random_sym_instances(ref_c, n_seeds=n_s, total=False)
        rperm_list = build_random_perm_instances(d_ref, pts_ref, n_seeds=n_s)
        rung_out["rand_sym"] = {}
        rung_out["rand_perm"] = {}
        for comb in ("MAJ", "OR", "XOR"):
            rs_runs = [find_exact_tc0(d_ref, rp, comb, W=8, timeout_per_s=5.0, max_s=11, num_workers=cp_workers) for rp in rsym_list]
            rp_runs = [find_exact_tc0(d_ref, rp, comb, W=8, timeout_per_s=5.0, max_s=11, num_workers=cp_workers) for rp in rperm_list]
            rung_out["rand_sym"][comb] = {"summary": summarize_seed_vals([r["width"] for r in rs_runs]), "runs": rs_runs}
            rung_out["rand_perm"][comb] = {"summary": summarize_seed_vals([r["width"] for r in rp_runs]), "runs": rp_runs}
        print(
            f"  [Exp3B TC0 {rlabel}] rand_sym MAJ={rung_out['rand_sym']['MAJ']['summary']['vals']} OR={rung_out['rand_sym']['OR']['summary']['vals']} | "
            f"rand_perm MAJ={rung_out['rand_perm']['MAJ']['summary']['vals']} OR={rung_out['rand_perm']['OR']['summary']['vals']}",
            flush=True,
        )
        results["exp3_tc0"]["lsb_in_curve"][rlabel] = rung_out
    save_json(output_path, results)

    # 3C: Weight-Bound Sensitivity Sweep W in {4, 8, 16, 32} on Flagship Rungs (evenResidue snap-in test!)
    print("\n--- EXP 3C: Weight Sensitivity Sweep W in {4, 8, 16, 32} ---", flush=True)
    sweep_targets = [
        ("n13_ec", "curve", "ec_n13"),
        ("n13_anom", "curve", "anom_n13"),
        ("n13_aff_full", "aff_full", 13),
        ("n19_ec", "curve", "ec_n19"),
        ("n19_anom", "curve", "anom_n19"),
        ("n19_aff_full", "aff_full", 19),
        ("n31_secp6k1", "curve", "secp6k1_n31"),
        ("n31_anom", "curve", "anom_n31"),
        ("n31_aff_full", "aff_full", 31),
        ("n31_aff_shift", "aff_shift", 31),
    ]
    for label, kind, ref in sweep_targets:
        if elapsed_global() > soft_budget_s + 30.0:
            break
        if kind == "curve":
            c = catalog[ref]
            d, pts = build_curve_lsb_instance(c, total=False)
        else:
            d, pts, _ = build_affine_lsb_instance(ref, kind, total=False)
        sw = {}
        for W in (4, 8, 16, 32):
            sw[str(W)] = {
                "MAJ": find_exact_tc0(d, pts, "MAJ", W=W, timeout_per_s=5.0, max_s=11, num_workers=cp_workers),
                "OR": find_exact_tc0(d, pts, "OR", W=W, timeout_per_s=5.0, max_s=11, num_workers=cp_workers),
            }
        results["exp3_tc0"]["weight_sweep"][label] = sw
        maj_str = " ".join(f"W{W}:{sw[str(W)]['MAJ']['width']}" for W in (4, 8, 16, 32))
        or_str = " ".join(f"W{W}:{sw[str(W)]['OR']['width']}" for W in (4, 8, 16, 32))
        print(f"  [Exp3C Sweep] {label:14s} | MAJ [{maj_str}] | OR [{or_str}]", flush=True)

    results["meta"]["wall_clock_sec"] = round(elapsed_global(), 2)
    save_json(output_path, results)
    print(f"\n[DONE] Complete Sketch 13 suite finished in {results['meta']['wall_clock_sec']}s -> {output_path}", flush=True)
    return results


def run_verify_only() -> None:
    """Fast local structural sanity check (NO heavy SAT/CP-SAT solves!)."""
    catalog = build_curve_catalog()
    print(f"[VERIFY-ONLY] All {len(catalog)} curves passed exhaustive enumeration & negation-symmetry checks.")
    for name, c in catalog.items():
        if c["is_anomalous"]:
            sv = verify_smart_padic_lift(c)
            print(f"  Smart verified on {name} (p=n={c['p']}, a_lift={sv['a_lift']}, b_lift={sv['b_lift']})")
    ct = compute_crossover_table()
    print(f"[VERIFY-ONLY] Crossover bitwidths: {ct['crossovers']}")
    # Check min_f2_degree on tiny n=7 curve
    c7 = catalog["secp4k1_n7"]
    d, pts = build_curve_lsb_instance(c7, total=False)
    print(f"[VERIFY-ONLY] secp4k1_n7 lsb(k): d={d}, N={len(pts)}, min_f2_deg={min_f2_degree(d, pts)}")
    d_vx, pts_vx = build_is_valid_x_instance(c7, total=True)
    print(f"[VERIFY-ONLY] secp4k1_n7 isValidSecpX(total): d={d_vx}, N={len(pts_vx)}, min_f2_deg={min_f2_degree(d_vx, pts_vx)}")


def main() -> None:
    parser = argparse.ArgumentParser(description="Sketch 13: Exact SAT / CP-SAT Dark-Room Circuit X-Ray")
    parser.add_argument("--verify-only", action="store_true", help="Fast local curve & Smart verification (no solving)")
    parser.add_argument("--output", type=str, default="results.json", help="Output JSON path")
    parser.add_argument("--budget", type=float, default=270.0, help="Soft wall-clock budget in seconds")
    args = parser.parse_args()

    if args.verify_only:
        run_verify_only()
    else:
        run_all_experiments(output_path=args.output, soft_budget_s=args.budget)


if __name__ == "__main__":
    main()
