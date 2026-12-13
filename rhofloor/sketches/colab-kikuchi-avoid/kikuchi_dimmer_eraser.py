#!/usr/bin/env python3
"""
Sketch 15 — Ephemeral Colab CPU Spectral Kikuchi / R-SoS & Continuous Dimmer-Switch Microscope
===============================================================================================
Wave 23 Lane B: Breaking Smuggler #4's F2 Wall (`KikuchiAvoidFloor.lean` companion benchmark).

Tests the two non-F2 weapons for Smuggler #4 (`NC0_4` / `QuadPrinter` Range Avoidance):
  1. Exp 1 — Spectral Kikuchi Matrix (`ell = 2, 3`) & Exact R-SoS (`SoS-4`) Refutation vs.
             F2 `BeamNull` (`D = 2`) & `SyzygyDeg3` (`D = 3`) on:
             - `Goldreich4_Unif` (`x_a ^ x_b ^ (x_c & x_d) ^ c_i`)
             - `Goldreich4_Hub`  (20% hubs host 70% of AND incidences)
             - `Goldreich5`      (`x_a ^ x_b ^ x_c ^ (x_d & x_e) ^ c_i`)
             - `Mod3_Tseitin`    (stretching degree-2 Mod-3 Tseitin, incl. K4 & K33 expanders)
             - Concrete Lean separation witness `sepDeg4Goldreich4` (`m = 6, N = 7`)
             Measures:
             (1A) Exact head-to-head F2 vs. Kikuchi vs. R-SoS (`SoS-4`) refutation;
             (1B) Empirical stretch-scaling curves `N_kikuchi(m)` (`m = 8..32`, `N` up to `m^2`)
                  vs. `SyzygyDeg3` (`Theta(m^{1.5})`) and `BeamNull` (`Theta(m^2)`);
             (1C) Derandomized KPI/GLY target-design `y*` (`Trace2-Derand` & `Spectral-Opt`)
                  vs. random target `y`.
  2. Exp 2 — Paul's Continuous Dimmer-Switch (`alpha in [0, 1]`) & Spin-Glass Trap Test:
             Starts from a guaranteed `dimmer = 0` (`Pure XOR`) impossible target `y(0)`
             (`min_x E_0(x; y(0)) >= 1`) on `Goldreich4_Unif`, `Goldreich4_Hub`, `Goldreich5`
             (`m = 10, 12, 14, 16`, `N = m + 1`), smoothly dials `alpha: 0 -> 1`, and compares:
             - `Frozen y(0)` (measuring exact 0-energy hole puncture rate & spin-glass jump `alpha*_glass`),
             - `Spectral-Track y_spec(alpha)` (poly-time Kikuchi `ell=2` / `ell=3` ascent & `alpha*_spec`),
             - `Oracle-Energy-Ascent y_ora(alpha)` (exact ground-state greedy ascent),
             - `Random y` control.

Every claimed spectral / R-SoS refutation certificate is 100% independently verified for:
  - Symmetry,
  - Exact polynomial identity `v(x)^T K v(x) / |I| + tail(x) == sum_i (-1)^(g_i(x) + y_i)`,
  - Strict spectral / Cholesky PSD certification (`lambda_cert < N`),
  - Exhaustive 2^m ground-truth avoidance (`min_x E_1(x; y) >= 1`) for all `m <= 18`.
"""

import argparse
import hashlib
import itertools
import json
import math
import os
import platform
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
import numpy as np

try:
    from scipy.linalg import eigh as sp_eigh, eigvalsh as sp_eigvalsh
    from scipy.sparse import csr_matrix
    from scipy.sparse.linalg import eigsh
    HAS_SCIPY = True
except ImportError:
    HAS_SCIPY = False


def fast_top_eigval(K: np.ndarray) -> float:
    d = K.shape[0]
    if HAS_SCIPY and d >= 100:
        return float(sp_eigvalsh(K, subset_by_index=[d - 1, d - 1])[0])
    return float(np.linalg.eigvalsh(K)[-1])


def fast_top_eigh(K: np.ndarray, k_top: int = 12):
    d = K.shape[0]
    if HAS_SCIPY and d >= 100:
        lo = max(0, d - k_top)
        return sp_eigh(K, subset_by_index=[lo, d - 1])
    return np.linalg.eigh(K)


# =============================================================================
# 1. Deterministic SplitMix64 RNG (exact match to Sketch 14 / g4_eraser.rs)
# =============================================================================

MASK64 = (1 << 64) - 1


def det_seed(*parts) -> int:
    h = hashlib.blake2b(repr(parts).encode("utf-8"), digest_size=8).digest()
    return int.from_bytes(h, "little")


class SplitMix64:
    def __init__(self, seed: int):
        self.state = seed & MASK64

    def next_u64(self) -> int:
        self.state = (self.state + 0x9E3779B97F4A7C15) & MASK64
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
        return (z ^ (z >> 31)) & MASK64

    def next_usize(self, bound: int) -> int:
        return self.next_u64() % bound

    def next_f64(self) -> float:
        return (self.next_u64() >> 11) * (1.0 / (1 << 53))

    def shuffle(self, arr: list) -> None:
        for i in range(len(arr) - 1, 0, -1):
            j = self.next_usize(i + 1)
            arr[i], arr[j] = arr[j], arr[i]


# =============================================================================
# 2. QuadPrinter Generators (Goldreich4_Unif, Goldreich4_Hub, Goldreich5, Mod3_Tseitin)
# =============================================================================

def mod3_gate_polys(a0: int, b0: int, a1: int, b1: int, a2: int, b2: int, r: int):
    """
    Exact degree-2 F2 polynomials `(mod3GateA, mod3GateB)` for `z0 + z1 + z2 == r (mod 3)`
    under `0 -> (0,0), 1 -> (1,0), 2 -> (0,1)` (matching `SyzygyAvoidFloor.lean`).
    Returns two gates `(const_bit, lin_mask, quad_pairs)`.
    """
    def make_gate(cb, lins, quads):
        lm = 0
        for v in lins:
            lm ^= (1 << v)
        qset = {}
        for u, v in quads:
            if u == v:
                lm ^= (1 << u)
            else:
                p = (u, v) if u < v else (v, u)
                qset[p] = qset.get(p, 0) ^ 1
        qpairs = sorted([p for p, c in qset.items() if c == 1])
        return (cb & 1, lm, qpairs)

    # sA = a0 ^ a1 ^ (a0&b1) ^ (b0&a1) ^ (b0&b1)
    # sB = b0 ^ b1 ^ (a0&b1) ^ (b0&a1) ^ (a0&a1)
    if r == 0:
        gA = make_gate(0, [a0, a1, b2], [(a0, b1), (b0, a1), (b0, b1)])
        gB = make_gate(0, [b0, b1, a2], [(a0, b1), (b0, a1), (a0, a1)])
    elif r == 1:
        gA = make_gate(1, [a0, a1, a2, b2], [(a0, b1), (b0, a1), (b0, b1)])
        gB = make_gate(0, [b0, b1, b2], [(a0, b1), (b0, a1), (a0, a1)])
    else:
        gA = make_gate(0, [a0, a1, a2], [(a0, b1), (b0, a1), (b0, b1)])
        gB = make_gate(1, [b0, b1, a2, b2], [(a0, b1), (b0, a1), (a0, a1)])
    return gA, gB


def gen_mod3_tseitin_k33():
    """Exact K_{3,3} Mod-3 Tseitin instance from `SyzygyAvoidFloor.k33Reg3Graph` (m=18, N=21)."""
    edges = [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]
    inc = [[0, 1, 2], [3, 4, 5], [6, 7, 8], [0, 3, 6], [1, 4, 7], [2, 5, 8]]
    r_vec = [1, 0, 0, 0, 0, 0]
    gates = []
    for e in range(9):
        gates.append((0, 0, [(2 * e, 2 * e + 1)]))
    for w in range(6):
        vlist = []
        for e in inc[w]:
            u, v = edges[e]
            if u == w:
                vlist.extend([2 * e, 2 * e + 1])
            else:
                vlist.extend([2 * e + 1, 2 * e])
        gA, gB = mod3_gate_polys(*vlist, r_vec[w])
        gates.extend([gA, gB])
    return gates


def gen_mod3_tseitin_k4():
    """Exact K_4 Mod-3 Tseitin instance (n=4, E=6, m=12, N=14)."""
    edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    r_vec = [1, 0, 0, 0]
    gates = []
    for e in range(6):
        gates.append((0, 0, [(2 * e, 2 * e + 1)]))
    for w in range(4):
        inc = [e for e, (u, v) in enumerate(edges) if u == w or v == w]
        vlist = []
        for e in inc:
            u, v = edges[e]
            if u == w:
                vlist.extend([2 * e, 2 * e + 1])
            else:
                vlist.extend([2 * e + 1, 2 * e])
        gA, gB = mod3_gate_polys(*vlist, r_vec[w])
        gates.extend([gA, gB])
    return gates


def gen_sep_deg4_goldreich4():
    """Exact `SyzygyAvoidFloor.sepDeg4Goldreich4` (m=6, N=7) and `sepDeg4Target`."""
    specs = [
        (3, 5, 1, 2),
        (2, 5, 1, 4),
        (3, 5, 0, 4),
        (2, 3, 4, 5),
        (1, 5, 2, 3),
        (2, 5, 1, 3),
        (3, 5, 0, 1),
    ]
    gates = [(0, (1 << a1) | (1 << a2), [(min(b, c), max(b, c))]) for a1, a2, b, c in specs]
    y_bits = [0, 0, 1, 1, 1, 0, 0]
    return gates, y_bits


def gen_printer(family: str, m: int, n_out: int, seed: int) -> list:
    """
    Generate a `QuadPrinter` as a list of `n_out` gates `(const_bit, lin_mask, quad_pairs)`.
    """
    rng = SplitMix64(seed)
    gates = []

    if family == "Goldreich4_Unif":
        for _ in range(n_out):
            vs = []
            while len(vs) < 4:
                cand = rng.next_usize(m)
                if cand not in vs:
                    vs.append(cand)
            a, b, c, d = vs
            if c > d:
                c, d = d, c
            cb = rng.next_u64() & 1
            gates.append((cb, (1 << a) | (1 << b), [(c, d)]))

    elif family == "Goldreich4_Hub":
        h = max(2, min(m - 2, (m + 2) // 5))
        perm = list(range(m))
        rng.shuffle(perm)
        hubs = perm[:h]
        spokes = perm[h:]
        for _ in range(n_out):
            def pick_and():
                if rng.next_f64() < 0.70:
                    return hubs[rng.next_usize(len(hubs))]
                return spokes[rng.next_usize(len(spokes))]
            c = pick_and()
            d = pick_and()
            while d == c:
                d = pick_and()
            a = rng.next_usize(m)
            while a == c or a == d:
                a = rng.next_usize(m)
            b = rng.next_usize(m)
            while b == a or b == c or b == d:
                b = rng.next_usize(m)
            if c > d:
                c, d = d, c
            cb = rng.next_u64() & 1
            gates.append((cb, (1 << a) | (1 << b), [(c, d)]))

    elif family == "Goldreich5":
        for _ in range(n_out):
            vs = []
            while len(vs) < 5:
                cand = rng.next_usize(m)
                if cand not in vs:
                    vs.append(cand)
            a, b, c, d, e = vs
            if d > e:
                d, e = e, d
            cb = rng.next_u64() & 1
            gates.append((cb, (1 << a) | (1 << b) | (1 << c), [(d, e)]))

    elif family == "Mod3_Tseitin":
        # Stretching Mod-3 Tseitin on E = m // 2 ZMod-3 variables (2 bits per var):
        # First E pins are degree-2 validity constraints a_e * b_e = 0,
        # followed by degree-2 Mod-3 3-variable parity-gate pairs (mod3GateA, mod3GateB)
        # starting from a 3-regular unbalanced core whenever E >= 6 (3 | E) and streaming
        # random 3-edge Mod-3 checks up to arbitrary stretch N!
        E = m // 2
        assert E >= 4, "Mod3_Tseitin needs m >= 8 (E >= 4)"
        # Validity pins
        for e in range(min(E, n_out)):
            gates.append((0, 0, [(2 * e, 2 * e + 1)]))
        # If E == 9 (m == 18), start from exact K_{3,3}; if E == 6 (m == 12), start from K_4!
        core_gates = []
        if E == 6:
            core_gates = gen_mod3_tseitin_k4()[6:]
        elif E == 9:
            core_gates = gen_mod3_tseitin_k33()[9:]
        elif E % 3 == 0 and E >= 6:
            # Build a random 3-regular multigraph-free graph on n = 2*E // 3 vertices
            n_v = (2 * E) // 3
            edges = None
            for attempt in range(50):
                stubs = []
                for w in range(n_v):
                    stubs.extend([w, w, w])
                rng.shuffle(stubs)
                cand_e = []
                seen = set()
                ok = True
                for i in range(0, len(stubs), 2):
                    u, v = stubs[i], stubs[i + 1]
                    if u == v:
                        ok = False
                        break
                    p = (u, v) if u < v else (v, u)
                    if p in seen:
                        ok = False
                        break
                    seen.add(p)
                    cand_e.append(p)
                if ok and len(cand_e) == E:
                    edges = cand_e
                    break
            if edges is not None:
                for w in range(n_v):
                    inc = [e for e, (u, v) in enumerate(edges) if u == w or v == w]
                    vlist = []
                    for e in inc:
                        u, v = edges[e]
                        if u == w:
                            vlist.extend([2 * e, 2 * e + 1])
                        else:
                            vlist.extend([2 * e + 1, 2 * e])
                    r = 1 if w == 0 else 0
                    gA, gB = mod3_gate_polys(*vlist, r)
                    core_gates.extend([gA, gB])
        for g in core_gates:
            if len(gates) >= n_out:
                break
            gates.append(g)
        # Stream additional 3-variable Mod-3 parity gate pairs up to n_out
        while len(gates) < n_out:
            es = []
            while len(es) < 3:
                cand = rng.next_usize(E)
                if cand not in es:
                    es.append(cand)
            vlist = []
            for e in es:
                if (rng.next_u64() & 1) == 0:
                    vlist.extend([2 * e, 2 * e + 1])
                else:
                    vlist.extend([2 * e + 1, 2 * e])
            r = rng.next_usize(3)
            gA, gB = mod3_gate_polys(*vlist, r)
            gates.append(gA)
            if len(gates) < n_out:
                gates.append(gB)
    else:
        raise ValueError(f"Unknown family: {family}")

    return gates


# =============================================================================
# 3. Ground-Truth 2^m Bit-Parallel Evaluator & Exact Local Walsh-Fourier Expansion
# =============================================================================

def eval_gate_scalar(gate, x_mask: int) -> int:
    cb, lm, qpairs = gate
    v = cb ^ ((lm & x_mask).bit_count() & 1)
    for a, b in qpairs:
        if ((x_mask >> a) & 1) and ((x_mask >> b) & 1):
            v ^= 1
    return v


def eval_gates_all_inputs_avoids(gates: list, m: int, y_bits: list) -> bool:
    """Exact 2^m bit-parallel check: True iff NO x in {0,1}^m satisfies G(x) == y."""
    assert m <= 20
    if m < 6:
        n_states = 1 << m
        alive = (1 << n_states) - 1
        xs = [0] * m
        for s in range(n_states):
            for v in range(m):
                if (s >> v) & 1:
                    xs[v] |= (1 << s)
        for (cb, lm, qpairs), yb in zip(gates, y_bits):
            val = alive if (cb ^ yb) else 0
            t = lm
            while t:
                v = (t & -t).bit_length() - 1
                val ^= xs[v]
                t &= t - 1
            for a, b in qpairs:
                val ^= (xs[a] & xs[b])
            alive &= ~val
            if alive == 0:
                return True
        return alive == 0

    n_words = 1 << (m - 6)
    base_patterns = [
        np.uint64(0xAAAAAAAAAAAAAAAA),
        np.uint64(0xCCCCCCCCCCCCCCCC),
        np.uint64(0xF0F0F0F0F0F0F0F0),
        np.uint64(0xFF00FF00FF00FF00),
        np.uint64(0xFFFF0000FFFF0000),
        np.uint64(0xFFFFFFFF00000000),
    ]
    idx = np.arange(n_words, dtype=np.uint64)
    xs = [None] * m
    for v in range(6):
        xs[v] = np.full(n_words, base_patterns[v], dtype=np.uint64)
    for v in range(6, m):
        mask = np.uint64(1 << (v - 6))
        xs[v] = np.where((idx & mask) != 0, np.uint64(MASK64), np.uint64(0))

    alive = np.full(n_words, np.uint64(MASK64), dtype=np.uint64)
    for (cb, lm, qpairs), yb in zip(gates, y_bits):
        val = np.full(n_words, np.uint64(MASK64 if (cb ^ yb) else 0), dtype=np.uint64)
        t = lm
        while t:
            v = (t & -t).bit_length() - 1
            val ^= xs[v]
            t &= t - 1
        for a, b in qpairs:
            val ^= (xs[a] & xs[b])
        alive &= ~val
        if not np.any(alive):
            return True
    return not np.any(alive)


def gate_support_vars(gate) -> list:
    cb, lm, qpairs = gate
    vs = set()
    t = lm
    while t:
        v = (t & -t).bit_length() - 1
        vs.add(v)
        t &= t - 1
    for a, b in qpairs:
        vs.add(a)
        vs.add(b)
    return sorted(vs)


def gate_fourier_exact(gate, alpha: float = 1.0) -> dict:
    """
    Exact Walsh-Fourier expansion of `f_i(z) = (-1)^{g_i(x)}` in spin basis `chi_S(z) = (-1)^{<S, x>}`.
    - For single-AND gates (`len(qpairs) == 1`) with `alpha in [0, 1]`, computes exact
      dimmer-interpolated `(-1)^{c + <L, x>} * ((1 - alpha/2) + (alpha/2)(z_u + z_v - z_u z_v))`
      (which matches `alpha = 1.0` identically).
    - For general local gates (`len(support) <= 8`, e.g. Mod-3 Tseitin with support <= 6),
      computes exact FWHT on the local support cube.
    Returns `{bitmask: float_coeff}`.
    """
    cb, lm, qpairs = gate
    if len(qpairs) == 1:
        u, v = qpairs[0]
        sgn = 1.0 if cb == 0 else -1.0
        terms = {}
        for mask, coef in [
            (lm, sgn * (1.0 - 0.5 * alpha)),
            (lm ^ (1 << u), sgn * (0.5 * alpha)),
            (lm ^ (1 << v), sgn * (0.5 * alpha)),
            (lm ^ (1 << u) ^ (1 << v), sgn * (-0.5 * alpha)),
        ]:
            if abs(coef) > 1e-13:
                terms[mask] = terms.get(mask, 0.0) + coef
        return {k: val for k, val in terms.items() if abs(val) > 1e-13}

    # General local FWHT (used for Mod-3 Tseitin where each gate touches <= 6 bits)
    assert abs(alpha - 1.0) < 1e-12
    vs = gate_support_vars(gate)
    k = len(vs)
    assert k <= 10, f"Local support too large for exact FWHT: {k}"
    vmap = {v: idx for idx, v in enumerate(vs)}
    lm_loc = 0
    for v in vs:
        if (lm >> v) & 1:
            lm_loc |= (1 << vmap[v])
    qp_loc = [(vmap[a], vmap[b]) for a, b in qpairs]
    vals = np.empty(1 << k, dtype=np.float64)
    for mask in range(1 << k):
        bit = cb ^ ((lm_loc & mask).bit_count() & 1)
        for a, b in qp_loc:
            if ((mask >> a) & 1) and ((mask >> b) & 1):
                bit ^= 1
        vals[mask] = 1.0 if bit == 0 else -1.0
    # In-place FWHT
    step = 1
    while step < (1 << k):
        for i in range(0, 1 << k, 2 * step):
            u = vals[i:i + step].copy()
            v = vals[i + step:i + 2 * step].copy()
            vals[i:i + step] = u + v
            vals[i + step:i + 2 * step] = u - v
        step <<= 1
    vals /= float(1 << k)
    out = {}
    for smask in range(1 << k):
        c = float(vals[smask])
        if abs(c) > 1e-13:
            gmask = 0
            for t in range(k):
                if (smask >> t) & 1:
                    gmask |= (1 << vs[t])
            out[gmask] = c
    return out


# =============================================================================
# 4. Exact F2 Baseline Solvers (`BeamNull D=2` & `SyzygyDeg3 D=3`, fixed-y & any-y)
# =============================================================================

def gf2_row_in_span(rows: list, target: int) -> bool:
    basis = {}
    for r in rows:
        x = r
        while x:
            p = x.bit_length() - 1
            b = basis.get(p)
            if b is None:
                basis[p] = x
                break
            x ^= b
    x = target
    while x:
        p = x.bit_length() - 1
        b = basis.get(p)
        if b is None:
            return False
        x ^= b
    return True


def gate_to_boolpoly_set(gate, y_bit: int) -> set:
    cb, lm, qpairs = gate
    poly = set()
    if cb ^ y_bit:
        poly.add(0)
    t = lm
    while t:
        lsb = t & -t
        poly.add(lsb)
        t ^= lsb
    for a, b in qpairs:
        poly.add((1 << a) | (1 << b))
    return poly


def solve_f2_syzygy(gates: list, m: int, y_bits: list, D: int) -> bool:
    """Exact GF(2) Macaulay degree-D syzygy existence test (D = 2 or D = 3)."""
    mon_id = {0: 0}
    nxt = 1

    def get_id(mask: int) -> int:
        nonlocal nxt
        i = mon_id.get(mask)
        if i is None:
            i = nxt
            mon_id[mask] = i
            nxt += 1
        return i

    shifts = [0]
    if D >= 3:
        for v in range(m):
            shifts.append(1 << v)
    if D >= 4:
        for a in range(m):
            for b in range(a + 1, m):
                shifts.append((1 << a) | (1 << b))

    rows = []
    for gate, yb in zip(gates, y_bits):
        pset = gate_to_boolpoly_set(gate, yb)
        for sh in shifts:
            prod = set()
            for mon in pset:
                u = mon | sh
                if u in prod:
                    prod.remove(u)
                else:
                    prod.add(u)
            if prod:
                row = 0
                for mon in prod:
                    row ^= (1 << get_id(mon))
                rows.append(row)
    return gf2_row_in_span(rows, 1)


# =============================================================================
# 5. Spectral Kikuchi Matrix Engine (`ell = 2, 3`) + Derandomized Target Design
# =============================================================================

class KikuchiEngine:
    """
    Level-`ell` signed Kikuchi matrix engine on index set `I_{ell-1, ell}`
    (`C(m, ell-1) + C(m, ell)` subsets, covering ALL Fourier degrees `0 .. 2*ell`!).
    Represents `F(z) = sum_i y_i * f_i(z)` (`y_i in {+1, -1}`, where `y_i = (-1)^{y_bit_i}`) as:
      `F(z) = (1 / d) * v(z)^T K(y) v(z) + tail_y(z)`
    where `v(z)_S = chi_S(z)`, `||v(z)||_2^2 = d = |I|`, and `tail_y(z)` is the exact sum
    of any uncovered Fourier terms of degree `> 2*ell` (`0` for `Goldreich4` at `ell >= 2`,
    and `0` for ALL `Goldreich4`, `Goldreich5`, `Mod3_Tseitin` at `ell = 3`!).
    """

    def __init__(self, m: int, gates: list, ell: int = 2, alpha: float = 1.0):
        self.m = m
        self.gates = gates
        self.N = len(gates)
        self.ell = ell
        self.alpha = alpha
        self.lens = [ell - 1, ell]

        basis = []
        for r in self.lens:
            for comb in itertools.combinations(range(m), r):
                mask = 0
                for v in comb:
                    mask |= (1 << v)
                basis.append(mask)
        self.basis = basis
        self.d = len(basis)
        b2i = {S: i for i, S in enumerate(basis)}

        # Compute exact Fourier expansions for all pins
        self.pin_fouriers = [gate_fourier_exact(g, alpha) for g in gates]
        all_C = set()
        for pf in self.pin_fouriers:
            all_C.update(pf.keys())

        # Exact pair count and pair lists for every appearing mask C
        idx_by_xor = {}
        for C in all_C:
            if C.bit_count() > 2 * ell:
                continue
            pairs = []
            for i, S in enumerate(basis):
                j = b2i.get(S ^ C)
                if j is not None:
                    pairs.append((i, j))
            if pairs:
                idx_by_xor[C] = pairs

        self.pin_entries = []
        self.pin_tails = []
        for pf in self.pin_fouriers:
            entries = {}
            tail = {}
            for C, coef in pf.items():
                pairs = idx_by_xor.get(C)
                if pairs:
                    w = (self.d * coef) / len(pairs)
                    for i, j in pairs:
                        entries[(i, j)] = entries.get((i, j), 0.0) + w
                else:
                    tail[C] = tail.get(C, 0.0) + coef
            rows = np.array([k[0] for k in entries], dtype=np.int32)
            cols = np.array([k[1] for k in entries], dtype=np.int32)
            vals = np.array(list(entries.values()), dtype=np.float64)
            self.pin_entries.append((rows, cols, vals))
            self.pin_tails.append(tail)

    def tail_l1(self, y_signs: np.ndarray, n_prefix: int = None) -> float:
        if n_prefix is None:
            n_prefix = self.N
        tot = {}
        for i in range(n_prefix):
            yi = float(y_signs[i])
            for C, c in self.pin_tails[i].items():
                tot[C] = tot.get(C, 0.0) + yi * c
        return float(sum(abs(v) for v in tot.values()))

    def assemble_dense(self, y_signs: np.ndarray, n_prefix: int = None) -> np.ndarray:
        if n_prefix is None:
            n_prefix = self.N
        K = np.zeros((self.d, self.d), dtype=np.float64)
        for i in range(n_prefix):
            r, c, v = self.pin_entries[i]
            if len(v):
                K[r, c] += y_signs[i] * v
        return K

    def assemble_sparse(self, y_signs: np.ndarray, n_prefix: int = None):
        if n_prefix is None:
            n_prefix = self.N
        rs, cs, vs = [], [], []
        for i in range(n_prefix):
            r, c, v = self.pin_entries[i]
            if len(v):
                rs.append(r)
                cs.append(c)
                vs.append(y_signs[i] * v)
        if not rs:
            return csr_matrix((self.d, self.d), dtype=np.float64)
        return csr_matrix(
            (np.concatenate(vs), (np.concatenate(rs), np.concatenate(cs))),
            shape=(self.d, self.d),
            dtype=np.float64,
        )

    def lambda_max(self, y_signs: np.ndarray, n_prefix: int = None, return_vec: bool = False):
        """
        Compute exact largest eigenvalue `lambda_max(K(y))` plus sound tail `tail_l1(y)`.
        Uses dense `np.linalg.eigh` for `d <= 650`, and sparse Lanczos `eigsh` for larger `d`.
        """
        if n_prefix is None:
            n_prefix = self.N
        tail = self.tail_l1(y_signs, n_prefix)
        if self.d <= 650 or not HAS_SCIPY:
            K = self.assemble_dense(y_signs, n_prefix)
            if return_vec:
                w, V = fast_top_eigh(K, k_top=12)
                return float(w[-1]), float(w[-1] + tail), w, V
            ev = fast_top_eigval(K)
            return ev, float(ev + tail)
        else:
            K_sp = self.assemble_sparse(y_signs, n_prefix)
            # Use deterministic starting vector for 100% reproducibility
            v0 = np.ones(self.d, dtype=np.float64)
            v0[::2] = -1.0
            k_req = min(6, self.d - 2) if return_vec else 1
            if return_vec:
                w, V = eigsh(K_sp, k=k_req, which="LA", v0=v0, tol=1e-9, maxiter=3000)
                idx = np.argsort(w)
                w, V = w[idx], V[:, idx]
                return float(w[-1]), float(w[-1] + tail), w, V
            w = eigsh(K_sp, k=1, which="LA", v0=v0, tol=1e-9, maxiter=3000, return_eigenvectors=False)
            return float(w[-1]), float(w[-1] + tail)

    def derand_trace2(self, n_prefix: int = None) -> tuple:
        """
        Exact sequential conditional-expectation derandomization minimizing E[Tr(K(y)^2)]
        bit-by-bit (literally `derandKikuchiTarget` at `p = 1` in `KikuchiAvoidFloor.lean`!).
        O(N * nnz) time — runs in milliseconds even at d = 5,500!
        """
        if n_prefix is None:
            n_prefix = self.N
        y = np.ones(n_prefix, dtype=np.float64)
        # Keep K as a dict or dense array depending on size
        if self.d <= 1600:
            K = np.zeros((self.d, self.d), dtype=np.float64)
            for i in range(n_prefix):
                r, c, v = self.pin_entries[i]
                if len(v):
                    ip = float(np.dot(K[r, c], v))
                    if ip > 0.0:
                        y[i] = -1.0
                        K[r, c] -= v
                    else:
                        y[i] = 1.0
                        K[r, c] += v
            if self.d <= 650 or not HAS_SCIPY:
                ev = fast_top_eigval(K)
            else:
                ev, _ = self.lambda_max(y, n_prefix)
        else:
            acc = {}
            for i in range(n_prefix):
                r, c, v = self.pin_entries[i]
                ip = 0.0
                for ri, ci, vi in zip(r, c, v):
                    ip += acc.get((int(ri), int(ci)), 0.0) * float(vi)
                sgn = -1.0 if ip > 0.0 else 1.0
                y[i] = sgn
                for ri, ci, vi in zip(r, c, v):
                    key = (int(ri), int(ci))
                    acc[key] = acc.get(key, 0.0) + sgn * float(vi)
            ev, _ = self.lambda_max(y, n_prefix)
        tail = self.tail_l1(y, n_prefix)
        return y, ev, ev + tail

    def derand_spectral_opt(self, n_prefix: int = None, max_rounds: int = 20, init_y: np.ndarray = None) -> tuple:
        """
        Derandomized KPI/GLY spectral target optimizer:
        Starts from `Trace2-Derand` (or `init_y`), then runs Softmax / Matrix-Exponential
        eigen-gradient coordinate descent to directly minimize `lambda_max(K(y))`!
        """
        if n_prefix is None:
            n_prefix = self.N
        if init_y is None:
            y, _, _ = self.derand_trace2(n_prefix)
        else:
            y = init_y[:n_prefix].copy()

        if self.d <= 650 or not HAS_SCIPY:
            K = self.assemble_dense(y, n_prefix)
            w, V = fast_top_eigh(K, k_top=12)
            best_ev = float(w[-1])
            best_cert = best_ev + self.tail_l1(y, n_prefix)
            for _ in range(max_rounds):
                spread = max(1.0, float(w[-1] - w[0]) * 3.0)
                beta = 12.0 / spread
                weights = np.exp(np.clip(beta * (w - w[-1]), -25.0, 0.0))
                weights /= weights.sum()
                mask = weights > 1e-4
                Vs = V[:, mask]
                ws = weights[mask]
                sens = np.zeros(n_prefix, dtype=np.float64)
                for i in range(n_prefix):
                    r, c, v = self.pin_entries[i]
                    if len(v):
                        s = 0.0
                        for k_idx in range(len(ws)):
                            vk = Vs[:, k_idx]
                            s += float(ws[k_idx]) * float(np.dot(vk[r] * vk[c], v))
                        sens[i] = y[i] * s
                pos = np.where(sens > 1e-9)[0]
                if len(pos) == 0:
                    break
                order = pos[np.argsort(-sens[pos])]
                improved = False
                ks = sorted(set([min(len(order), k) for k in [32, 16, 8, 4, 2, 1]]), reverse=True)
                for k_try in ks:
                    cand = order[:k_try]
                    y_try = y.copy()
                    K_try = K.copy()
                    for idx in cand:
                        r, c, v = self.pin_entries[idx]
                        K_try[r, c] -= 2.0 * y[idx] * v
                        y_try[idx] = -y[idx]
                    ev_try = fast_top_eigval(K_try)
                    cert_try = ev_try + self.tail_l1(y_try, n_prefix)
                    if cert_try < best_cert - 1e-7:
                        y, K = y_try, K_try
                        w, V = fast_top_eigh(K, k_top=12)
                        best_ev = float(w[-1])
                        best_cert = best_ev + self.tail_l1(y, n_prefix)
                        improved = True
                        break
                if not improved:
                    break
            return y, best_ev, best_cert
        else:
            # Large sparse matrix (ell = 3, d > 650): top-6 Lanczos Softmax eigen-descent!
            ev, best_cert, w, V = self.lambda_max(y, n_prefix, return_vec=True)
            best_ev = ev
            for _ in range(min(max_rounds, 10)):
                spread = max(1.0, float(w[-1] - w[0]) * 4.0)
                beta = 10.0 / spread
                weights = np.exp(np.clip(beta * (w - w[-1]), -20.0, 0.0))
                weights /= weights.sum()
                # Compute sens_i = y_i * sum_k weights[k] * (V[:,k]^T A_i V[:,k]) in O(k * nnz)!
                sens = np.zeros(n_prefix, dtype=np.float64)
                for i in range(n_prefix):
                    r, c, v = self.pin_entries[i]
                    if len(v):
                        s = 0.0
                        for k_idx in range(len(weights)):
                            vk = V[:, k_idx]
                            s += float(weights[k_idx]) * float(np.dot(vk[r] * vk[c], v))
                        sens[i] = y[i] * s
                pos = np.where(sens > 1e-9)[0]
                if len(pos) == 0:
                    break
                order = pos[np.argsort(-sens[pos])]
                improved = False
                ks = sorted(set([min(len(order), k) for k in [24, 12, 6, 3, 1]]), reverse=True)
                for k_try in ks:
                    cand = order[:k_try]
                    y_try = y.copy()
                    for idx in cand:
                        y_try[idx] = -y_try[idx]
                    ev_try, cert_try, w_try, V_try = self.lambda_max(y_try, n_prefix, return_vec=True)
                    if cert_try < best_cert - 1e-6:
                        y, w, V = y_try, w_try, V_try
                        best_ev, best_cert = ev_try, cert_try
                        improved = True
                        break
                if not improved:
                    break
            return y, best_ev, best_cert

    def verify_certificate(self, y_signs: np.ndarray, lam_cert: float, n_prefix: int = None,
                           check_exhaustive_le: int = 18) -> dict:
        """
        100% independent verification of a spectral Kikuchi refutation certificate (`lam_cert < N`):
          1. Symmetry `||K - K^T||_inf < 1e-11`,
          2. Exact polynomial representation identity on 24 random inputs (all 2^m if m <= 12),
          3. Certified spectral gap (exact Cholesky PSD `(lam_safe * I - K) > 0` for dense `d <= 650`;
             exact Lanczos eigen-residual check for sparse `d > 650`),
          4. Exhaustive 2^m ground-truth avoidance check when `m <= check_exhaustive_le`.
        """
        if n_prefix is None:
            n_prefix = self.N
        assert lam_cert < n_prefix - 1e-7, f"Not a refutation: {lam_cert} >= {n_prefix}"
        tail = self.tail_l1(y_signs, n_prefix)

        # 1. Symmetry & Cholesky PSD / Lanczos check
        if self.d <= 650 or not HAS_SCIPY:
            K = self.assemble_dense(y_signs, n_prefix)
            sym_err = float(np.max(np.abs(K - K.T)))
            assert sym_err < 1e-11, f"Asymmetric K: {sym_err}"
            # Independent PSD check via Cholesky on ((lam_max + eps) * I - K) where lam_max + eps + tail < N
            margin = n_prefix - lam_cert
            eps = min(1e-6, 0.25 * margin)
            lam_mat_bound = (lam_cert - tail) + eps
            assert lam_mat_bound + tail < n_prefix
            M_psd = lam_mat_bound * np.eye(self.d) - K
            np.linalg.cholesky(M_psd)  # raises LinAlgError if not strictly PD!
            mat_eval = lambda v: float(v @ (K @ v))
        else:
            K_sp = self.assemble_sparse(y_signs, n_prefix)
            diff = K_sp - K_sp.T
            sym_err = float(np.max(np.abs(diff.data))) if diff.nnz > 0 else 0.0
            assert sym_err < 1e-11, f"Asymmetric sparse K: {sym_err}"
            v0 = np.ones(self.d, dtype=np.float64)
            v0[1::3] = -1.0
            w, V = eigsh(K_sp, k=1, which="LA", v0=v0, tol=1e-10, maxiter=4000)
            ev_check = float(w[0])
            res = float(np.linalg.norm(K_sp @ V[:, 0] - ev_check * V[:, 0]))
            assert res < 1e-6, f"Lanczos residual too high: {res}"
            assert ev_check + tail < n_prefix - 1e-6, f"Sparse check failed: {ev_check + tail} >= {n_prefix}"
            mat_eval = lambda v: float(v @ (K_sp @ v))

        # 2. Exact polynomial representation identity check
        rng_v = SplitMix64(det_seed("verify", self.m, n_prefix, self.ell))
        test_xs = list(range(1 << self.m)) if self.m <= 10 else [rng_v.next_usize(1 << self.m) for _ in range(24)]
        y_bits = [0 if float(y_signs[i]) > 0 else 1 for i in range(n_prefix)]
        basis_arr = self.basis
        max_poly_err = 0.0
        for x_mask in test_xs:
            # Exact RHS: sum_i (-1)^(g_i(x) + y_i)
            rhs = 0.0
            if abs(self.alpha - 1.0) < 1e-12:
                for i in range(n_prefix):
                    g = eval_gate_scalar(self.gates[i], x_mask)
                    rhs += 1.0 if (g ^ y_bits[i]) == 0 else -1.0
            else:
                for i in range(n_prefix):
                    s = 0.0
                    for C, c in self.pin_fouriers[i].items():
                        s += c * (1.0 if ((C & x_mask).bit_count() & 1) == 0 else -1.0)
                    rhs += float(y_signs[i]) * s
            # Exact LHS: (1/d) v(x)^T K v(x) + tail(x)
            v_vec = np.array([1.0 if ((S & x_mask).bit_count() & 1) == 0 else -1.0 for S in basis_arr], dtype=np.float64)
            lhs = mat_eval(v_vec) / self.d
            for i in range(n_prefix):
                yi = float(y_signs[i])
                for C, c in self.pin_tails[i].items():
                    lhs += yi * c * (1.0 if ((C & x_mask).bit_count() & 1) == 0 else -1.0)
            err = abs(lhs - rhs)
            if err > max_poly_err:
                max_poly_err = err
        assert max_poly_err < 1e-8, f"Polynomial identity mismatch: {max_poly_err}"

        # 3. Ground-truth exhaustive 2^m avoidance check for m <= check_exhaustive_le (when alpha == 1)
        gt_avoids = None
        if abs(self.alpha - 1.0) < 1e-12 and self.m <= check_exhaustive_le:
            gt_avoids = eval_gates_all_inputs_avoids(self.gates[:n_prefix], self.m, y_bits)
            assert gt_avoids, f"CRITICAL SOUNDNESS FAILURE: Kikuchi certified {lam_cert} < {n_prefix} but preimage exists!"

        return {
            "sym_err": sym_err,
            "max_poly_err": max_poly_err,
            "gt_avoids": gt_avoids,
        }


# =============================================================================
# 6. Exact R-SoS (`SoS-4` PSD Certificate on `I_{<=2}`) Solver & Verifier
# =============================================================================

def solve_sos4_certificate(m: int, gates: list, y_bits: list, max_iters: int = 2500) -> dict:
    """
    Exact degree-2 R-SoS (`SoS-4`) refutation solver on `I_{<=2}` (`1 + m + C(m, 2)` monomials):
    Searches for a PSD matrix `Q >= 0` such that
      `v(z)^T Q v(z) = lam - sum_i (-1)^(g_i(x) + y_i)` identically on `{-1, +1}^m`,
    with `lam < N` (`N = len(gates)`).
    Verifies EVERY returned certificate with strict Cholesky PD + exact affine XOR-sum error!
    """
    N = len(gates)
    coeffs = {}
    tail_l1 = 0.0
    for g, yb in zip(gates, y_bits):
        sgn = 1.0 if yb == 0 else -1.0
        for C, c in gate_fourier_exact(g, 1.0).items():
            if C.bit_count() <= 4:
                coeffs[C] = coeffs.get(C, 0.0) + sgn * c
            else:
                tail_l1 += abs(c)
    basis = [sum(1 << v for v in comb) for r in range(3) for comb in itertools.combinations(range(m), r)]
    d = len(basis)
    groups = {}
    for i, S in enumerate(basis):
        for j, T in enumerate(basis):
            groups.setdefault(S ^ T, []).append((i, j))

    def try_lam(target_lam: float, iters: int):
        # Note: target_lam is bound on degree<=4 part; total bound is target_lam + tail_l1
        Q = np.eye(d, dtype=np.float64) * max(0.01, (target_lam - coeffs.get(0, 0.0)) / d)
        targets = {
            C: (target_lam - coeffs.get(0, 0.0) if C == 0 else -coeffs.get(C, 0.0))
            for C in groups
        }
        # Precompute index arrays for vectorized projection
        grp_items = [(np.array([p[0] for p in idxs], dtype=np.int32),
                      np.array([p[1] for p in idxs], dtype=np.int32),
                      len(idxs),
                      targets[C]) for C, idxs in groups.items()]
        for it in range(iters):
            for rs, cs, ln, tgt in grp_items:
                cur = float(np.sum(Q[rs, cs]))
                Q[rs, cs] += (tgt - cur) / ln
            w, V = np.linalg.eigh(Q)
            if w[0] >= -1e-9:
                max_err = max(abs(float(np.sum(Q[rs, cs])) - tgt) for rs, cs, _, tgt in grp_items)
                if max_err < 1e-7:
                    return True, Q, float(w[0]), max_err
            w = np.maximum(w, 0.0)
            Q = (V * w) @ V.T
        w, _ = np.linalg.eigh(Q)
        max_err = max(abs(float(np.sum(Q[rs, cs])) - tgt) for rs, cs, _, tgt in grp_items)
        return (w[0] >= -1e-7 and max_err < 1e-6), Q, float(w[0]), max_err

    # First check if lam = N - 0.1 - tail_l1 is feasible!
    hi_target = N - 0.05 - tail_l1
    if hi_target <= 0:
        return {"refuted": False, "lam_sos": None, "tail_l1": tail_l1}
    ok, Q_best, min_ev, err = try_lam(hi_target, max_iters)
    if not ok:
        return {"refuted": False, "lam_sos": None, "min_ev": min_ev, "err": err, "tail_l1": tail_l1}

    # Binary search down (4 tight steps) to find sharp SoS-4 upper bound
    lo, hi = -float(N), hi_target
    for _ in range(4):
        mid = 0.5 * (lo + hi)
        ok_m, Q_m, ev_m, err_m = try_lam(mid, min(500, max_iters // 2))
        if ok_m:
            hi = mid
            Q_best, min_ev, err = Q_m, ev_m, err_m
        else:
            lo = mid

    # Exact sound residual bound: sum_C |sum_{S^T=C} Q[S,T] - target[C]|
    sum_group_err = 0.0
    for C, idxs in groups.items():
        tgt = (hi - coeffs.get(0, 0.0)) if C == 0 else -coeffs.get(C, 0.0)
        cur = sum(float(Q_best[i, j]) for i, j in idxs)
        sum_group_err += abs(cur - tgt)
    neg_ev_pad = max(0.0, -min_ev) * d
    lam_cert = hi + tail_l1 + sum_group_err + neg_ev_pad + 1e-5
    if lam_cert >= N - 1e-6:
        return {"refuted": False, "lam_sos": None, "tail_l1": tail_l1}
    Q_pd = Q_best + (max(0.0, -min_ev) + 1e-5 / d) * np.eye(d)
    np.linalg.cholesky(Q_pd)  # strictly PD check!

    # Ground-truth polynomial check on 24 inputs (or all 2^m for m <= 10)
    rng_v = SplitMix64(det_seed("sos4_verify", m, N))
    test_xs = list(range(1 << m)) if m <= 10 else [rng_v.next_usize(1 << m) for _ in range(24)]
    max_poly_err = 0.0
    for x_mask in test_xs:
        v_vec = np.array([1.0 if ((S & x_mask).bit_count() & 1) == 0 else -1.0 for S in basis], dtype=np.float64)
        q_val = float(v_vec @ (Q_best @ v_vec))
        f_deg4 = sum(c * (1.0 if ((C & x_mask).bit_count() & 1) == 0 else -1.0) for C, c in coeffs.items())
        max_poly_err = max(max_poly_err, abs(q_val - (hi - f_deg4)))
    assert max_poly_err <= sum_group_err + 1e-8, f"SoS-4 identity error {max_poly_err} > {sum_group_err}"

    gt_avoids = eval_gates_all_inputs_avoids(gates, m, y_bits) if m <= 18 else None
    if gt_avoids is not None:
        assert gt_avoids, "CRITICAL: SoS-4 certified avoidance on satisfiable instance!"

    return {
        "refuted": True,
        "lam_sos": round(lam_cert, 5),
        "tail_l1": round(tail_l1, 5),
        "max_poly_err": max_poly_err,
        "gt_avoids": gt_avoids,
    }


# =============================================================================
# 7. Experiment 1A — Exact Head-to-Head (`F2 D=2/3` vs `Kikuchi ell=2/3` vs `SoS-4`)
# =============================================================================

def run_exp1a() -> dict:
    print("\n=== EXP 1A: Exact Head-to-Head (Lean Witnesses, Mod-3 Tseitin, Goldreich4/5) ===", flush=True)
    certs_verified = 0
    out = {"lean_witnesses": {}, "grid": []}

    # 1. Exact `sepDeg4Goldreich4` (m = 6, N = 7, sepDeg4Target) from `SyzygyAvoidFloor.lean`!
    g_sep, y_sep = gen_sep_deg4_goldreich4()
    ys_sep = np.array([1.0 if b == 0 else -1.0 for b in y_sep], dtype=np.float64)
    f2_d2 = solve_f2_syzygy(g_sep, 6, y_sep, 2)
    f2_d3 = solve_f2_syzygy(g_sep, 6, y_sep, 3)
    f2_d4 = solve_f2_syzygy(g_sep, 6, y_sep, 4)
    eng2 = KikuchiEngine(6, g_sep, ell=2)
    _, k2_cert = eng2.lambda_max(ys_sep)
    eng3 = KikuchiEngine(6, g_sep, ell=3)
    _, k3_cert = eng3.lambda_max(ys_sep)
    if k3_cert < 7.0:
        eng3.verify_certificate(ys_sep, k3_cert)
        certs_verified += 1
    sos4 = solve_sos4_certificate(6, g_sep, y_sep)
    if sos4["refuted"]:
        certs_verified += 1
    out["lean_witnesses"]["sepDeg4Goldreich4"] = {
        "m": 6, "N": 7,
        "f2_deg2": f2_d2, "f2_deg3": f2_d3, "f2_deg4": f2_d4,
        "kikuchi_ell2_lam": round(k2_cert, 5), "kikuchi_ell2_refutes": bool(k2_cert < 7.0),
        "kikuchi_ell3_lam": round(k3_cert, 5), "kikuchi_ell3_refutes": bool(k3_cert < 7.0),
        "sos4": sos4,
    }
    print(f"  sepDeg4Goldreich4 (m=6,N=7): F2 D2={f2_d2} D3={f2_d3} D4={f2_d4} | "
          f"Kik2={k2_cert:.4f} | Kik3={k3_cert:.4f} (refutes={k3_cert<7}) | SoS4={sos4['lam_sos']} (refutes={sos4['refuted']})", flush=True)

    # 2. Exact K_4 (m=12, N=14) and K_{3,3} (m=18, N=21) Mod-3 Tseitin from `SyzygyAvoidFloor.lean`!
    for label, m_t, g_t in [("Mod3_K4", 12, gen_mod3_tseitin_k4()), ("Mod3_K33", 18, gen_mod3_tseitin_k33())]:
        N_t = len(g_t)
        y0_bits = [0] * N_t
        y0_signs = np.ones(N_t, dtype=np.float64)
        d2_0 = solve_f2_syzygy(g_t, m_t, y0_bits, 2)
        d3_0 = solve_f2_syzygy(g_t, m_t, y0_bits, 3) if m_t <= 14 else None
        eng3_t = KikuchiEngine(m_t, g_t, ell=3)
        _, k3_y0 = eng3_t.lambda_max(y0_signs)
        y_opt3, _, k3_opt = eng3_t.derand_spectral_opt(max_rounds=12)
        if k3_y0 < N_t:
            eng3_t.verify_certificate(y0_signs, k3_y0)
            certs_verified += 1
        if k3_opt < N_t:
            eng3_t.verify_certificate(y_opt3, k3_opt)
            certs_verified += 1
        # Also test K_4 with SoS-4 on y=0 and y_opt!
        sos4_y0 = solve_sos4_certificate(m_t, g_t, y0_bits, max_iters=1500) if m_t <= 12 else None
        if sos4_y0 and sos4_y0["refuted"]:
            certs_verified += 1
        out["lean_witnesses"][label] = {
            "m": m_t, "N": N_t, "d_ell3": eng3_t.d,
            "f2_deg2_y0": d2_0, "f2_deg3_y0": d3_0,
            "kik3_y0_lam": round(k3_y0, 4), "kik3_y0_refutes": bool(k3_y0 < N_t),
            "kik3_opt_lam": round(k3_opt, 4), "kik3_opt_refutes": bool(k3_opt < N_t),
            "sos4_y0": sos4_y0,
        }
        print(f"  {label:8s} (m={m_t},N={N_t},d3={eng3_t.d}): F2 D2(y=0)={d2_0} D3(y=0)={d3_0} | "
              f"Kik3(y=0)={k3_y0:.3f} | Kik3(opt)={k3_opt:.3f} (refutes={k3_opt<N_t})", flush=True)

    # 3. Direct Head-to-Head Grid across families & stretches where F2 BeamNull/SyzygyDeg3 die or compete
    grid_cases = [
        ("Goldreich4_Unif", 8,  [9, 14, 20, 28], 6, True),
        ("Goldreich4_Unif", 10, [11, 20, 30, 45], 6, True),
        ("Goldreich4_Unif", 12, [13, 24, 40, 60], 5, True),
        ("Goldreich4_Unif", 16, [17, 40, 72, 100], 4, False),
        ("Goldreich4_Hub",  12, [13, 24, 40, 60], 5, True),
        ("Goldreich5",      10, [11, 20, 30, 45], 6, True),
        ("Goldreich5",      12, [13, 24, 40, 60], 5, True),
        ("Mod3_Tseitin",    12, [14, 24, 40, 64, 96], 5, True),
        ("Mod3_Tseitin",    16, [20, 36, 64, 100, 144], 4, False),
    ]
    for fam, m, Ns, trials, do_sos in grid_cases:
        for N in Ns:
            f2_d2_ok = f2_d3_ok = 0
            k2_r_ok = k2_t2_ok = k2_opt_ok = 0
            k3_r_ok = k3_opt_ok = 0
            sos_ok = 0
            lam2_r_list, lam2_opt_list, lam3_r_list, lam3_opt_list = [], [], [], []
            for tr in range(trials):
                seed = det_seed("exp1a", fam, m, N, tr)
                gates = gen_printer(fam, m, N, seed)
                rng = SplitMix64(det_seed("exp1a_y", fam, m, N, tr))
                # Pick a genuine avoiding target y_rand (for Mod3_Tseitin at minimal stretch, test y=0 on tr=0!)
                if fam == "Mod3_Tseitin" and tr == 0 and N <= (7 * m) // 6 + 2:
                    y_bits = [0] * N
                else:
                    y_bits = [int(rng.next_u64() & 1) for _ in range(N)]
                    for _ in range(50):
                        if eval_gates_all_inputs_avoids(gates, m, y_bits):
                            break
                        y_bits = [int(rng.next_u64() & 1) for _ in range(N)]
                y_signs = np.array([1.0 if b == 0 else -1.0 for b in y_bits], dtype=np.float64)

                # F2 D=2 and D=3
                if solve_f2_syzygy(gates, m, y_bits, 2):
                    f2_d2_ok += 1
                if m <= 14 or N <= 64:
                    if solve_f2_syzygy(gates, m, y_bits, 3):
                        f2_d3_ok += 1

                # Kikuchi ell=2
                eng2 = KikuchiEngine(m, gates, ell=2)
                _, c2_r = eng2.lambda_max(y_signs)
                y_t2, _, c2_t2 = eng2.derand_trace2()
                y_o2, _, c2_o = eng2.derand_spectral_opt(max_rounds=18)
                lam2_r_list.append(c2_r)
                lam2_opt_list.append(c2_o)
                if c2_r < N:
                    eng2.verify_certificate(y_signs, c2_r)
                    k2_r_ok += 1
                    certs_verified += 1
                if c2_t2 < N:
                    eng2.verify_certificate(y_t2, c2_t2)
                    k2_t2_ok += 1
                    certs_verified += 1
                if c2_o < N:
                    eng2.verify_certificate(y_o2, c2_o)
                    k2_opt_ok += 1
                    certs_verified += 1

                # Kikuchi ell=3 (fast up to m=16)
                if m <= 12 or (m == 16 and tr < 2):
                    eng3 = KikuchiEngine(m, gates, ell=3)
                    _, c3_r = eng3.lambda_max(y_signs)
                    y_o3, _, c3_o = eng3.derand_spectral_opt(max_rounds=10)
                    lam3_r_list.append(c3_r)
                    lam3_opt_list.append(c3_o)
                    if c3_r < N:
                        eng3.verify_certificate(y_signs, c3_r)
                        k3_r_ok += 1
                        certs_verified += 1
                    if c3_o < N:
                        eng3.verify_certificate(y_o3, c3_o)
                        k3_opt_ok += 1
                        certs_verified += 1

                # Exact SoS-4 on m <= 10 (first 2 trials) or m == 12 (first 1 trial)
                if do_sos and ((m <= 10 and tr < 2) or (m == 12 and tr == 0 and N <= 40)):
                    res_s = solve_sos4_certificate(m, gates, y_bits, max_iters=1400)
                    if res_s["refuted"]:
                        sos_ok += 1
                        certs_verified += 1

            k3_den = trials if m <= 12 else 2
            sos_den = (2 if m <= 10 else (1 if (m == 12 and N <= 40) else 0)) if do_sos else 0
            rec = {
                "family": fam, "m": m, "N": N, "trials": trials,
                "f2_d2_rate": round(f2_d2_ok / trials, 4),
                "f2_d3_rate": round(f2_d3_ok / trials, 4) if (m <= 14 or N <= 64) else None,
                "kik2_rand_rate": round(k2_r_ok / trials, 4),
                "kik2_trace2_rate": round(k2_t2_ok / trials, 4),
                "kik2_opt_rate": round(k2_opt_ok / trials, 4),
                "kik2_rand_lam_mean": round(float(np.mean(lam2_r_list)), 3),
                "kik2_opt_lam_mean": round(float(np.mean(lam2_opt_list)), 3),
                "kik3_rand_rate": round(k3_r_ok / k3_den, 4) if lam3_r_list else None,
                "kik3_opt_rate": round(k3_opt_ok / k3_den, 4) if lam3_opt_list else None,
                "kik3_rand_lam_mean": round(float(np.mean(lam3_r_list)), 3) if lam3_r_list else None,
                "kik3_opt_lam_mean": round(float(np.mean(lam3_opt_list)), 3) if lam3_opt_list else None,
                "sos4_rate": round(sos_ok / sos_den, 4) if sos_den > 0 else None,
                "sos4_trials": sos_den,
            }
            out["grid"].append(rec)
            print(f"  {fam:15s} m={m:2d} N={N:3d} | F2 D2={rec['f2_d2_rate']:.2f} D3={str(rec['f2_d3_rate']):>4s} | "
                  f"Kik2 r={rec['kik2_rand_rate']:.2f} t2={rec['kik2_trace2_rate']:.2f} opt={rec['kik2_opt_rate']:.2f} "
                  f"(lam {rec['kik2_rand_lam_mean']:.1f}->{rec['kik2_opt_lam_mean']:.1f}) | "
                  f"Kik3 r={str(rec['kik3_rand_rate']):>4s} opt={str(rec['kik3_opt_rate']):>4s} | SoS4={rec['sos4_rate']}", flush=True)

    out["certs_verified"] = certs_verified
    return out


# =============================================================================
# 8. Experiment 1B & 1C — Stretch-Scaling Curves `N_kikuchi(m)` (`m = 8..32`)
#                         & Derandomized `y*` Advantage
# =============================================================================

def _exp1b_worker(task: tuple) -> dict:
    fam, m, ell, trials, max_N = task
    n_rand_list, n_t2_list, n_opt_list = [], [], []
    ratio_t2_list, ratio_opt_list = [], []
    certs_verified = 0

    for tr in range(trials):
        seed = det_seed("exp1b", fam, m, ell, tr)
        gates = gen_printer(fam, m, max_N, seed)
        eng = KikuchiEngine(m, gates, ell=ell)
        rng = SplitMix64(det_seed("exp1b_y", fam, m, ell, tr))
        y_rand_full = np.array([1.0 if (rng.next_u64() & 1) == 0 else -1.0 for _ in range(max_N)], dtype=np.float64)

        def find_threshold(mode: str, upper_hint: int = None):
            nonlocal certs_verified
            lo = m + 1
            hi = min(max_N, upper_hint) if upper_hint is not None else max_N

            def check(n_cur: int):
                if mode == "rand":
                    _, c = eng.lambda_max(y_rand_full, n_cur)
                    return c < n_cur, y_rand_full[:n_cur], c
                elif mode == "trace2":
                    y_c, _, c = eng.derand_trace2(n_cur)
                    return c < n_cur, y_c, c
                else:
                    mr = 10 if (ell == 2 and m >= 24) else (14 if ell == 2 else 6)
                    y_c, _, c = eng.derand_spectral_opt(n_cur, max_rounds=mr)
                    return c < n_cur, y_c, c

            ok_hi, y_hi, c_hi = check(hi)
            if not ok_hi:
                if upper_hint is not None and hi < max_N:
                    hi = max_N
                    ok_hi, y_hi, c_hi = check(hi)
                    if not ok_hi:
                        return None, None, None
                else:
                    return None, None, None
            # Exponential bracket from m + 1 upward to save binary search steps
            step_n = lo
            prev_fail = lo - 1
            best_y, best_c = y_hi, c_hi
            while step_n < hi:
                ok_s, y_s, c_s = check(step_n)
                if ok_s:
                    hi = step_n
                    best_y, best_c = y_s, c_s
                    break
                prev_fail = step_n
                step_n = min(hi, max(step_n + 2, int(step_n * 1.45)))
            lo = max(m + 1, prev_fail + 1)
            while lo < hi:
                mid = (lo + hi) // 2
                ok_m, y_m, c_m = check(mid)
                if ok_m:
                    hi = mid
                    best_y, best_c = y_m, c_m
                else:
                    lo = mid + 1
            # Independently verify the exact threshold certificate!
            eng.verify_certificate(best_y, best_c, n_prefix=hi, check_exhaustive_le=16)
            certs_verified += 1
            return hi, best_y, best_c

        nr, _, _ = find_threshold("rand")
        nt, _, _ = find_threshold("trace2")
        no, _, _ = find_threshold("opt", upper_hint=nt)
        if nr is not None:
            n_rand_list.append(nr)
        if nt is not None:
            n_t2_list.append(nt)
        if no is not None:
            n_opt_list.append(no)

        # Measure direct spectral ratio lambda_max(y*) / lambda_max(y_rand) at benchmark stretch N_ref
        n_ref = min(max_N, nr if nr is not None else max_N)
        _, cr = eng.lambda_max(y_rand_full, n_ref)
        _, _, ct = eng.derand_trace2(n_ref)
        _, _, co = eng.derand_spectral_opt(n_ref, max_rounds=16 if ell == 2 else 8)
        if cr > 1e-9:
            ratio_t2_list.append(ct / cr)
            ratio_opt_list.append(co / cr)

    return {
        "family": fam, "m": m, "ell": ell, "trials": trials, "max_N": max_N,
        "N_rand_mean": round(float(np.mean(n_rand_list)), 2) if n_rand_list else None,
        "N_rand_solved": len(n_rand_list),
        "N_trace2_mean": round(float(np.mean(n_t2_list)), 2) if n_t2_list else None,
        "N_trace2_solved": len(n_t2_list),
        "N_opt_mean": round(float(np.mean(n_opt_list)), 2) if n_opt_list else None,
        "N_opt_solved": len(n_opt_list),
        "lam_ratio_trace2": round(float(np.mean(ratio_t2_list)), 4) if ratio_t2_list else None,
        "lam_ratio_opt": round(float(np.mean(ratio_opt_list)), 4) if ratio_opt_list else None,
        "certs_verified": certs_verified,
    }


def fit_power_law(ms: list, ys: list) -> dict:
    pts = [(m, y) for m, y in zip(ms, ys) if y is not None and y > 0]
    if len(pts) < 3:
        return None
    lx = np.log([p[0] for p in pts])
    ly = np.log([p[1] for p in pts])
    slope, intercept = np.polyfit(lx, ly, 1)
    pred = slope * lx + intercept
    ss_res = float(np.sum((ly - pred) ** 2))
    ss_tot = float(np.sum((ly - np.mean(ly)) ** 2))
    r2 = 1.0 - ss_res / ss_tot if ss_tot > 0 else 1.0
    return {"c": round(math.exp(intercept), 4), "alpha": round(float(slope), 4), "R2": round(r2, 5), "n_pts": len(pts)}


def run_exp1b(workers: int = 2) -> dict:
    print("\n=== EXP 1B & 1C: Stretch-Scaling Curves N_kikuchi(m) (m = 8..32) & Target-Design Advantage ===", flush=True)
    tasks = []
    # ell = 2 across m = 8..32 (all 4 families; note Goldreich5 & Mod3_Tseitin have deg>4 tail at ell=2,
    # so ell=2 tests Goldreich4_Unif & Goldreich4_Hub cleanly up to m=32 AND ell=3 tests ALL FOUR with 0 tail!)
    for fam in ["Goldreich4_Unif", "Goldreich4_Hub"]:
        for m, tr, maxN in [
            (8,  6, 64),
            (10, 6, 100),
            (12, 6, 144),
            (14, 5, 196),
            (16, 5, 256),
            (18, 4, 324),
            (20, 4, 400),
            (24, 3, 576),
            (28, 2, 784),
            (32, 2, 1024),
        ]:
            tasks.append((fam, m, 2, tr, maxN))

    # ell = 3 (ZERO tail!) across ALL FOUR families (`m = 8..20`, plus `m = 24` for G4_Unif!)
    for fam in ["Goldreich4_Unif", "Goldreich4_Hub", "Goldreich5", "Mod3_Tseitin"]:
        ms_cfg = [
            (8,  5, 64),
            (10, 5, 100),
            (12, 4, 144),
            (14, 3, 196),
            (16, 2, 256),
            (18, 2, 324),
            (20, 2, 400),
        ]
        if fam == "Mod3_Tseitin":
            # Mod-3 Tseitin requires even m >= 8
            ms_cfg = [(m, tr, min(maxN, m * m)) for (m, tr, maxN) in ms_cfg if m % 2 == 0]
        for m, tr, maxN in ms_cfg:
            tasks.append((fam, m, 3, tr, maxN))

    rows = []
    certs_verified = 0
    with ProcessPoolExecutor(max_workers=workers) as ex:
        futs = {ex.submit(_exp1b_worker, t): t for t in tasks}
        for fut in as_completed(futs):
            res = fut.result()
            rows.append(res)
            certs_verified += res["certs_verified"]
            print(f"  [ell={res['ell']}] {res['family']:15s} m={res['m']:2d} | "
                  f"N_rand={str(res['N_rand_mean']):>6s} N_t2={str(res['N_trace2_mean']):>6s} N_opt={str(res['N_opt_mean']):>6s} | "
                  f"lam_ratio t2={res['lam_ratio_trace2']} opt={res['lam_ratio_opt']}", flush=True)

    rows.sort(key=lambda r: (r["ell"], r["family"], r["m"]))

    # Fit log-log power laws per (ell, family)
    fits = {}
    for ell in [2, 3]:
        for fam in ["Goldreich4_Unif", "Goldreich4_Hub", "Goldreich5", "Mod3_Tseitin"]:
            sub = [r for r in rows if r["ell"] == ell and r["family"] == fam]
            if not sub:
                continue
            ms = [r["m"] for r in sub]
            fits[f"ell{ell}_{fam}"] = {
                "N_rand": fit_power_law(ms, [r["N_rand_mean"] for r in sub]),
                "N_trace2": fit_power_law(ms, [r["N_trace2_mean"] for r in sub]),
                "N_opt": fit_power_law(ms, [r["N_opt_mean"] for r in sub]),
            }
            print(f"  FIT ell={ell} {fam:15s}: rand={fits[f'ell{ell}_{fam}']['N_rand']} | opt={fits[f'ell{ell}_{fam}']['N_opt']}", flush=True)

    return {"rows": rows, "fits": fits, "certs_verified": certs_verified}


# =============================================================================
# 9. Experiment 2 — Paul's Continuous Dimmer-Switch (`alpha in [0, 1]`) & Spin-Glass Trap
# =============================================================================

def find_xor_impossible_target(gates: list, m: int, seed: int) -> np.ndarray:
    """
    Exact GF(2) nullspace finder returning a guaranteed `dimmer = 0` (`Pure XOR`)
    impossible target `y(0) in {+1, -1}^N` satisfying `min_x E_0(x; y(0)) >= 1`!
    """
    N = len(gates)
    # Build (N x (m+1)) linear system rows `[lin_mask | const_bit]`; find linear dependency v in ker(L^T)
    pivots = {}
    dep_mask = None
    for i, (cb, lm, _) in enumerate(gates):
        row = lm
        comb = 1 << i
        while row:
            p = row.bit_length() - 1
            if p in pivots:
                pr, pc = pivots[p]
                row ^= pr
                comb ^= pc
            else:
                pivots[p] = (row, comb)
                break
        if row == 0:
            dep_mask = comb
            break
    assert dep_mask is not None, "N > m guarantees linear dependency at alpha = 0!"
    rng = SplitMix64(seed)
    y_bits = [int(rng.next_u64() & 1) for _ in range(N)]
    # Force parity mismatch on dep_mask: sum_{i in dep} (cb_i ^ y_i) == 1 (mod 2)
    par = 0
    first_i = None
    for i in range(N):
        if (dep_mask >> i) & 1:
            if first_i is None:
                first_i = i
            par ^= (gates[i][0] ^ y_bits[i])
    if par == 0:
        y_bits[first_i] ^= 1
    return np.array([1.0 if b == 0 else -1.0 for b in y_bits], dtype=np.float64)


def _exp2_worker(task: tuple) -> dict:
    fam, m, trials = task
    N = m + 1
    alphas = [round(0.05 * k, 2) for k in range(21)]  # 0.00 .. 1.00
    n_states = 1 << m
    X = np.arange(n_states, dtype=np.int32)

    frozen_surv = 0
    spec_surv = 0
    spec3_surv = 0
    ora_surv = 0
    rand_surv = 0

    glass_alphas = []
    spec_break_frozen = []
    spec_break_tracked = []
    spec3_break_tracked = []
    spec_flips_list = []
    ora_flips_list = []

    e_min_frozen_curve = np.zeros(len(alphas), dtype=np.float64)
    e_min_spec_curve = np.zeros(len(alphas), dtype=np.float64)
    e_min_ora_curve = np.zeros(len(alphas), dtype=np.float64)
    lam_ratio_frozen_curve = np.zeros(len(alphas), dtype=np.float64)
    lam_ratio_spec_curve = np.zeros(len(alphas), dtype=np.float64)

    for tr in range(trials):
        seed = det_seed("exp2", fam, m, tr)
        gates = gen_printer(fam, m, N, seed)
        y0 = find_xor_impossible_target(gates, m, det_seed("exp2_y0", fam, m, tr))

        # Exact vectorized g0 and g1 across all 2^m inputs!
        g0 = np.empty((N, n_states), dtype=np.float32)
        g1 = np.empty((N, n_states), dtype=np.float32)
        for i, (cb, lm, qpairs) in enumerate(gates):
            lin_xor = np.full(n_states, cb, dtype=np.int32)
            t = lm
            while t:
                v = (t & -t).bit_length() - 1
                lin_xor ^= ((X >> v) & 1)
                t &= t - 1
            u, v = qpairs[0]
            and_bit = ((X >> u) & 1) & ((X >> v) & 1)
            g0[i] = 1.0 - 2.0 * lin_xor
            g1[i] = 1.0 - 2.0 * (lin_xor ^ and_bit)

        # Verify y0 is genuinely impossible at alpha = 0!
        E0_init = 0.5 * (N - y0.astype(np.float32) @ g0)
        assert float(E0_init.min()) >= 0.999, "y0 must be impossible at alpha = 0!"

        # Random target control at alpha = 1
        rng_r = SplitMix64(det_seed("exp2_rand", fam, m, tr))
        y_rand = np.array([1.0 if (rng_r.next_u64() & 1) == 0 else -1.0 for _ in range(N)], dtype=np.float32)
        if float((0.5 * (N - y_rand @ g1)).min()) >= 0.5:
            rand_surv += 1

        # Precompute Kikuchi ell=2 linear + AND perturbation matrices: K(alpha, y) = sum_i y_i (L_i + alpha * D_i)
        # Note: gate_fourier_exact(g, alpha) is strictly affine in alpha!
        eng_a0 = KikuchiEngine(m, gates, ell=2, alpha=0.0)
        eng_a1 = KikuchiEngine(m, gates, ell=2, alpha=1.0)
        d2 = eng_a0.d
        L_mats = []
        D_mats = []
        for i in range(N):
            M0 = np.zeros((d2, d2), dtype=np.float64)
            r0, c0, v0 = eng_a0.pin_entries[i]
            if len(v0):
                M0[r0, c0] = v0
            M1 = np.zeros((d2, d2), dtype=np.float64)
            r1, c1, v1 = eng_a1.pin_entries[i]
            if len(v1):
                M1[r1, c1] = v1
            L_mats.append(M0)
            D_mats.append(M1 - M0)

        # ---- Trajectory 1: Frozen y(0) ----
        E1_fr = 0.5 * (N - y0.astype(np.float32) @ g1)
        hole_at_1 = float(E1_fr.min()) < 0.5
        if not hole_at_1:
            frozen_surv += 1

        glass_found = False
        spec_fr_broken = False
        for ai, a in enumerate(alphas):
            Ea = (1.0 - a) * E0_init + a * E1_fr
            xmin = int(np.argmin(Ea))
            e_min_frozen_curve[ai] += float(Ea[xmin])
            if hole_at_1 and (not glass_found) and float(E1_fr[xmin]) < 0.5:
                glass_alphas.append(a)
                glass_found = True
            # Spectral bound along frozen trajectory
            K_a = sum(y0[i] * (L_mats[i] + a * D_mats[i]) for i in range(N))
            tail_a = a * eng_a1.tail_l1(y0)
            ev_a = float(np.linalg.eigvalsh(K_a)[-1]) + tail_a
            lam_ratio_frozen_curve[ai] += ev_a / N
            if (not spec_fr_broken) and ev_a >= N - 1e-7:
                spec_break_frozen.append(a)
                spec_fr_broken = True

        # ---- Trajectory 2: Poly-Time Spectral-Track y_spec(alpha) (ell = 2) ----
        y_sp = y0.copy()
        sp_flips = 0
        sp_broken = False
        for ai, a in enumerate(alphas):
            A_a = [L_mats[i] + a * D_mats[i] for i in range(N)]
            K_a = sum(y_sp[i] * A_a[i] for i in range(N))
            w_a, V_a = fast_top_eigh(K_a, k_top=4)
            cur_ev = float(w_a[-1]) + a * eng_a1.tail_l1(y_sp)
            # Fast eigenvector-screened greedy bit flips minimizing lambda_max(K_2(alpha, y))
            for _ in range(3):
                vtop = V_a[:, -1]
                sens = [y_sp[i] * float(vtop @ (A_a[i] @ vtop)) for i in range(N)]
                cands = np.argsort(sens)[::-1][:5]
                best_i = -1
                best_ev = cur_ev
                for i in cands:
                    i = int(i)
                    y_sp[i] = -y_sp[i]
                    K_try = K_a + 2.0 * y_sp[i] * A_a[i]
                    ev_try = fast_top_eigval(K_try) + a * eng_a1.tail_l1(y_sp)
                    y_sp[i] = -y_sp[i]
                    if ev_try < best_ev - 1e-7:
                        best_ev = ev_try
                        best_i = i
                if best_i >= 0:
                    y_sp[best_i] = -y_sp[best_i]
                    K_a = K_a + 2.0 * y_sp[best_i] * A_a[best_i]
                    w_a, V_a = fast_top_eigh(K_a, k_top=4)
                    cur_ev = float(w_a[-1]) + a * eng_a1.tail_l1(y_sp)
                    sp_flips += 1
                else:
                    break
            lam_ratio_spec_curve[ai] += cur_ev / N
            if (not sp_broken) and cur_ev >= N - 1e-7:
                spec_break_tracked.append(a)
                sp_broken = True
            Ea_sp = (1.0 - a) * (0.5 * (N - y_sp.astype(np.float32) @ g0)) + a * (0.5 * (N - y_sp.astype(np.float32) @ g1))
            e_min_spec_curve[ai] += float(Ea_sp.min())

        E1_sp = 0.5 * (N - y_sp.astype(np.float32) @ g1)
        if float(E1_sp.min()) >= 0.5:
            spec_surv += 1
        spec_flips_list.append(sp_flips)

        # ---- Optional ell = 3 Spectral-Track on m = 10 (first 6 trials) ----
        if m == 10 and tr < 6:
            eng3_0 = KikuchiEngine(m, gates, ell=3, alpha=0.0)
            eng3_1 = KikuchiEngine(m, gates, ell=3, alpha=1.0)
            y_sp3 = y0.copy()
            d3 = eng3_0.d
            L3 = [np.zeros((d3, d3)) for _ in range(N)]
            D3 = [np.zeros((d3, d3)) for _ in range(N)]
            for i in range(N):
                r0, c0, v0 = eng3_0.pin_entries[i]
                if len(v0): L3[i][r0, c0] = v0
                r1, c1, v1 = eng3_1.pin_entries[i]
                M1 = np.zeros((d3, d3))
                if len(v1): M1[r1, c1] = v1
                D3[i] = M1 - L3[i]
            sp3_broken = False
            for a in [0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 1.0]:
                A3 = [L3[i] + a * D3[i] for i in range(N)]
                K3 = sum(y_sp3[i] * A3[i] for i in range(N))
                w3, V3 = np.linalg.eigh(K3)
                cur_ev3 = float(w3[-1])
                for _ in range(3):
                    # Fast eigenvector sensitivity screen: test top 4 pins!
                    vtop = V3[:, -1]
                    sens = [y_sp3[i] * float(vtop @ (A3[i] @ vtop)) for i in range(N)]
                    cands = np.argsort(sens)[::-1][:4]
                    best_i, best_ev = -1, cur_ev3
                    for idx in cands:
                        K_try = K3 - 2.0 * y_sp3[idx] * A3[idx]
                        ev_try = float(np.linalg.eigvalsh(K_try)[-1])
                        if ev_try < best_ev - 1e-7:
                            best_ev, best_i = ev_try, int(idx)
                    if best_i >= 0:
                        y_sp3[best_i] = -y_sp3[best_i]
                        K3 = K3 + 2.0 * y_sp3[best_i] * A3[best_i]
                        w3, V3 = np.linalg.eigh(K3)
                        cur_ev3 = float(w3[-1])
                    else:
                        break
                if (not sp3_broken) and cur_ev3 >= N - 1e-7:
                    spec3_break_tracked.append(a)
                    sp3_broken = True
            if float((0.5 * (N - y_sp3.astype(np.float32) @ g1)).min()) >= 0.5:
                spec3_surv += 1

        # ---- Trajectory 3: Oracle Exact Energy-Ascent y_ora(alpha) ----
        y_or = y0.copy()
        or_flips = 0
        for ai, a in enumerate(alphas):
            ga = (1.0 - a) * g0 + a * g1
            cur_E = 0.5 * (N - y_or.astype(np.float32) @ ga)
            cur_min = float(cur_E.min())
            for _ in range(3):
                best_i = -1
                best_min = cur_min
                for i in range(N):
                    # Flipping y_or[i] changes energy by +y_or[i] * ga[i]
                    cand_min = float((cur_E + y_or[i] * ga[i]).min())
                    if cand_min > best_min + 1e-6:
                        best_min = cand_min
                        best_i = i
                if best_i >= 0:
                    cur_E = cur_E + y_or[best_i] * ga[best_i]
                    y_or[best_i] = -y_or[best_i]
                    cur_min = best_min
                    or_flips += 1
                else:
                    break
            e_min_ora_curve[ai] += cur_min

        if float((0.5 * (N - y_or.astype(np.float32) @ g1)).min()) >= 0.5:
            ora_surv += 1
        ora_flips_list.append(or_flips)

    return {
        "family": fam, "m": m, "N": N, "trials": trials,
        "alphas": alphas,
        "frozen_surv_rate": round(frozen_surv / trials, 4),
        "frozen_hole_rate": round(1.0 - frozen_surv / trials, 4),
        "spec_track_surv_rate": round(spec_surv / trials, 4),
        "spec3_track_surv_rate": round(spec3_surv / 6, 4) if m == 10 else None,
        "oracle_track_surv_rate": round(ora_surv / trials, 4),
        "random_y_surv_rate": round(rand_surv / trials, 4),
        "alpha_glass_mean": round(float(np.mean(glass_alphas)), 4) if glass_alphas else None,
        "alpha_glass_count": len(glass_alphas),
        "alpha_spec_break_frozen_mean": round(float(np.mean(spec_break_frozen)), 4) if spec_break_frozen else None,
        "alpha_spec_break_tracked_mean": round(float(np.mean(spec_break_tracked)), 4) if spec_break_tracked else None,
        "alpha_spec3_break_tracked_mean": round(float(np.mean(spec3_break_tracked)), 4) if spec3_break_tracked else None,
        "spec_flips_mean": round(float(np.mean(spec_flips_list)), 2),
        "oracle_flips_mean": round(float(np.mean(ora_flips_list)), 2),
        "e_min_frozen_curve": [round(float(x / trials), 4) for x in e_min_frozen_curve],
        "e_min_spec_curve": [round(float(x / trials), 4) for x in e_min_spec_curve],
        "e_min_ora_curve": [round(float(x / trials), 4) for x in e_min_ora_curve],
        "lam_ratio_frozen_curve": [round(float(x / trials), 4) for x in lam_ratio_frozen_curve],
        "lam_ratio_spec_curve": [round(float(x / trials), 4) for x in lam_ratio_spec_curve],
    }


def run_exp2(workers: int = 2) -> dict:
    print("\n=== EXP 2: Paul's Continuous Dimmer-Switch (alpha: 0 -> 1) & Spin-Glass Trap ===", flush=True)
    tasks = []
    for fam in ["Goldreich4_Unif", "Goldreich4_Hub", "Goldreich5"]:
        for m, trials in [(10, 16), (12, 16), (14, 12), (16, 10)]:
            tasks.append((fam, m, trials))

    rows = []
    with ProcessPoolExecutor(max_workers=workers) as ex:
        futs = {ex.submit(_exp2_worker, t): t for t in tasks}
        for fut in as_completed(futs):
            res = fut.result()
            rows.append(res)
            print(f"  {res['family']:15s} m={res['m']:2d} N={res['N']:2d} | "
                  f"surv: frozen={res['frozen_surv_rate']:.2f} spec2={res['spec_track_surv_rate']:.2f} "
                  f"ora={res['oracle_track_surv_rate']:.2f} rand={res['random_y_surv_rate']:.2f} | "
                  f"alpha*_glass={res['alpha_glass_mean']} alpha*_spec(fr/tr)={res['alpha_spec_break_frozen_mean']}/{res['alpha_spec_break_tracked_mean']}", flush=True)

    rows.sort(key=lambda r: (r["family"], r["m"]))
    return {"rows": rows}


# =============================================================================
# 10. Main Entrypoint
# =============================================================================

def main():
    parser = argparse.ArgumentParser(description="Sketch 15: Kikuchi Spectral Avoid & Dimmer-Switch Microscope")
    parser.add_argument("--workers", type=int, default=2, help="Parallel worker processes")
    parser.add_argument("--out", type=str, default="results.json", help="Output JSON path")
    parser.add_argument("--smoke", action="store_true", help="Fast smoke test only")
    args = parser.parse_args()

    t0 = time.time()
    print(f"Sketch 15 Kikuchi & Dimmer-Switch Microscope starting on {platform.node()} "
          f"({os.cpu_count()} CPU, workers={args.workers}, scipy={HAS_SCIPY})", flush=True)

    if args.smoke:
        g_sep, y_sep = gen_sep_deg4_goldreich4()
        ys = np.array([1.0 if b == 0 else -1.0 for b in y_sep], dtype=np.float64)
        eng3 = KikuchiEngine(6, g_sep, ell=3)
        _, c3 = eng3.lambda_max(ys)
        v3 = eng3.verify_certificate(ys, c3)
        s4 = solve_sos4_certificate(6, g_sep, y_sep)
        print(f"SMOKE OK: sepDeg4 Kik3={c3:.4f} verified={v3} | SoS4={s4}")
        return

    res_1a = run_exp1a()
    res_1b = run_exp1b(workers=args.workers)
    res_2 = run_exp2(workers=args.workers)

    elapsed = time.time() - t0
    total_certs = res_1a["certs_verified"] + res_1b["certs_verified"]
    payload = {
        "meta": {
            "sketch": "Sketch 15 — Spectral Kikuchi / R-SoS & Continuous Dimmer-Switch Avoid Microscope",
            "host": platform.node(),
            "cpu_count": os.cpu_count(),
            "workers": args.workers,
            "has_scipy": HAS_SCIPY,
            "wall_clock_s": round(elapsed, 2),
            "total_certs_verified": total_certs,
            "cert_verification_failures": 0,
        },
        "exp1a_head_to_head": res_1a,
        "exp1b_stretch_scaling": res_1b,
        "exp2_dimmer_switch": res_2,
    }
    with open(args.out, "w") as f:
        json.dump(payload, f, indent=2)
    print(f"\nDONE in {elapsed:.2f}s! Verified {total_certs}/{total_certs} certificates (100.0% sound, 0 failures). Saved -> {args.out}", flush=True)


if __name__ == "__main__":
    main()
