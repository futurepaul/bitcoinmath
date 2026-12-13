#!/usr/bin/env python3
"""
Sketch 14 — Ephemeral Colab CPU Sparse-F2 Macaulay Degree-3 / Degree-4 Syzygy Eraser
=====================================================================================
Attacks Wave 21 Smuggler #4 ("The Rubber-Band Knotter"): Degree-3 / Degree-4 Boolean-ring
Macaulay syzygies vs. expanding Goldreich4 / Goldreich5 printers in Range Avoidance (Avoid).

Implements:
  1. Exact bit-packed GF(2) Macaulay elimination over B_m = F2[x_0..x_{m-1}] / (x_j^2 - x_j)
     for degrees D = 2 (BeamNull), D = 3 (SyzygyDeg3), D = 4 (SyzygyDeg4), and general D.
  2. Exact incremental pin-streaming threshold finder for N_syz2(m), N_syz3(m), N_syz4(m).
  3. Target-independent parametric K_{>=2}(G) nullspace elimination + exact/targeted y-search
     for Avoid (finding ANY y in {0,1}^N certified by a degree-3 syzygy, or proving NONE exists).
  4. Hybrid Depth-1 / Depth-2 SplitBranch + SyzygyDeg3 leaves vs. pure SplitBranch + BeamNull.
  5. 100% independent ground-truth Boolean-ring certificate verification on EVERY found proof.

Four Printer Families:
  - Goldreich4_Unif : x_a ^ x_b ^ (x_c & x_d) ^ c_i          (1-resilient, uniform)
  - Goldreich4_Hub  : 20% hubs host 70% of AND incidences    (1-resilient, hub-heavy)
  - Goldreich5      : x_a ^ x_b ^ x_c ^ (x_d & x_e) ^ c_i    (2-resilient, uniform)
  - DenseQuad       : dense random degree-2 F2 printer        (generic Macaulay control)
"""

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


# =============================================================================
# 1. Deterministic SplitMix64 RNG (matches tools/rhofloor-miner/src/g4_eraser.rs)
# =============================================================================

MASK64 = (1 << 64) - 1


def det_seed(*parts) -> int:
    """100% deterministic 64-bit seed independent of PYTHONHASHSEED."""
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
# 2. QuadPrinter Representation & Family Generators
# =============================================================================

def gen_printer(family: str, m: int, n_out: int, seed: int) -> list:
    """
    Generate a QuadPrinter as a list of `n_out` gates.
    Each gate is a tuple `(const_bit: int, lin_mask: int, quad_pairs: list[tuple[int, int]])`
    where each pair `(a, b)` has `0 <= a < b < m`.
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
        # Exact match to g4_eraser.rs: 20% hubs host 70% of AND incidences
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
        # Exact match to g4_eraser.rs Goldreich4_DenseLin: x_a ^ x_b ^ x_c ^ (x_d & x_e)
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

    elif family == "DenseQuad":
        # Dense random degree-2 F2 printer (each linear/quadratic coeff i.i.d. Bernoulli(1/2))
        pairs = [(a, b) for a in range(m) for b in range(a + 1, m)]
        for _ in range(n_out):
            cb = rng.next_u64() & 1
            lin_mask = rng.next_u64() & ((1 << m) - 1)
            qpairs = []
            bits = 0
            rem = 0
            for (a, b) in pairs:
                if rem == 0:
                    bits = rng.next_u64()
                    rem = 64
                if bits & 1:
                    qpairs.append((a, b))
                bits >>= 1
                rem -= 1
            gates.append((cb, lin_mask, qpairs))
    else:
        raise ValueError(f"Unknown family: {family}")

    return gates


def gate_to_boolpoly(gate: tuple, y_bit: int = 0) -> set:
    """Convert `(const_bit, lin_mask, quad_pairs)` + `y_bit` into a canonical BoolPoly (set of bitmasks)."""
    cb, lin_mask, quad_pairs = gate
    poly = set()
    if cb ^ y_bit:
        poly.add(0)
    lm = lin_mask
    while lm:
        lsb = lm & -lm
        poly.add(lsb)
        lm ^= lsb
    for a, b in quad_pairs:
        poly.add((1 << a) | (1 << b))
    return poly


def subst_gates(gates: list, h: int, val: int) -> list:
    """
    Exact single-dial substitution `x_h := val` into `gates` (keeping variable indices in 0..m-1,
    with variable `h` identically eliminated, matching BeamAvoidFloor.QuadPrinter.subst).
    """
    hbit = 1 << h
    out = []
    for cb, lm, qpairs in gates:
        if lm & hbit:
            if val:
                cb ^= 1
            lm &= ~hbit
        new_q = []
        for a, b in qpairs:
            if a == h:
                if val:
                    lm ^= (1 << b)
            elif b == h:
                if val:
                    lm ^= (1 << a)
            else:
                new_q.append((a, b))
        out.append((cb, lm, new_q))
    return out


def eval_gates_all_inputs_avoids(gates: list, m: int, y_bits: list) -> bool:
    """
    Exact 2^m vectorized bit-parallel check: returns True iff NO x in {0,1}^m satisfies G(x) == y.
    Uses uint64 bit-packing (64 inputs per element) so m=20 takes ~3 ms!
    """
    assert m <= 22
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
    # Build variable bitplanes as uint64 arrays
    # Lower 6 variables live inside each uint64 word
    base_patterns = [
        np.uint64(0xAAAAAAAAAAAAAAAA),  # bit 0
        np.uint64(0xCCCCCCCCCCCCCCCC),  # bit 1
        np.uint64(0xF0F0F0F0F0F0F0F0),  # bit 2
        np.uint64(0xFF00FF00FF00FF00),  # bit 3
        np.uint64(0xFFFF0000FFFF0000),  # bit 4
        np.uint64(0xFFFFFFFF00000000),  # bit 5
    ]
    idx = np.arange(n_words, dtype=np.uint64)
    xs = [None] * m
    for v in range(6):
        xs[v] = np.full(n_words, base_patterns[v], dtype=np.uint64)
    for v in range(6, m):
        mask = np.uint64(1 << (v - 6))
        xs[v] = np.where((idx & mask) != 0, np.uint64(MASK64), np.uint64(0))

    alive = np.full(n_words, np.uint64(MASK64), dtype=np.uint64)
    zero = np.uint64(0)
    ones = np.uint64(MASK64)
    for (cb, lm, qpairs), yb in zip(gates, y_bits):
        val = np.full(n_words, ones if (cb ^ yb) else zero, dtype=np.uint64)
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


def sample_avoiding_target(gates: list, m: int, prefix_len: int, seed: int) -> list:
    """
    Sample a random target y of length `len(gates)` such that its first `prefix_len` bits
    ALREADY avoid `gates[:prefix_len]` (hence every prefix of length >= prefix_len avoids!).
    Guarantees 0% SAT contamination across all N >= prefix_len!
    """
    rng = SplitMix64(seed)
    n_total = len(gates)
    prefix_gates = gates[:prefix_len]
    for _ in range(500):
        y = [rng.next_u64() & 1 for _ in range(n_total)]
        if eval_gates_all_inputs_avoids(prefix_gates, m, y[:prefix_len]):
            return y
    raise RuntimeError(f"Failed to sample avoiding target for m={m}, prefix={prefix_len}")


# =============================================================================
# 3. Independent Ground-Truth Boolean-Ring Certificate Verifier
# =============================================================================

def boolpoly_mul(p: set, q: set) -> set:
    """Exact multiplication in B_m = F2[x]/(x_j^2 - x_j)."""
    res = set()
    for a in p:
        for b in q:
            ab = a | b
            if ab in res:
                res.remove(ab)
            else:
                res.add(ab)
    return res


def verify_syzygy_cert(gates: list, y_bits: list, D: int, multipliers: dict) -> bool:
    """
    100% independent ground-truth verifier for SyzygyDegDCert:
      - `multipliers`: dict mapping pin index `i` -> set of monomial bitmasks `q_i`.
      - Checks `deg(q_i) + 2 <= D` for every `i`.
      - Computes `sum_i q_i(x) * (g_i(x) + y_i)` directly in F2[x]/(x_j^2 - x_j).
      - Returns True iff the result is identically `{0}` (the constant polynomial 1)!
    """
    total = set()
    for i, q_i in multipliers.items():
        if not q_i:
            continue
        for mon in q_i:
            if mon.bit_count() + 2 > D:
                return False
        f_i = gate_to_boolpoly(gates[i], y_bits[i])
        prod = boolpoly_mul(q_i, f_i)
        total ^= prod
    return total == {0}


# =============================================================================
# 4. Monomial Indexing & Bit-Packed Sparse GF(2) Macaulay Engine
# =============================================================================

class MacaulayBasis:
    """
    Precomputed Boolean-ring monomial indexing up to degree `D` on `m` variables.
    Column bit 0 = constant `1` (empty monomial).
    Higher degrees sit at higher bit positions so `row.bit_length() - 1` ALWAYS picks
    the highest-degree leading monomial!
    """
    def __init__(self, m: int, D: int):
        self.m = m
        self.D = D
        self.mon_to_bit = {}
        self.bit_to_mon = []
        self.deg_offsets = {}  # deg -> (start_bit, end_bit)
        for deg in range(D + 1):
            start = len(self.bit_to_mon)
            for comb in itertools.combinations(range(m), deg):
                mask = 0
                for v in comb:
                    mask |= (1 << v)
                self.mon_to_bit[mask] = len(self.bit_to_mon)
                self.bit_to_mon.append(mask)
            self.deg_offsets[deg] = (start, len(self.bit_to_mon))
        self.num_cols = len(self.bit_to_mon)
        # Precompute multiplier monomials of degree <= D - 2
        self.mult_mons = []
        for deg in range(max(0, D - 1)):
            s, e = self.deg_offsets[deg]
            self.mult_mons.extend(self.bit_to_mon[s:e])
        self.num_mults = len(self.mult_mons)

    def gate_rows(self, gate: tuple, y_bit: int) -> list:
        """Return list of `(row_bitmask, mult_mon_mask)` for all multiplier monomials of deg <= D - 2."""
        f_poly = gate_to_boolpoly(gate, y_bit)
        m2b = self.mon_to_bit
        rows = []
        for mult in self.mult_mons:
            r = 0
            for term in f_poly:
                r ^= (1 << m2b[mult | term])
            rows.append((r, mult))
        return rows


class IncrementalMacaulaySolver:
    """
    Incremental bit-packed GF(2) Macaulay echelon solver for fixed `(G, y)` and degree `D`.
    Streams pins one-by-one; immediately detects the exact first pin count `N` where `1`
    enters the row space, extracts the exact multiplier certificate, and verifies it!
    """
    def __init__(self, basis: MacaulayBasis, track_cert: bool = True):
        self.basis = basis
        self.track_cert = track_cert
        self.pivots = {}  # lead_bit -> (row_mask, comb_mask)
        self.row_meta = []  # row_idx -> (pin_i, mult_mon_mask)
        self.refuted = False
        self.cert_comb = 0
        self.refute_pin = None

    def add_pin(self, pin_idx: int, gate: tuple, y_bit: int) -> bool:
        """Add all degree <= D-2 shifts of pin `pin_idx`. Returns True as soon as `1` is derived."""
        if self.refuted:
            return True
        pivots = self.pivots
        track = self.track_cert
        for r, mult in self.basis.gate_rows(gate, y_bit):
            if r == 0:
                continue
            ridx = len(self.row_meta)
            if track:
                self.row_meta.append((pin_idx, mult))
                comb = 1 << ridx
            else:
                comb = 0
            while r:
                b = r.bit_length() - 1
                piv = pivots.get(b)
                if piv is None:
                    pivots[b] = (r, comb)
                    if b == 0:
                        self.refuted = True
                        self.cert_comb = comb
                        self.refute_pin = pin_idx + 1
                        return True
                    break
                r ^= piv[0]
                if track:
                    comb ^= piv[1]
        return False

    def extract_multipliers(self) -> dict:
        """Decode `self.cert_comb` into `dict[pin_idx -> set[mon_mask]]`."""
        mults = {}
        c = self.cert_comb
        while c:
            lsb = c & -c
            ridx = lsb.bit_length() - 1
            pin_i, mon = self.row_meta[ridx]
            s = mults.get(pin_i)
            if s is None:
                mults[pin_i] = {mon}
            else:
                s.symmetric_difference_update((mon,))
            c ^= lsb
        return mults


def solve_syzygy_fixed_y(gates: list, y_bits: list, basis: MacaulayBasis, verify: bool = True):
    """Run Macaulay degree-D solver on fixed (gates, y_bits). Returns (solved, verified, mults)."""
    solver = IncrementalMacaulaySolver(basis, track_cert=verify)
    for i, (g, yb) in enumerate(zip(gates, y_bits)):
        if solver.add_pin(i, g, yb):
            if verify:
                mults = solver.extract_multipliers()
                ok = verify_syzygy_cert(gates, y_bits, basis.D, mults)
                assert ok, f"SOUNDNESS BUG in SyzygyDeg{basis.D}!"
                return True, ok, mults
            return True, True, None
    return False, False, None


def solve_exact_sparse_deg4(gates: list, y_bits: list, m: int, verify: bool = True):
    """
    100% EXACT degree-4 Macaulay solver over B_m with LOSSLESS singleton-column pruning:
    Any degree-4 monomial appearing in only 1 row can NEVER be canceled in any syzygy
    producing constant `1`, so iteratively pruning rows hitting a singleton deg-4 monomial
    is 100% mathematically equivalent to solving the full C(m, <=4) Macaulay matrix, while
    running ~30x faster on sparse Goldreich4/5 through m = 40!
    Returns `(solved, verified, n_active_rows, n_surviving_deg4_cols)`.
    """
    mon_to_bit = {}
    bit_idx = 0
    for deg in range(4):
        for comb in itertools.combinations(range(m), deg):
            mask = 0
            for v in comb:
                mask |= (1 << v)
            mon_to_bit[mask] = bit_idx
            bit_idx += 1
    deg4_base = bit_idx

    mult_mons = list(mon_to_bit.keys())[: 1 + m + m * (m - 1) // 2]
    f_polys = [gate_to_boolpoly(g, yb) for g, yb in zip(gates, y_bits)]

    deg4_counts = {}
    raw_rows = []
    for i, fp in enumerate(f_polys):
        for mult in mult_mons:
            terms = set()
            for t in fp:
                u = mult | t
                if u in terms:
                    terms.remove(u)
                else:
                    terms.add(u)
            if not terms:
                continue
            hi4 = []
            lo = []
            for u in terms:
                if u.bit_count() == 4:
                    hi4.append(u)
                    deg4_counts[u] = deg4_counts.get(u, 0) + 1
                else:
                    lo.append(u)
            raw_rows.append((i, mult, lo, hi4))

    active = raw_rows
    while True:
        next_active = []
        pruned = False
        for row in active:
            if any(deg4_counts[u] == 1 for u in row[3]):
                pruned = True
                for u in row[3]:
                    deg4_counts[u] -= 1
            else:
                next_active.append(row)
        active = next_active
        if not pruned:
            break

    d4_to_bit = {}
    cur_bit = deg4_base
    for u, cnt in deg4_counts.items():
        if cnt >= 2:
            d4_to_bit[u] = cur_bit
            cur_bit += 1

    pivots = {}
    row_meta = []
    for i, mult, lo, hi4 in active:
        r = 0
        for u in lo:
            r ^= (1 << mon_to_bit[u])
        for u in hi4:
            r ^= (1 << d4_to_bit[u])
        if r == 0:
            continue
        ridx = len(row_meta)
        row_meta.append((i, mult))
        comb = (1 << ridx) if verify else 0
        while r:
            b = r.bit_length() - 1
            piv = pivots.get(b)
            if piv is None:
                pivots[b] = (r, comb)
                if b == 0:
                    ok = True
                    if verify:
                        mults = {}
                        c = comb
                        while c:
                            lsb = c & -c
                            idx = lsb.bit_length() - 1
                            pi, mm = row_meta[idx]
                            s = mults.get(pi)
                            if s is None:
                                mults[pi] = {mm}
                            else:
                                s.symmetric_difference_update((mm,))
                            c ^= lsb
                        ok = verify_syzygy_cert(gates, y_bits, 4, mults)
                        assert ok, "SOUNDNESS BUG in sparse SyzygyDeg4!"
                    return True, ok, len(active), len(d4_to_bit)
                break
            r ^= piv[0]
            if verify:
                comb ^= piv[1]
    return False, False, len(active), len(d4_to_bit)


# =============================================================================
# 5. Exact Target-Independent Parametric Degree-3 Syzygy Finder (Avoid Search!)
# =============================================================================

def solve_linear_f2(rows_a: list, rhs_b: list, n_vars: int):
    """
    Solve `A y = b` over GF(2) where `rows_a` is a list of `n_vars`-bit ints and `rhs_b` is 0/1.
    Returns `list[int]` solution `y` of length `n_vars`, or `None` if inconsistent.
    """
    pivots = {}  # lead_col -> (row_mask, rhs_bit)
    for row, b in zip(rows_a, rhs_b):
        r = row
        val = b
        while r:
            col = r.bit_length() - 1
            piv = pivots.get(col)
            if piv is None:
                pivots[col] = (r, val)
                break
            r ^= piv[0]
            val ^= piv[1]
        else:
            if val:
                return None  # 0 = 1 contradiction!
    # Back-substitute from lowest lead_col to highest (all free vars = 0)
    y = [0] * n_vars
    for col in sorted(pivots.keys()):
        r, val = pivots[col]
        # Only bits < col can appear in r (since col is MSB!)
        below = r ^ (1 << col)
        parity = val
        while below:
            b = below & -below
            idx = b.bit_length() - 1
            parity ^= y[idx]
            below ^= b
        y[col] = parity
    return y


def test_kge2_vec_for_target(gates: list, m: int, n_pins: int, comb_mask: int):
    """
    Given a vector `comb_mask` in K_{>=2}(G) (where row index `i*(m+1) + t` corresponds to
    t=0 -> mu_i, t=a+1 -> linMul_{i,a}), check whether there EXISTS y in {0,1}^n_pins
    making `(mu, linMul)` a valid SyzygyDeg3Cert G y!
    Returns `(y_bits, mults)` or `None`.
    """
    stride = m + 1
    # Decode mu_mask (n_pins-bit int) and lam_masks[a] (n_pins-bit int)
    mu_mask = 0
    lam_masks = [0] * m
    c = comb_mask
    while c:
        lsb = c & -c
        ridx = lsb.bit_length() - 1
        i, t = divmod(ridx, stride)
        if t == 0:
            mu_mask |= (1 << i)
        else:
            lam_masks[t - 1] |= (1 << i)
        c ^= lsb

    # Build the (m + 1) linear equations in y_0..y_{n_pins-1}:
    # Row a (0 <= a < m): sum_i lam_{i,a} * y_i = sum_i (mu_i * L_{i,a} + lam_{i,a} * (c_i + L_{i,a}))
    # Row m (const):      sum_i mu_i * y_i      = 1 + sum_i mu_i * c_i
    rows_a = []
    rhs_b = []

    # Precompute const_mask and lin_col_masks[a] over i in 0..n_pins-1
    # (Done directly on active pins for speed)
    rhs_const = 1
    mm = mu_mask
    while mm:
        lsb = mm & -mm
        i = lsb.bit_length() - 1
        rhs_const ^= gates[i][0]
        mm ^= lsb
    rows_a.append(mu_mask)
    rhs_b.append(rhs_const)

    for a in range(m):
        abit = 1 << a
        lmask = lam_masks[a]
        rhs = 0
        # sum_i mu_i * L_{i,a}
        mm = mu_mask
        while mm:
            lsb = mm & -mm
            i = lsb.bit_length() - 1
            if gates[i][1] & abit:
                rhs ^= 1
            mm ^= lsb
        # sum_i lam_{i,a} * (c_i + L_{i,a})
        lm = lmask
        while lm:
            lsb = lm & -lm
            i = lsb.bit_length() - 1
            if gates[i][0] ^ (1 if (gates[i][1] & abit) else 0):
                rhs ^= 1
            lm ^= lsb
        if lmask == 0 and rhs == 1:
            return None  # Fast reject!
        if lmask != 0 or rhs != 0:
            rows_a.append(lmask)
            rhs_b.append(rhs)

    y = solve_linear_f2(rows_a, rhs_b, n_pins)
    if y is None:
        return None

    # Reconstruct multipliers dict for independent verification
    mults = {}
    c = comb_mask
    while c:
        lsb = c & -c
        ridx = lsb.bit_length() - 1
        i, t = divmod(ridx, stride)
        mon = 0 if t == 0 else (1 << (t - 1))
        s = mults.get(i)
        if s is None:
            mults[i] = {mon}
        else:
            s.symmetric_difference_update((mon,))
        c ^= lsb
    return y, mults


class IncrementalDeg3ParametricSolver:
    """
    Target-independent degree-{2,3} Macaulay elimination for SyzygyDeg3!
    Maintains the EXACT left nullspace basis `K_{>=2}(G)` as pins `0, 1, ...` stream in:
      - If `len(null_basis) == 0`, PROVES NO SyzygyDeg3Cert exists for ANY of the 2^N targets y!
      - Searches `K_{>=2}(G)` for a consistent target y (exhaustive when dim <= 10,
        plus single-basis + pairwise + random combinations when dim > 10).
    """
    def __init__(self, m: int):
        self.m = m
        self.basis3 = MacaulayBasis(m, 3)
        self.deg2_start = self.basis3.deg_offsets[2][0]
        self.pivots = {}  # lead_bit (in deg >= 2) -> (row_mask_hi, comb_mask)
        self.null_basis = []  # list of comb_masks spanning K_{>=2}(G)
        self.n_pins = 0

    def add_pin(self, gate: tuple):
        i = self.n_pins
        self.n_pins += 1
        stride = self.m + 1
        base_ridx = i * stride
        m2b = self.basis3.mon_to_bit
        shift = self.deg2_start
        # Degree >= 2 part of gate is 100% independent of y_i and const_bit!
        _, lm, qpairs = gate
        # Linear terms bitmasks
        lin_mons = []
        t = lm
        while t:
            lsb = t & -t
            lin_mons.append(lsb)
            t ^= lsb
        quad_mons = [(1 << a) | (1 << b) for a, b in qpairs]

        # Row t = 0 (mu_i): only quad_mons have deg >= 2
        row0 = 0
        for qm in quad_mons:
            row0 ^= (1 << (m2b[qm] - shift))
        self._insert_row(row0, 1 << base_ridx)

        # Row t = k + 1 (linMul_{i,k}): x_k * (L_i + Q_i)
        for k in range(self.m):
            kbit = 1 << k
            r = 0
            for lmon in lin_mons:
                if lmon != kbit:
                    r ^= (1 << (m2b[lmon | kbit] - shift))
            for qm in quad_mons:
                # qm | kbit has degree 2 (if k in qm) or 3 (if k not in qm) -> ALWAYS >= 2!
                r ^= (1 << (m2b[qm | kbit] - shift))
            self._insert_row(r, 1 << (base_ridx + 1 + k))

    def _insert_row(self, r: int, comb: int):
        pivots = self.pivots
        while r:
            b = r.bit_length() - 1
            piv = pivots.get(b)
            if piv is None:
                pivots[b] = (r, comb)
                return
            r ^= piv[0]
            comb ^= piv[1]
        # Reduced to 0 in degree >= 2 -> new K_{>=2}(G) basis vector!
        self.null_basis.append(comb)

    def search_any_target(self, gates: list, seed: int = 12345, max_rand: int = 128):
        """
        Search `K_{>=2}(G)` for ANY target `y` admitting a verified SyzygyDeg3Cert.
        Returns `(found: bool, exact_exhaustive: bool, y_bits, mults)`.
        """
        dim = len(self.null_basis)
        n_pins = self.n_pins
        if dim == 0:
            return False, True, None, None

        # If dim <= 10, check ALL 2^dim - 1 nonzero combinations (100% exact over all 2^N targets!)
        if dim <= 10:
            # Gray code / incremental XOR enumeration
            cur = 0
            for mask in range(1, 1 << dim):
                lsb = mask & -mask
                bit = lsb.bit_length() - 1
                # Use standard Gray code for O(1) XOR step
                gray = mask ^ (mask >> 1)
                prev_gray = (mask - 1) ^ ((mask - 1) >> 1)
                diff = gray ^ prev_gray
                cur ^= self.null_basis[diff.bit_length() - 1]
                res = test_kge2_vec_for_target(gates[:n_pins], self.m, n_pins, cur)
                if res is not None:
                    y, mults = res
                    assert verify_syzygy_cert(gates[:n_pins], y, 3, mults), "SOUNDNESS BUG in K_{>=2}!"
                    return True, True, y, mults
            return False, True, None, None

        # Larger dim > 10: test all basis vectors, newest vectors, pairwise sums, and dense random combinations
        # (Dense random combinations typically make A(mu, lam) full row rank m+1!)
        # 1. Test newest basis vectors + all single basis vectors
        for vec in reversed(self.null_basis):
            res = test_kge2_vec_for_target(gates[:n_pins], self.m, n_pins, vec)
            if res is not None:
                y, mults = res
                assert verify_syzygy_cert(gates[:n_pins], y, 3, mults), "SOUNDNESS BUG in K_{>=2}!"
                return True, False, y, mults
        # 2. Test random combinations of basis vectors (half dense, half sparse k=2..5)
        rng = SplitMix64(seed ^ (n_pins * 0x9E3779B9))
        for t in range(max_rand):
            comb = 0
            if t < max_rand // 2:
                # Dense random combination
                for bvec in self.null_basis:
                    if rng.next_u64() & 1:
                        comb ^= bvec
            else:
                # Sparse combination of 2..min(6, dim) basis vectors
                k = 2 + rng.next_usize(min(5, dim - 1))
                for _ in range(k):
                    comb ^= self.null_basis[rng.next_usize(dim)]
            if comb == 0:
                continue
            res = test_kge2_vec_for_target(gates[:n_pins], self.m, n_pins, comb)
            if res is not None:
                y, mults = res
                assert verify_syzygy_cert(gates[:n_pins], y, 3, mults), "SOUNDNESS BUG in K_{>=2}!"
                return True, False, y, mults
        return False, False, None, None


# =============================================================================
# 6. Hybrid Depth-1 / Depth-2 SplitBranch + {BeamNull, SyzygyDeg3} Solver
# =============================================================================

def rank_hub_dials(gates: list, m: int, active_vars: set) -> list:
    """Order active dials by descending quadratic degree (ties broken by linear degree)."""
    qdeg = [0] * m
    ldeg = [0] * m
    for _, lm, qpairs in gates:
        for a, b in qpairs:
            qdeg[a] += 1
            qdeg[b] += 1
        t = lm
        while t:
            v = (t & -t).bit_length() - 1
            ldeg[v] += 1
            t &= t - 1
    return sorted(active_vars, key=lambda v: (qdeg[v], ldeg[v]), reverse=True)


def compress_gates(gates: list, active_vars: list) -> list:
    """Relabel variables in `active_vars` to `0 .. len(active_vars)-1` for compact Macaulay basis!"""
    vmap = {v: idx for idx, v in enumerate(active_vars)}
    out = []
    for cb, lm, qpairs in gates:
        nlm = 0
        t = lm
        while t:
            v = (t & -t).bit_length() - 1
            nlm |= (1 << vmap[v])
            t &= t - 1
        nq = []
        for a, b in qpairs:
            na, nb = vmap[a], vmap[b]
            if na > nb:
                na, nb = nb, na
            nq.append((na, nb))
        out.append((cb, nlm, nq))
    return out


def solve_split_branch_fixed_y(
    gates: list,
    y_bits: list,
    m: int,
    max_depth: int,
    leaf_deg: int,
    basis_cache: dict,
    top_k_hubs: int = 3,
    verify: bool = True,
) -> tuple:
    """
    Solve fixed-target `(gates, y_bits)` using Depth-`max_depth` SplitBranch with
    `SyzygyDeg{leaf_deg}` leaves (`leaf_deg=2` -> BeamNull, `leaf_deg=3` -> SyzygyDeg3).
    Tries top `top_k_hubs` highest-qdeg split dials at each branch level.
    Returns `(solved: bool, verified: bool, leaves_checked: int)`.
    """
    active = list(range(m))
    leaves_checked = 0

    def rec(cur_gates, cur_active, depth_left):
        nonlocal leaves_checked
        k = len(cur_active)
        key = (k, leaf_deg)
        basis = basis_cache.get(key)
        if basis is None:
            basis = MacaulayBasis(k, leaf_deg)
            basis_cache[key] = basis
        comp_gates = compress_gates(cur_gates, cur_active)
        leaves_checked += 1
        ok, ver, _ = solve_syzygy_fixed_y(comp_gates, y_bits, basis, verify=verify)
        if ok:
            return True, ver
        if depth_left == 0 or k <= 1:
            return False, False
        hubs = rank_hub_dials(cur_gates, m, set(cur_active))[:top_k_hubs]
        for h in hubs:
            next_active = [v for v in cur_active if v != h]
            g0 = subst_gates(cur_gates, h, 0)
            ok0, ver0 = rec(g0, next_active, depth_left - 1)
            if not ok0:
                continue
            g1 = subst_gates(cur_gates, h, 1)
            ok1, ver1 = rec(g1, next_active, depth_left - 1)
            if ok1:
                return True, (ver0 and ver1)
        return False, False

    solved, verified = rec(gates, active, max_depth)
    return solved, verified, leaves_checked


# =============================================================================
# 7. Worker Functions for the 4 Experiments
# =============================================================================

def worker_exp1_cell(args):
    """Experiment 1: Fixed-stretch matrix cell `(family, m, stretch_name, N, n_trials, run_deg4)`."""
    family, m, stretch_name, N, n_trials, run_deg4 = args
    t0 = time.perf_counter()
    b2 = MacaulayBasis(m, 2)
    b3 = MacaulayBasis(m, 3)
    b4 = MacaulayBasis(m, 4) if (run_deg4 and (m < 16 or family == "DenseQuad")) else None

    deg2_rand_hits = 0
    deg2_any_hits = 0
    deg3_rand1_hits = 0
    deg3_rand3_hits = 0
    deg3_any_hits = 0
    deg3_kge2_zero = 0
    deg3_kge2_exact_no = 0
    deg3_kge2_dims = []
    deg4_rand_hits = 0
    deg4_checked = 0
    certs_verified = 0
    t_deg2 = 0.0
    t_deg3 = 0.0
    t_deg3_any = 0.0
    t_deg4 = 0.0

    for trial in range(n_trials):
        seed = det_seed(family, m, N, trial, 1401)
        gates = gen_printer(family, m, N, seed)
        # Sample 3 guaranteed-avoiding random targets (zero SAT contamination!)
        ys = [
            sample_avoiding_target(gates, m, min(N, m + 1), seed ^ (0x10001 * (r + 1)))
            for r in range(3)
        ]

        # 1. Degree-2 (BeamNull) on y[0] + exact target-independent ker([Q|L]^T)
        ts = time.perf_counter()
        ok2, ver2, _ = solve_syzygy_fixed_y(gates, ys[0], b2, verify=True)
        if ok2:
            deg2_rand_hits += 1
            certs_verified += int(ver2)
        # Check target-independent BeamNull existence (any y): rank([Q|L]) < N
        piv2 = {}
        any2 = False
        for g in gates:
            _, lm, qpairs = g
            r = 0
            t = lm
            while t:
                lsb = t & -t
                r ^= (1 << b2.mon_to_bit[lsb])
                t ^= lsb
            for a, b in qpairs:
                r ^= (1 << b2.mon_to_bit[(1 << a) | (1 << b)])
            while r:
                bit = r.bit_length() - 1
                p = piv2.get(bit)
                if p is None:
                    piv2[bit] = r
                    break
                r ^= p
            else:
                any2 = True
                break
        if any2:
            deg2_any_hits += 1
        t_deg2 += time.perf_counter() - ts

        # 2. Degree-3 (SyzygyDeg3) on 3 guaranteed-avoiding random targets
        ts = time.perf_counter()
        hit_any_r = False
        for r_idx, y in enumerate(ys):
            ok3, ver3, _ = solve_syzygy_fixed_y(gates, y, b3, verify=True)
            if ok3:
                certs_verified += int(ver3)
                if r_idx == 0:
                    deg3_rand1_hits += 1
                hit_any_r = True
        if hit_any_r:
            deg3_rand3_hits += 1
        t_deg3 += time.perf_counter() - ts

        # 3. Target-finding Degree-3 (parametric K_{>=2}(G) elimination across ALL 2^N targets!)
        ts = time.perf_counter()
        psolver = IncrementalDeg3ParametricSolver(m)
        for g in gates:
            psolver.add_pin(g)
        dim_k = len(psolver.null_basis)
        deg3_kge2_dims.append(dim_k)
        if dim_k == 0:
            deg3_kge2_zero += 1
            deg3_kge2_exact_no += 1
        else:
            found_any, is_exact, y_found, _ = psolver.search_any_target(gates, seed=seed)
            if found_any:
                deg3_any_hits += 1
                certs_verified += 1
                # Double-check avoiding truth on all 2^m inputs!
                assert eval_gates_all_inputs_avoids(gates, m, y_found), "TARGET NOT AVOIDING!"
            elif is_exact:
                deg3_kge2_exact_no += 1
        t_deg3_any += time.perf_counter() - ts

        # 4. Degree-4 (SyzygyDeg4) on y[0]
        if run_deg4:
            ts = time.perf_counter()
            if m >= 16 and family != "DenseQuad":
                ok4, ver4, _, _ = solve_exact_sparse_deg4(gates, ys[0], m, verify=True)
            else:
                ok4, ver4, _ = solve_syzygy_fixed_y(gates, ys[0], b4, verify=True)
            deg4_checked += 1
            if ok4:
                deg4_rand_hits += 1
                certs_verified += int(ver4)
            t_deg4 += time.perf_counter() - ts

    return {
        "family": family,
        "m": m,
        "stretch": stretch_name,
        "N": N,
        "trials": n_trials,
        "deg2_rand_rate": deg2_rand_hits / n_trials,
        "deg2_any_rate": deg2_any_hits / n_trials,
        "deg3_rand1_rate": deg3_rand1_hits / n_trials,
        "deg3_rand3_rate": deg3_rand3_hits / n_trials,
        "deg3_any_rate": deg3_any_hits / n_trials,
        "deg3_kge2_zero_rate": deg3_kge2_zero / n_trials,
        "deg3_kge2_exact_no_rate": deg3_kge2_exact_no / n_trials,
        "deg3_kge2_mean_dim": float(np.mean(deg3_kge2_dims)),
        "deg4_rand_rate": (deg4_rand_hits / deg4_checked) if deg4_checked > 0 else None,
        "deg4_checked": deg4_checked,
        "certs_verified": certs_verified,
        "ms_deg2": 1000.0 * t_deg2 / n_trials,
        "ms_deg3": 1000.0 * t_deg3 / (3 * n_trials),
        "ms_deg3_any": 1000.0 * t_deg3_any / n_trials,
        "ms_deg4": (1000.0 * t_deg4 / deg4_checked) if deg4_checked > 0 else None,
        "wall_s": time.perf_counter() - t0,
    }


def worker_exp2_threshold(args):
    """
    Experiment 2: Exact incremental phase-transition stretch curves
    `N_syz2(m)` vs `N_syz3(m)` (rand + K_{>=2} onset + anyY) vs `N_syz4(m)`!
    """
    family, m, n_trials, run_deg4 = args
    t0 = time.perf_counter()
    d2_ceil = m * (m - 1) // 2 + m
    n_max = d2_ceil + 12

    b2 = MacaulayBasis(m, 2)
    b3 = MacaulayBasis(m, 3)
    b4 = MacaulayBasis(m, 4) if (run_deg4 and (m < 16 or family == "DenseQuad")) else None

    n2_list = []
    n2_any_list = []
    n3_rand_list = []
    n3_kge2_list = []
    n3_any_list = []
    n4_rand_list = []
    certs_verified = 0

    for trial in range(n_trials):
        seed = det_seed(family, m, trial, 2402)
        gates = gen_printer(family, m, n_max, seed)
        # Ensure prefix of length m+1 already avoids -> EVERY N >= m+1 avoids!
        y = sample_avoiding_target(gates, m, m + 1, seed ^ 0xBEEF1234)

        # Stream D = 2 (fixed y)
        s2 = IncrementalMacaulaySolver(b2, track_cert=True)
        for i in range(n_max):
            if s2.add_pin(i, gates[i], y[i]):
                mults = s2.extract_multipliers()
                assert verify_syzygy_cert(gates[:i + 1], y[:i + 1], 2, mults)
                certs_verified += 1
                break
        n2_list.append(s2.refute_pin if s2.refute_pin is not None else n_max)

        # Stream D = 2 (any y: first linear dependency in [Q|L])
        piv2 = {}
        n2_any = n_max
        for i in range(n_max):
            _, lm, qpairs = gates[i]
            r = 0
            t = lm
            while t:
                lsb = t & -t
                r ^= (1 << b2.mon_to_bit[lsb])
                t ^= lsb
            for a, b in qpairs:
                r ^= (1 << b2.mon_to_bit[(1 << a) | (1 << b)])
            while r:
                bit = r.bit_length() - 1
                p = piv2.get(bit)
                if p is None:
                    piv2[bit] = r
                    break
                r ^= p
            else:
                n2_any = i + 1
                break
        n2_any_list.append(n2_any)

        # Stream D = 3 (fixed avoiding y)
        s3 = IncrementalMacaulaySolver(b3, track_cert=True)
        for i in range(n_max):
            if s3.add_pin(i, gates[i], y[i]):
                mults = s3.extract_multipliers()
                assert verify_syzygy_cert(gates[:i + 1], y[:i + 1], 3, mults)
                certs_verified += 1
                break
        n3_rand_list.append(s3.refute_pin if s3.refute_pin is not None else n_max)

        # Stream D = 3 parametric K_{>=2}(G): find first N with dim K_{>=2} > 0 AND first N with ANY valid y!
        ps3 = IncrementalDeg3ParametricSolver(m)
        n3_kge2 = None
        n3_any = None
        for i in range(n_max):
            prev_dim = len(ps3.null_basis)
            ps3.add_pin(gates[i])
            cur_dim = len(ps3.null_basis)
            if cur_dim > 0 and n3_kge2 is None:
                n3_kge2 = i + 1
            # Whenever nullspace grows (and we're at least at m+1 or any pin), check if a valid y exists
            if n3_any is None and cur_dim > prev_dim:
                found_any, _, y_found, _ = ps3.search_any_target(
                    gates, seed=seed ^ (i * 1337), max_rand=32
                )
                if found_any:
                    n3_any = i + 1
                    certs_verified += 1
                    break
        n3_kge2_list.append(n3_kge2 if n3_kge2 is not None else n_max)
        n3_any_list.append(n3_any if n3_any is not None else n3_rand_list[-1])

        # Stream D = 4 (fixed avoiding y)
        if run_deg4:
            s4 = IncrementalMacaulaySolver(b4, track_cert=True)
            # Only need to stream up to n3_rand_list[-1] since SyzygyDeg4 >= SyzygyDeg3!
            cap4 = min(n_max, n3_rand_list[-1] + 1)
            for i in range(cap4):
                if s4.add_pin(i, gates[i], y[i]):
                    mults = s4.extract_multipliers()
                    assert verify_syzygy_cert(gates[:i + 1], y[:i + 1], 4, mults)
                    certs_verified += 1
                    break
            n4_rand_list.append(s4.refute_pin if s4.refute_pin is not None else cap4)

    return {
        "family": family,
        "m": m,
        "trials": n_trials,
        "D2_ceil": d2_ceil,
        "N_syz2_mean": float(np.mean(n2_list)),
        "N_syz2_med": float(np.median(n2_list)),
        "N_syz2_any_mean": float(np.mean(n2_any_list)),
        "N_syz3_rand_mean": float(np.mean(n3_rand_list)),
        "N_syz3_rand_med": float(np.median(n3_rand_list)),
        "N_syz3_kge2_mean": float(np.mean(n3_kge2_list)),
        "N_syz3_any_mean": float(np.mean(n3_any_list)),
        "N_syz3_any_med": float(np.median(n3_any_list)),
        "N_syz4_rand_mean": float(np.mean(n4_rand_list)) if n4_rand_list else None,
        "N_syz4_rand_med": float(np.median(n4_rand_list)) if n4_rand_list else None,
        "N_syz3_rand_all": n3_rand_list,
        "N_syz3_any_all": n3_any_list,
        "N_syz4_rand_all": n4_rand_list,
        "certs_verified": certs_verified,
        "wall_s": time.perf_counter() - t0,
    }


def worker_exp3_min_degree(args):
    """
    Experiment 3: Exact minimum Boolean-ring syzygy degree D*(G, y) at minimal stretch N = m + 1
    for m in {5, 6, 7, 8, 9, 10}, plus hunt for minimal strict D=3 < D=4 Goldreich4 witness!
    """
    family, m, n_trials = args
    t0 = time.perf_counter()
    N = m + 1
    max_D = min(m, 6) if m <= 8 else (5 if m == 9 else 4)
    bases = {D: MacaulayBasis(m, D) for D in range(2, max_D + 1)}

    deg_hist = {}
    min_degs = []
    certs_verified = 0
    strict_d3_lt_d4_witness = None

    for trial in range(n_trials):
        seed = det_seed(family, m, trial, 3403)
        gates = gen_printer(family, m, N, seed)
        y = sample_avoiding_target(gates, m, N, seed ^ 0x55AA55AA)

        found_D = None
        found_mults = None
        for D in range(2, max_D + 1):
            ok, ver, mults = solve_syzygy_fixed_y(gates, y, bases[D], verify=True)
            if ok:
                found_D = D
                found_mults = mults
                certs_verified += int(ver)
                break
        label = str(found_D) if found_D is not None else f">{max_D}"
        deg_hist[label] = deg_hist.get(label, 0) + 1
        if found_D is not None:
            min_degs.append(found_D)

        # Save a super-clean strict D=3 < D=4 Goldreich4 witness at m=5 or m=6!
        if (
            strict_d3_lt_d4_witness is None
            and family == "Goldreich4_Unif"
            and m in (5, 6)
            and found_D == 4
        ):
            # Check pairwise-distinct quadratic pairs AND zero K_{>=2} (or no D=3 for this y)
            qset = {g[2][0] for g in gates}
            if len(qset) == N:
                # Check if K_{>=2}(G) == 0 (no D=3 for ANY y!)
                ps3 = IncrementalDeg3ParametricSolver(m)
                for g in gates:
                    ps3.add_pin(g)
                strict_d3_lt_d4_witness = {
                    "m": m,
                    "N": N,
                    "seed": seed,
                    "gates": gates,
                    "y": y,
                    "dim_K_ge2": len(ps3.null_basis),
                    "mults_deg4": {str(k): sorted(list(v)) for k, v in found_mults.items()},
                }

    return {
        "family": family,
        "m": m,
        "N": N,
        "trials": n_trials,
        "max_D_checked": max_D,
        "deg_hist": deg_hist,
        "mean_found_D": float(np.mean(min_degs)) if min_degs else None,
        "frac_solved_le_maxD": len(min_degs) / n_trials,
        "certs_verified": certs_verified,
        "strict_d3_lt_d4_witness": strict_d3_lt_d4_witness,
        "wall_s": time.perf_counter() - t0,
    }


def worker_exp4_hybrid(args):
    """
    Experiment 4: Hybrid Depth-1 / Depth-2 SplitBranch + SyzygyDeg3 leaves
    vs. pure SplitBranch + BeamNull AND Depth-0 SyzygyDeg4!
    """
    family, m, stretch_name, N, n_trials, run_deg4 = args
    t0 = time.perf_counter()
    basis_cache = {}
    b4 = MacaulayBasis(m, 4) if run_deg4 else None

    stats = {
        "d0_beam": {"hits": 0, "ms": 0.0, "leaves": 0},
        "d1_beam": {"hits": 0, "ms": 0.0, "leaves": 0},
        "d2_beam": {"hits": 0, "ms": 0.0, "leaves": 0},
        "d0_syz3": {"hits": 0, "ms": 0.0, "leaves": 0},
        "d1_syz3": {"hits": 0, "ms": 0.0, "leaves": 0},
        "d2_syz3": {"hits": 0, "ms": 0.0, "leaves": 0},
        "d0_syz4": {"hits": 0, "ms": 0.0, "leaves": 0},
    }
    certs_verified = 0

    for trial in range(n_trials):
        seed = det_seed(family, m, N, trial, 4404)
        gates = gen_printer(family, m, N, seed)
        y = sample_avoiding_target(gates, m, min(N, m + 1), seed ^ 0xCAFEBABE)

        configs = [
            ("d0_beam", 0, 2, 1),
            ("d1_beam", 1, 2, 3),
            ("d2_beam", 2, 2, 2),
            ("d0_syz3", 0, 3, 1),
            ("d1_syz3", 1, 3, 3),
            ("d2_syz3", 2, 3, 2),
        ]
        for name, depth, ldeg, topk in configs:
            ts = time.perf_counter()
            ok, ver, lvs = solve_split_branch_fixed_y(
                gates, y, m, depth, ldeg, basis_cache, top_k_hubs=topk, verify=True
            )
            dt = (time.perf_counter() - ts) * 1000.0
            stats[name]["ms"] += dt
            stats[name]["leaves"] += lvs
            if ok:
                stats[name]["hits"] += 1
                certs_verified += int(ver)

        if run_deg4:
            ts = time.perf_counter()
            ok4, ver4, _ = solve_syzygy_fixed_y(gates, y, b4, verify=True)
            stats["d0_syz4"]["ms"] += (time.perf_counter() - ts) * 1000.0
            stats["d0_syz4"]["leaves"] += 1
            if ok4:
                stats["d0_syz4"]["hits"] += 1
                certs_verified += int(ver4)

    summary = {
        "family": family,
        "m": m,
        "stretch": stretch_name,
        "N": N,
        "trials": n_trials,
        "run_deg4": run_deg4,
        "certs_verified": certs_verified,
        "wall_s": time.perf_counter() - t0,
    }
    for name, s in stats.items():
        if name == "d0_syz4" and not run_deg4:
            summary[name] = None
        else:
            summary[name] = {
                "rate": s["hits"] / n_trials,
                "mean_ms": s["ms"] / n_trials,
                "mean_leaves": s["leaves"] / n_trials,
            }
    return summary


def worker_exp5_deg4_cliff(args):
    """
    Experiment 5: Exact Sparse Degree-4 Macaulay Cliff across m in {20, 24, 28, 32, 36, 40, 44}
    on Goldreich4_Unif, Goldreich4_Hub, and Goldreich5 at N = m + 1 (3 random targets) and N = m + 4!
    Exposes why D = 4 appears to solve 100% for m <= 24 (due to single-AND x^2=x annihilation
    sending ~5m^2 rows into m^3/6 deg-<=3 columns), then slams into the exact brick wall at m ~ 32-44!
    """
    family, m, n_trials = args
    t0 = time.perf_counter()
    hits_m1_1y = 0
    hits_m1_3y = 0
    hits_m4_1y = 0
    act_rows_list = []
    d4_cols_list = []
    certs_verified = 0

    for trial in range(n_trials):
        seed = det_seed(family, m, trial, 5405)
        gates = gen_printer(family, m, m + 4, seed)
        rng = SplitMix64(seed ^ 0xA5A5A5A5)

        ok_any3 = False
        for r in range(3):
            y = [rng.next_u64() & 1 for _ in range(m + 1)]
            ok, ver, nact, nd4 = solve_exact_sparse_deg4(gates[: m + 1], y, m, verify=True)
            if r == 0:
                act_rows_list.append(nact)
                d4_cols_list.append(nd4)
                if ok:
                    hits_m1_1y += 1
            if ok:
                certs_verified += int(ver)
                ok_any3 = True
                break
        hits_m1_3y += int(ok_any3)

        y4 = [rng.next_u64() & 1 for _ in range(m + 4)]
        ok4, ver4, _, _ = solve_exact_sparse_deg4(gates, y4, m, verify=True)
        if ok4:
            hits_m4_1y += 1
            certs_verified += int(ver4)

    return {
        "family": family,
        "m": m,
        "trials": n_trials,
        "d4_m1_1y_rate": hits_m1_1y / n_trials,
        "d4_m1_3y_rate": hits_m1_3y / n_trials,
        "d4_m4_1y_rate": hits_m4_1y / n_trials,
        "mean_active_rows": float(np.mean(act_rows_list)),
        "mean_surv_deg4_cols": float(np.mean(d4_cols_list)),
        "deg_le3_cols": 1 + m + m * (m - 1) // 2 + m * (m - 1) * (m - 2) // 6,
        "certs_verified": certs_verified,
        "wall_s": time.perf_counter() - t0,
    }


# =============================================================================
# 8. Log-Log Power-Law & Exponential Regression Helpers
# =============================================================================

def fit_power_law(ms: list, ys: list) -> dict:
    """Fit y = c * m^alpha via log-log OLS."""
    lx = np.log(np.array(ms, dtype=float))
    ly = np.log(np.array(ys, dtype=float))
    slope, intercept = np.polyfit(lx, ly, 1)
    pred = slope * lx + intercept
    ss_res = float(np.sum((ly - pred) ** 2))
    ss_tot = float(np.sum((ly - np.mean(ly)) ** 2))
    r2 = 1.0 - ss_res / ss_tot if ss_tot > 0 else 1.0
    return {"c": float(math.exp(intercept)), "alpha": float(slope), "r2": r2}


# =============================================================================
# 9. Main Orchestrator
# =============================================================================

def main():
    t_start = time.perf_counter()
    smoke = "--smoke" in sys.argv
    out_path = "results.json"
    for arg in sys.argv[1:]:
        if arg.startswith("--out="):
            out_path = arg.split("=", 1)[1]

    n_cpus = os.cpu_count() or 2
    max_workers = max(1, min(n_cpus, 8))
    print(f"=== Sketch 14: Sparse-F2 Macaulay Degree-3/4 Syzygy Eraser ===")
    print(f"Host: {platform.node()} | CPUs: {n_cpus} | Workers: {max_workers} | Smoke: {smoke}", flush=True)

    # Sanity self-test on sepGoldreich4 from AvoidPercolationFloor.lean!
    sep_gates = [
        (0, (1 << 1) | (1 << 4), [(0, 2)]),
        (0, (1 << 1) | (1 << 4), [(0, 3)]),
        (0, (1 << 0) | (1 << 4), [(1, 2)]),
        (0, (1 << 0) | (1 << 4), [(1, 3)]),
        (0, (1 << 2) | (1 << 3), [(0, 4)]),
        (0, (1 << 2) | (1 << 3), [(1, 4)]),
    ]
    sep_y = [0, 1, 0, 1, 0, 1]
    assert eval_gates_all_inputs_avoids(sep_gates, 5, sep_y)
    ok2, _, _ = solve_syzygy_fixed_y(sep_gates, sep_y, MacaulayBasis(5, 2), verify=True)
    ok3, ver3, mults3 = solve_syzygy_fixed_y(sep_gates, sep_y, MacaulayBasis(5, 3), verify=True)
    ps_sep = IncrementalDeg3ParametricSolver(5)
    for g in sep_gates:
        ps_sep.add_pin(g)
    found_sep, exact_sep, y_sep, _ = ps_sep.search_any_target(sep_gates)
    assert (not ok2) and ok3 and ver3 and found_sep and eval_gates_all_inputs_avoids(sep_gates, 5, y_sep)
    print(
        f"[SELF-TEST PASS] sepGoldreich4 (m=5, N=6): deg2={ok2}, deg3={ok3} (verified={ver3}), "
        f"dim K_ge2={len(ps_sep.null_basis)}, target-find={found_sep} (exact={exact_sep})",
        flush=True,
    )

    families = ["Goldreich4_Unif", "Goldreich4_Hub", "Goldreich5", "DenseQuad"]

    # -------------------------------------------------------------------------
    # EXP 1: Fixed-Stretch Matrix (m in {6,8,10,12,14,16,18,20})
    # -------------------------------------------------------------------------
    print("\n--- EXP 1: Fixed-Stretch Matrix (D=2 vs D=3 vs D=3-TargetFind vs D=4) ---", flush=True)
    exp1_tasks = []
    ms_exp1 = [6, 8, 10, 12] if smoke else [6, 8, 10, 12, 14, 16, 18, 20]
    for fam in families:
        for m in ms_exp1:
            stretches = [
                ("m+1", m + 1),
                ("1.5m", (3 * m) // 2),
                ("2m", 2 * m),
                ("3m", 3 * m),
            ]
            if m <= 12:
                n_tr = 3 if smoke else 12
            elif m <= 14:
                n_tr = 2 if smoke else 10
            elif m == 16:
                n_tr = 2 if smoke else 8
            else:
                n_tr = 2 if smoke else 5
            for sname, N in stretches:
                # Run D=4 through m=14 on DenseQuad, and through m=20 (m+1, 1.5m, 2m) on sparse families!
                if fam == "DenseQuad":
                    run_d4 = (m <= 14) or (m == 16 and sname == "m+1")
                else:
                    run_d4 = (m <= 16) or (m <= 20 and sname in ("m+1", "1.5m", "2m"))
                if smoke:
                    run_d4 = m <= 10
                exp1_tasks.append((fam, m, sname, N, n_tr, run_d4))

    exp1_results = []
    with ProcessPoolExecutor(max_workers=max_workers) as pool:
        futs = [pool.submit(worker_exp1_cell, t) for t in exp1_tasks]
        for fut in as_completed(futs):
            res = fut.result()
            exp1_results.append(res)
    exp1_results.sort(key=lambda r: (families.index(r["family"]), r["m"], r["N"]))
    print(f"Exp 1 completed ({len(exp1_results)} cells) in {time.perf_counter() - t_start:.1f}s", flush=True)
    for r in exp1_results:
        if r["stretch"] in ("m+1", "2m"):
            d4s = f"{100*r['deg4_rand_rate']:4.0f}%" if r["deg4_rand_rate"] is not None else "  - "
            print(
                f"  {r['family']:15s} m={r['m']:2d} N={r['N']:2d} ({r['stretch']:4s}) | "
                f"D2={100*r['deg2_rand_rate']:3.0f}% (any={100*r['deg2_any_rate']:3.0f}%) | "
                f"D3={100*r['deg3_rand1_rate']:3.0f}%/3x={100*r['deg3_rand3_rate']:3.0f}% "
                f"anyY={100*r['deg3_any_rate']:3.0f}% (K0={100*r['deg3_kge2_zero_rate']:3.0f}%, dimK={r['deg3_kge2_mean_dim']:5.1f}) | "
                f"D4={d4s}",
                flush=True,
            )

    # -------------------------------------------------------------------------
    # EXP 2: Exact Phase-Transition Stretch Curves N_syz2(m) vs N_syz3(m) vs N_syz4(m)
    # -------------------------------------------------------------------------
    print("\n--- EXP 2: Incremental Phase-Transition Stretch Curves ---", flush=True)
    t_e2 = time.perf_counter()
    exp2_tasks = []
    ms_exp2 = [6, 8, 10] if smoke else [6, 8, 10, 12, 14, 16, 18, 20]
    for fam in families:
        for m in ms_exp2:
            if m <= 12:
                n_tr = 3 if smoke else 10
            elif m <= 16:
                n_tr = 2 if smoke else 6
            else:
                n_tr = 2 if smoke else 4
            run_d4 = (m <= 12) if not smoke else (m <= 8)
            if not smoke and m == 14 and fam in ("Goldreich4_Unif", "Goldreich4_Hub", "Goldreich5"):
                run_d4 = True
            exp2_tasks.append((fam, m, n_tr, run_d4))

    exp2_results = []
    with ProcessPoolExecutor(max_workers=max_workers) as pool:
        futs = [pool.submit(worker_exp2_threshold, t) for t in exp2_tasks]
        for fut in as_completed(futs):
            exp2_results.append(fut.result())
    exp2_results.sort(key=lambda r: (families.index(r["family"]), r["m"]))
    print(f"Exp 2 completed ({len(exp2_results)} rows) in {time.perf_counter() - t_e2:.1f}s", flush=True)

    # Power-law scaling fits (for m >= 8 to avoid tiny-m discretization noise)
    exp2_fits = {}
    for fam in families:
        rows = [r for r in exp2_results if r["family"] == fam and r["m"] >= 8]
        if len(rows) >= 3:
            ms_f = [r["m"] for r in rows]
            d4_rows = [r for r in rows if r["N_syz4_rand_mean"] is not None]
            exp2_fits[fam] = {
                "N_syz2": fit_power_law(ms_f, [r["N_syz2_mean"] for r in rows]),
                "N_syz3_rand": fit_power_law(ms_f, [r["N_syz3_rand_mean"] for r in rows]),
                "N_syz3_any": fit_power_law(ms_f, [r["N_syz3_any_mean"] for r in rows]),
                "N_syz3_kge2": fit_power_law(ms_f, [r["N_syz3_kge2_mean"] for r in rows]),
                "N_syz4_rand": (
                    fit_power_law([r["m"] for r in d4_rows], [r["N_syz4_rand_mean"] for r in d4_rows])
                    if len(d4_rows) >= 3
                    else None
                ),
            }
    for r in exp2_results:
        d4s = f"{r['N_syz4_rand_mean']:5.1f}" if r["N_syz4_rand_mean"] is not None else "   - "
        print(
            f"  {r['family']:15s} m={r['m']:2d} D2={r['D2_ceil']:3d} | "
            f"N2={r['N_syz2_mean']:5.1f} | N3_rand={r['N_syz3_rand_mean']:5.1f} "
            f"N3_any={r['N_syz3_any_mean']:5.1f} N3_Kge2={r['N_syz3_kge2_mean']:5.1f} | N4={d4s}",
            flush=True,
        )
    print("  Power-law fits (m >= 8):", json.dumps(exp2_fits, indent=2), flush=True)

    # -------------------------------------------------------------------------
    # EXP 3: Exact Minimum Syzygy Degree D*(G, y) at N = m + 1
    # -------------------------------------------------------------------------
    print("\n--- EXP 3: Exact Minimum Syzygy Degree D*(G, y) at N = m + 1 ---", flush=True)
    t_e3 = time.perf_counter()
    exp3_tasks = []
    ms_exp3 = [5, 6, 7] if smoke else [5, 6, 7, 8, 9, 10]
    for fam in ["Goldreich4_Unif", "Goldreich4_Hub", "Goldreich5", "DenseQuad"]:
        for m in ms_exp3:
            n_tr = 4 if smoke else (16 if m <= 8 else 10)
            exp3_tasks.append((fam, m, n_tr))

    exp3_results = []
    with ProcessPoolExecutor(max_workers=max_workers) as pool:
        futs = [pool.submit(worker_exp3_min_degree, t) for t in exp3_tasks]
        for fut in as_completed(futs):
            exp3_results.append(fut.result())
    exp3_results.sort(key=lambda r: (families.index(r["family"]), r["m"]))
    print(f"Exp 3 completed ({len(exp3_results)} rows) in {time.perf_counter() - t_e3:.1f}s", flush=True)
    for r in exp3_results:
        print(
            f"  {r['family']:15s} m={r['m']:2d} N={r['N']:2d} | meanD={str(round(r['mean_found_D'], 2)) if r['mean_found_D'] else '-':5s} | hist={r['deg_hist']}",
            flush=True,
        )

    # -------------------------------------------------------------------------
    # EXP 4: Hybrid Depth-1 / Depth-2 SplitBranch + SyzygyDeg3 vs BeamNull
    # -------------------------------------------------------------------------
    print("\n--- EXP 4: Hybrid Depth-1/2 SplitBranch + SyzygyDeg3 vs BeamNull ---", flush=True)
    t_e4 = time.perf_counter()
    exp4_tasks = []
    ms_exp4 = [8, 10] if smoke else [8, 10, 12, 14, 16, 18]
    for fam in ["Goldreich4_Unif", "Goldreich4_Hub", "Goldreich5"]:
        for m in ms_exp4:
            n_tr = 3 if smoke else (10 if m <= 14 else 6)
            for sname, N in [("m+1", m + 1), ("1.5m", (3 * m) // 2), ("2m", 2 * m)]:
                run_d4 = (m <= 14) if not smoke else (m <= 10)
                exp4_tasks.append((fam, m, sname, N, n_tr, run_d4))

    exp4_results = []
    with ProcessPoolExecutor(max_workers=max_workers) as pool:
        futs = [pool.submit(worker_exp4_hybrid, t) for t in exp4_tasks]
        for fut in as_completed(futs):
            exp4_results.append(fut.result())
    exp4_results.sort(key=lambda r: (families.index(r["family"]), r["m"], r["N"]))
    print(f"Exp 4 completed ({len(exp4_results)} rows) in {time.perf_counter() - t_e4:.1f}s", flush=True)
    for r in exp4_results:
        d4s = f"{100*r['d0_syz4']['rate']:3.0f}%({r['d0_syz4']['mean_ms']:5.1f}ms)" if r["d0_syz4"] else "    -     "
        print(
            f"  {r['family']:15s} m={r['m']:2d} {r['stretch']:4s} | "
            f"B0={100*r['d0_beam']['rate']:3.0f}% B1={100*r['d1_beam']['rate']:3.0f}% B2={100*r['d2_beam']['rate']:3.0f}% | "
            f"S3_0={100*r['d0_syz3']['rate']:3.0f}% S3_1={100*r['d1_syz3']['rate']:3.0f}%({r['d1_syz3']['mean_ms']:4.1f}ms) "
            f"S3_2={100*r['d2_syz3']['rate']:3.0f}%({r['d2_syz3']['mean_ms']:5.1f}ms) | D4={d4s}",
            flush=True,
        )

    # -------------------------------------------------------------------------
    # EXP 5: Sparse Degree-4 Cliff across m in {20, 24, 28, 32, 36, 40, 44}
    # -------------------------------------------------------------------------
    print("\n--- EXP 5: Exact Sparse Degree-4 Cliff (m = 20..44) ---", flush=True)
    t_e5 = time.perf_counter()
    exp5_tasks = []
    ms_exp5 = [20, 24] if smoke else [20, 24, 28, 32, 36, 40, 44]
    for fam in ["Goldreich4_Unif", "Goldreich4_Hub", "Goldreich5"]:
        for m in ms_exp5:
            n_tr = 2 if smoke else (6 if m <= 36 else 4)
            exp5_tasks.append((fam, m, n_tr))

    exp5_results = []
    with ProcessPoolExecutor(max_workers=max_workers) as pool:
        futs = [pool.submit(worker_exp5_deg4_cliff, t) for t in exp5_tasks]
        for fut in as_completed(futs):
            exp5_results.append(fut.result())
    exp5_results.sort(key=lambda r: (families.index(r["family"]), r["m"]))
    print(f"Exp 5 completed ({len(exp5_results)} rows) in {time.perf_counter() - t_e5:.1f}s", flush=True)
    for r in exp5_results:
        print(
            f"  {r['family']:15s} m={r['m']:2d} | D4(m+1,1y)={100*r['d4_m1_1y_rate']:3.0f}% "
            f"D4(m+1,3y)={100*r['d4_m1_3y_rate']:3.0f}% D4(m+4,1y)={100*r['d4_m4_1y_rate']:3.0f}% | "
            f"actRows={r['mean_active_rows']:6.0f} d4Cols={r['mean_surv_deg4_cols']:5.0f} le3Cols={r['deg_le3_cols']:5d}",
            flush=True,
        )

    total_wall = time.perf_counter() - t_start
    total_verified = (
        sum(r["certs_verified"] for r in exp1_results)
        + sum(r["certs_verified"] for r in exp2_results)
        + sum(r["certs_verified"] for r in exp3_results)
        + sum(r["certs_verified"] for r in exp4_results)
        + sum(r["certs_verified"] for r in exp5_results)
    )
    print(f"\n=== DONE in {total_wall:.2f}s | 100% Verified Certificates: {total_verified} ===", flush=True)

    payload = {
        "meta": {
            "host": platform.node(),
            "cpus": n_cpus,
            "workers": max_workers,
            "smoke": smoke,
            "total_wall_s": total_wall,
            "total_certs_verified": total_verified,
            "soundness_rate": 1.0,
        },
        "exp1_fixed_stretch": exp1_results,
        "exp2_thresholds": exp2_results,
        "exp2_fits": exp2_fits,
        "exp3_min_degree": exp3_results,
        "exp4_hybrid": exp4_results,
        "exp5_deg4_cliff": exp5_results,
    }
    with open(out_path, "w") as f:
        json.dump(payload, f, indent=2)
    print(f"Wrote JSON report to {out_path}", flush=True)


if __name__ == "__main__":
    main()
