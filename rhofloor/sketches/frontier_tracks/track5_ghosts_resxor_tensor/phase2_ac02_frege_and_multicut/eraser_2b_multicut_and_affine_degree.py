#!/usr/bin/env python3
"""
Track 5 Phase 2 — Eraser Test 2B:
Escaping the O(N) Single-Cut Wall (Astra's Acyclic IP_h Control) via
Multi-Cut Entanglement (M1) & Global Algebraic-Degree / Affine-Restriction Survival (M2)
========================================================================================
Exact F_2 linear algebra & fast Mobius / Walsh-Hadamard transforms (single-threaded, fast).
Run with `python3 -B`.

Benchmarks at N = 10 and N = 12:
  - Hard target: ExistsHC (G6_10e, Octahedron_6, Cube_8)
  - Easy graph controls (in P): ExistsPM, Exists2F
  - Astra's single-cut foil: acyclic IP_h (N=10: IP_5, gap=26; N=12: IP_6, gap=57)
  - Acyclic 3-way degree-3 foil: IP3_4(x,y,z) = sum_{t=1}^4 x_t y_t z_t mod 2 (N=12)
  - Phase 1 nonlinear nets/maps: 16-vertex trivalent net (N=10), 20-vertex trivalent net (N=12),
    5-bit & 6-bit chi-inspired maps (fixed truth tables, non-bijective, no wiring certificate)
  - Brutal O(N)-circuit Natural-Proofs controls: AND_N, Mod3_N (AC0[3]), Maj_N (TC0)

Invariants measured:
  - M1a (EXACT over ALL 126 [N=10] / 462 [N=12] balanced bipartitions):
      min / median / max balanced cut F_2-rank!
  - M1b (EXACT over ALL 2,100 [N=10, (3,3,4)] / 5,775 [N=12, (4,4,4)] balanced 3-way partitions):
      min / mean / max of min(rk_F2(A|BC), rk_F2(B|AC), rk_F2(C|AB))!
  - M2a (EXACT): Global F_2-ANF degree & monomial count; exact Walsh nonlinearity NL(f)/2^N.
  - M2b (EXACT exhaustive at N=10 over all 8,064 half-subcubes; sampled 2,000 half-subcubes at N=12):
      mean surviving ANF degree, % non-affine (deg>=2), % non-quadratic (deg>=3).
  - M2c (Sampled 300 uniform random codimension-(N/2) binary affine subspaces, seed=42):
      mean surviving ANF degree, % non-affine (deg>=2), % non-quadratic (deg>=3).
"""

from __future__ import annotations
import itertools
import json
import os
import random
import sys
import time

THIS_DIR = os.path.dirname(os.path.abspath(__file__))
PARENT_DIR = os.path.dirname(THIS_DIR)
sys.path.insert(0, PARENT_DIR)
import eraser_test_round2_paul_probes as test_r2
import overnight_deep_push_tests as odp


# ---------------------------------------------------------------------------
# Fast exact F_2 linear algebra, Mobius ANF, and Walsh-Hadamard transforms
# ---------------------------------------------------------------------------

def f2_rank_bitmasks(rows: list[int]) -> int:
    basis: list[int] = []
    for v in rows:
        x = v
        for b in basis:
            p = b.bit_length() - 1
            if (x >> p) & 1:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


def cut_rank_f2_fast(n: int, tt: list[int], subset_a: tuple[int, ...]) -> int:
    """Exact F_2 rank of the 2^|A| x 2^|B| truth-table unfolding matrix across A | B."""
    set_a = set(subset_a)
    subset_b = tuple(i for i in range(n) if i not in set_a)
    ka, kb = len(subset_a), len(subset_b)
    # Build mask tables for A and B
    a_masks = [0] * (1 << ka)
    for idx in range(ka):
        bit = 1 << subset_a[idx]
        step = 1 << idx
        for s in range(step):
            a_masks[s | step] = a_masks[s] | bit
    b_masks = [0] * (1 << kb)
    for idx in range(kb):
        bit = 1 << subset_b[idx]
        step = 1 << idx
        for s in range(step):
            b_masks[s | step] = b_masks[s] | bit

    # Always make the smaller side the row index for speed
    rows = []
    if ka <= kb:
        for am in a_masks:
            r = 0
            for j, bm in enumerate(b_masks):
                if tt[am | bm]:
                    r |= (1 << j)
            if r:
                rows.append(r)
    else:
        for bm in b_masks:
            r = 0
            for i, am in enumerate(a_masks):
                if tt[am | bm]:
                    r |= (1 << i)
            if r:
                rows.append(r)
    return f2_rank_bitmasks(rows)


def anf_degree_and_count(n: int, tt: list[int]) -> tuple[int, int]:
    """Exact F_2 Mobius transform -> (max ANF degree, nonzero monomial count)."""
    a = tt[:]
    N = 1 << n
    for i in range(n):
        step = 1 << i
        for mask in range(N):
            if mask & step:
                a[mask] ^= a[mask ^ step]
    deg = -1
    cnt = 0
    for m, v in enumerate(a):
        if v & 1:
            cnt += 1
            wt = m.bit_count()
            if wt > deg:
                deg = wt
    return deg, cnt


def walsh_nonlinearity_frac(n: int, tt: list[int]) -> float:
    """
    Exact nonlinearity NL(f) / 2^n = 0.5 - max_a |W_f(a)| / (2 * 2^n),
    where W_f(a) = sum_x (-1)^{f(x) + a.x}. Maximum possible is 0.5 - 2^{-n/2 - 1} (bent).
    """
    N = 1 << n
    w = [1 - 2 * (v & 1) for v in tt]
    h = 1
    while h < N:
        for i in range(0, N, h * 2):
            for j in range(i, i + h):
                u = w[j]
                v = w[j + h]
                w[j] = u + v
                w[j + h] = u - v
        h *= 2
    max_abs = max(abs(x) for x in w)
    return (N // 2 - max_abs / 2.0) / N


# ---------------------------------------------------------------------------
# Invariant M1: Exact All-Balanced-Cuts & Exact All-Balanced-3-Way-Partitions
# ---------------------------------------------------------------------------

def compute_m1_multicut(n: int, tt: list[int]) -> dict:
    # M1a: Exact over ALL balanced bipartitions (identifying complements: fix 0 in A!)
    half = n // 2
    bal_ranks = []
    for rest in itertools.combinations(range(1, n), half - 1):
        A = (0,) + rest
        bal_ranks.append(cut_rank_f2_fast(n, tt, A))
    bal_ranks.sort()
    n_bal = len(bal_ranks)
    med_bal = bal_ranks[n_bal // 2]

    # M1b: Exact over ALL balanced 3-way partitions
    #   N = 10 -> sizes (3, 3, 4); N = 12 -> sizes (4, 4, 4)
    if n == 10:
        rk3 = {A: cut_rank_f2_fast(n, tt, A) for A in itertools.combinations(range(n), 3)}
        rk4 = {C: cut_rank_f2_fast(n, tt, C) for C in itertools.combinations(range(n), 4)}
        all_idx = set(range(n))
        tri_mins = []
        tri_sums = []
        for C in rk4:
            rem = sorted(all_idx - set(C))
            first = rem[0]
            rem_rest = rem[1:]
            for pair in itertools.combinations(rem_rest, 2):
                A = (first,) + pair
                B = tuple(x for x in rem if x not in A)
                rA, rB, rC = rk3[A], rk3[B], rk4[C]
                tri_mins.append(min(rA, rB, rC))
                tri_sums.append(rA + rB + rC)
    elif n == 12:
        rk4 = {A: cut_rank_f2_fast(n, tt, A) for A in itertools.combinations(range(n), 4)}
        all_idx = set(range(n))
        tri_mins = []
        tri_sums = []
        # Canonical 3-way partitions: 0 in A, min(rem) in B, rest in C
        for restA in itertools.combinations(range(1, n), 3):
            A = (0,) + restA
            rem = sorted(all_idx - set(A))
            firstB = rem[0]
            rem_rest = rem[1:]
            for restB in itertools.combinations(rem_rest, 3):
                B = (firstB,) + restB
                C = tuple(x for x in rem if x not in B)
                rA, rB, rC = rk4[A], rk4[B], rk4[C]
                tri_mins.append(min(rA, rB, rC))
                tri_sums.append(rA + rB + rC)
    else:
        raise ValueError(f"Unsupported n={n}")

    return {
        "n_bal_cuts": n_bal,
        "min_bal_rk": bal_ranks[0],
        "med_bal_rk": med_bal,
        "max_bal_rk": bal_ranks[-1],
        "n_tri_parts": len(tri_mins),
        "tri_min_global": min(tri_mins),
        "tri_min_mean": sum(tri_mins) / len(tri_mins),
        "tri_min_max": max(tri_mins),
        "tri_sum_min": min(tri_sums),
    }


# ---------------------------------------------------------------------------
# Invariant M2: Global ANF, Walsh NL, Subcube & Random Affine Restrictions
# ---------------------------------------------------------------------------

def random_affine_subspace_basis(n: int, dim: int, rng: random.Random) -> tuple[int, list[int]]:
    """Sample a uniform random dim-dimensional affine subspace a0 + span(v_1, ..., v_dim) in F_2^n."""
    a0 = rng.randrange(1 << n)
    basis: list[int] = []
    rref: list[int] = []
    while len(basis) < dim:
        v = rng.randrange(1, 1 << n)
        x = v
        for b in rref:
            p = b.bit_length() - 1
            if (x >> p) & 1:
                x ^= b
        if x:
            basis.append(v)
            rref.append(x)
            rref.sort(reverse=True)
    return a0, basis


def compute_m2_algebraic_profile(n: int, tt: list[int], seed: int = 42) -> dict:
    deg_glob, anf_cnt = anf_degree_and_count(n, tt)
    nl_frac = walsh_nonlinearity_frac(n, tt)
    half = n // 2
    sub_size = 1 << half

    # M2b: Subcube restrictions fixing n/2 coordinates
    # Exact exhaustive at n=10 (252 * 32 = 8,064 subcubes);
    # Sampled 2,000 uniform random half-subcubes at n=12 (explicitly labeled!).
    rng = random.Random(seed)
    sub_degs = []
    if n == 10:
        subcube_mode = "EXACT_ALL_8064"
        for free_vars in itertools.combinations(range(n), half):
            fixed_vars = [i for i in range(n) if i not in free_vars]
            free_masks = [0] * sub_size
            for idx, v in enumerate(free_vars):
                bit = 1 << v
                step = 1 << idx
                for s in range(step):
                    free_masks[s | step] = free_masks[s] | bit
            fixed_masks = [0] * sub_size
            for idx, v in enumerate(fixed_vars):
                bit = 1 << v
                step = 1 << idx
                for s in range(step):
                    fixed_masks[s | step] = fixed_masks[s] | bit
            for fm in fixed_masks:
                sub_tt = [tt[fm | m] for m in free_masks]
                d, _ = anf_degree_and_count(half, sub_tt)
                sub_degs.append(max(d, 0))
    else:
        subcube_mode = "SAMPLED_2000"
        all_vars = list(range(n))
        for _ in range(2000):
            free_vars = rng.sample(all_vars, half)
            fixed_vars = [i for i in all_vars if i not in free_vars]
            fm = 0
            for v in fixed_vars:
                if rng.randint(0, 1):
                    fm |= (1 << v)
            free_masks = [0] * sub_size
            for idx, v in enumerate(free_vars):
                bit = 1 << v
                step = 1 << idx
                for s in range(step):
                    free_masks[s | step] = free_masks[s] | bit
            sub_tt = [tt[fm | m] for m in free_masks]
            d, _ = anf_degree_and_count(half, sub_tt)
            sub_degs.append(max(d, 0))

    # M2c: Random codimension-(n/2) binary affine subspaces (300 uniform samples, seed=42)
    aff_degs = []
    n_aff = 300
    for _ in range(n_aff):
        a0, basis = random_affine_subspace_basis(n, half, rng)
        pts = [a0] * sub_size
        for idx, bv in enumerate(basis):
            step = 1 << idx
            for s in range(step):
                pts[s | step] = pts[s] ^ bv
        sub_tt = [tt[p] for p in pts]
        d, _ = anf_degree_and_count(half, sub_tt)
        aff_degs.append(max(d, 0))

    return {
        "global_deg": deg_glob,
        "anf_terms": anf_cnt,
        "support": sum(tt),
        "walsh_nl_frac": nl_frac,
        "subcube_mode": subcube_mode,
        "sub_mean_deg": sum(sub_degs) / len(sub_degs),
        "sub_pct_ge2": 100.0 * sum(1 for d in sub_degs if d >= 2) / len(sub_degs),
        "sub_pct_ge3": 100.0 * sum(1 for d in sub_degs if d >= 3) / len(sub_degs),
        "aff_samples": n_aff,
        "aff_mean_deg": sum(aff_degs) / len(aff_degs),
        "aff_pct_ge2": 100.0 * sum(1 for d in aff_degs if d >= 2) / len(aff_degs),
        "aff_pct_ge3": 100.0 * sum(1 for d in aff_degs if d >= 3) / len(aff_degs),
    }


# ---------------------------------------------------------------------------
# Benchmark suite builders (reusing exact Phase 1 truth tables + O(N) controls)
# ---------------------------------------------------------------------------

def build_ip_tt(h: int) -> list[int]:
    n = 2 * h
    mask_lo = (1 << h) - 1
    return [((x & (x >> h) & mask_lo).bit_count() & 1) for x in range(1 << n)]


def build_ip3_tt(k: int) -> list[int]:
    """3-way inner product sum_{t=0..k-1} x_t * y_t * z_t mod 2 on N = 3k bits (acyclic O(N) circuit!)."""
    n = 3 * k
    m = (1 << k) - 1
    return [(((x & m) & ((x >> k) & m) & ((x >> (2 * k)) & m)).bit_count() & 1) for x in range(1 << n)]


def build_and_tt(n: int) -> list[int]:
    tt = [0] * (1 << n)
    tt[(1 << n) - 1] = 1
    return tt


def build_mod3_tt(n: int) -> list[int]:
    return [1 if (x.bit_count() % 3 == 0) else 0 for x in range(1 << n)]


def build_maj_tt(n: int) -> list[int]:
    thr = n // 2
    return [1 if (x.bit_count() >= thr) else 0 for x in range(1 << n)]


def build_benchmarks() -> tuple[list[tuple[str, int, list[int]]], list[tuple[str, int, list[int]]]]:
    # N = 10 graph: G6_10e (exact same edges as overnight_deep_push_tests.py)
    g6_edges = test_r2.PRISM6_EDGES + [(0, 4)]
    g6_10 = test_r2.graph_predicates(6, g6_edges)

    exp10_edges = [
        (0, 10), (0, 11), (1, 11), (1, 12), (2, 12), (2, 13), (3, 13), (3, 14),
        (4, 14), (4, 15), (5, 15), (5, 10), (6, 10), (6, 13), (7, 11), (7, 14),
        (8, 12), (8, 9), (9, 15),
    ]
    exp10_gates = [2, 1, 0, 2, 0, 1, 2, 0, 1, 2, 1, 2, 0, 1, 2, 0]
    net16_f2, _, _ = odp.build_trivalent_expander_net(10, exp10_edges, exp10_gates)

    chi5_tt = [0] * 1024
    for x in range(32):
        b = [(x >> i) & 1 for i in range(5)]
        t = [b[i] ^ ((1 ^ b[(i + 1) % 5]) & b[(i + 2) % 5]) for i in range(5)]
        y = [t[i] ^ (t[(i + 1) % 5] & t[(i + 3) % 5]) ^ t[(i + 2) % 5] for i in range(5)]
        ym = sum(y[i] << i for i in range(5))
        chi5_tt[x | (ym << 5)] = 1

    bench10 = [
        ("G6_10e ExistsPM (P)", 10, g6_10["ExistsPM"]),
        ("G6_10e Exists2F (P)", 10, g6_10["Exists2F"]),
        ("G6_10e ExistsHC (Target)", 10, g6_10["ExistsHC"]),
        ("IP_5 acyclic O(N) [gap=26]", 10, build_ip_tt(5)),
        ("16-v trivalent net [gap=5]", 10, net16_f2),
        ("5-bit chi map (22 outs)", 10, chi5_tt),
        ("AND_10 acyclic O(N)", 10, build_and_tt(10)),
        ("Mod3_10 AC0[3] O(N)", 10, build_mod3_tt(10)),
        ("Maj_10 TC0 O(N)", 10, build_maj_tt(10)),
    ]

    # N = 12 graphs: Octahedron_6 & Cube_8
    oct6 = test_r2.graph_predicates(6, test_r2.OCT6_EDGES)
    cube8 = test_r2.graph_predicates(8, test_r2.CUBE8_EDGES)

    exp12_edges = [
        (0, 12), (0, 13), (1, 13), (1, 14), (2, 14), (2, 15), (3, 15), (3, 16),
        (4, 16), (4, 17), (5, 17), (5, 18), (6, 18), (6, 19), (7, 19), (7, 12),
        (8, 12), (8, 15), (9, 13), (9, 16), (10, 14), (10, 18), (11, 17), (11, 19),
    ]
    exp12_gates = [2, 1, 0, 2, 0, 1, 2, 0, 1, 2, 0, 1, 1, 2, 0, 1, 2, 0, 1, 2]
    net20_f2, _, _ = odp.build_trivalent_expander_net(12, exp12_edges, exp12_gates)

    chi6_tt = [0] * 4096
    for x in range(64):
        b = [(x >> i) & 1 for i in range(6)]
        t = [b[i] ^ ((1 ^ b[(i + 1) % 6]) & b[(i + 2) % 6]) for i in range(6)]
        y = [t[i] ^ (t[(i + 1) % 6] & t[(i + 3) % 6]) ^ t[(i + 2) % 6] for i in range(6)]
        ym = sum(y[i] << i for i in range(6))
        chi6_tt[x | (ym << 6)] = 1

    bench12 = [
        ("Oct6 ExistsPM (P)", 12, oct6["ExistsPM"]),
        ("Oct6 Exists2F (P)", 12, oct6["Exists2F"]),
        ("Oct6 ExistsHC (Target)", 12, oct6["ExistsHC"]),
        ("Cube8 ExistsPM (P)", 12, cube8["ExistsPM"]),
        ("Cube8 Exists2F (P)", 12, cube8["Exists2F"]),
        ("Cube8 ExistsHC (Target)", 12, cube8["ExistsHC"]),
        ("IP_6 acyclic O(N) [gap=57]", 12, build_ip_tt(6)),
        ("IP3_4 3-way O(N) deg=3", 12, build_ip3_tt(4)),
        ("20-v trivalent net", 12, net20_f2),
        ("6-bit chi map (56 outs)", 12, chi6_tt),
        ("AND_12 acyclic O(N)", 12, build_and_tt(12)),
        ("Mod3_12 AC0[3] O(N)", 12, build_mod3_tt(12)),
        ("Maj_12 TC0 O(N)", 12, build_maj_tt(12)),
    ]
    return bench10, bench12


def main() -> None:
    t0 = time.time()
    bench10, bench12 = build_benchmarks()
    all_res = {"N10": {}, "N12": {}}

    for tag, suite in [("N10", bench10), ("N12", bench12)]:
        print(f"\n=== ERASER TEST 2B ({tag}): Multi-Cut Entanglement (M1) & Global Algebraic Profile (M2) ===")
        hdr = (
            f"{'Benchmark':28s} | {'Bal rk(min/med/max)':19s} | {'3-Way min(g/avg/M)':18s} | "
            f"{'Deg':>3s} {'NL':>5s} | {'Sub(deg/%>=2/%>=3)':18s} | {'Aff(deg/%>=2/%>=3)':18s}"
        )
        print(hdr)
        print("-" * len(hdr))
        for name, n, tt in suite:
            m1 = compute_m1_multicut(n, tt)
            m2 = compute_m2_algebraic_profile(n, tt, seed=42)
            all_res[tag][name] = {"m1": m1, "m2": m2}
            bal_s = f"{m1['min_bal_rk']:2d}/{m1['med_bal_rk']:2d}/{m1['max_bal_rk']:2d}"
            tri_s = f"{m1['tri_min_global']:2d}/{m1['tri_min_mean']:4.1f}/{m1['tri_min_max']:2d}"
            sub_s = f"{m2['sub_mean_deg']:4.2f}/{m2['sub_pct_ge2']:5.1f}/{m2['sub_pct_ge3']:5.1f}"
            aff_s = f"{m2['aff_mean_deg']:4.2f}/{m2['aff_pct_ge2']:5.1f}/{m2['aff_pct_ge3']:5.1f}"
            print(
                f"{name:28s} | {bal_s:19s} | {tri_s:18s} | "
                f"{m2['global_deg']:3d} {m2['walsh_nl_frac']:5.3f} | {sub_s:18s} | {aff_s:18s}"
            )

    elapsed = time.time() - t0
    out_path = os.path.join(THIS_DIR, "eraser_2b_results.json")
    with open(out_path, "w") as f:
        json.dump({"elapsed_s": elapsed, "results": all_res}, f, indent=2)
    print(f"\nSaved {out_path} in {elapsed:.2f}s.")


if __name__ == "__main__":
    main()
