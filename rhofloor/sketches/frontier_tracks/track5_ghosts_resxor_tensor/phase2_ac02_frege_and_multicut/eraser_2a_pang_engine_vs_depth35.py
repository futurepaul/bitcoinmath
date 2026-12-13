#!/usr/bin/env python3
"""
Track 5 Phase 2 — Eraser Test 2A:
Dissecting Pang's Common-Multiplier Engine on Res(XOR) [r=1] & Res(PC_2) [r=2]
vs. Where It Breaks on Depth-3.5 AC0[2]-Frege (DNF(PC_b) = OR-AND-XOR-AND[b])
==============================================================================
Exact F_2 polynomial arithmetic (no floats in any algebraic computation).
Single-threaded, fast (< 10s), run with `python3 -B`.

Tests:
  1. Exact multilinear Polynomial Calculus (PC) quotient spaces V_D = F_2[x]_{<=D} / I_{<=D}
     across easy controls (Tseitin_K4, Tseitin_Tri_o_IP1) and hard small instances
     (PHP_3^2, Goldreich4_m5/m6/m7/m8).
  2. Exact Razborov-Smolensky (RS) approximation statistics (degree, false-negative rate,
     false-positive rate) comparing:
       - Level 1: Res(XOR)       [OR of width-w linear equations, r=1]
       - Level 2: Res(PC_2)      [OR of width-w quadratic equations, r=2]
       - Level 3: Depth-3.5 DNF(PC_b) [OR of W AND-terms of M deg-b equations, b=1,2]
     Demonstrating concretely:
       (a) Why Level 1 -> Level 2 keeps 0% false negatives and exact 2^{-t} error (paying only
           a linear factor r in degree: r*t);
       - (b) Why Level 3 (DNF(PC_b)) suffers BOTH multiplicative degree blowup (b * t1 * t2)
             AND catastrophic loss of one-sided exactness (false negatives ~ 1 - (1 - 2^{-t1})^W
             unless t1 > log2(W))!
  3. Live miniature Pang Common-Multiplier Engine inside V_D = F_2[x]_{<=D} / I_{<=D} of
     our highest-PC-degree small Goldreich4 instance:
       - Exact multiplication-map rank ratio rk(M_E : V_{D0} -> V_D) / dim(V_{D0}) for
         Level-1 (r=1), Level-2 (r=2), and Level-3 (2-level RS) error witnesses at fixed
         PC degree budget D!
       - Exact common-multiplier survival: dim(bigcap_{u=1}^S ker(M_{E_u})) as S grows,
         showing exact degree-budget exhaustion when moving from 1-level to 2-level RS!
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
import eraser_test_a_resxor_ghosts as test_a


# ---------------------------------------------------------------------------
# Fast bitmask multilinear polynomial arithmetic over F_2 (n <= 10)
# A multilinear polynomial is represented as a set/int bitmask of monomials,
# OR as a Python int where bit `m` is the coefficient of monomial x^m (m in 0..2^n-1).
# ---------------------------------------------------------------------------

def eval_poly_all(n: int, poly_bits: int) -> list[int]:
    """Evaluate multilinear polynomial (bitmask over 0..2^n-1) on all x in 0..2^n-1 via SOS."""
    N = 1 << n
    a = [(poly_bits >> m) & 1 for m in range(N)]
    for i in range(n):
        step = 1 << i
        for mask in range(N):
            if mask & step:
                a[mask] ^= a[mask ^ step]
    return a


def truth_table_to_anf_bits(n: int, tt: list[int]) -> int:
    """Fast Mobius transform over F_2: truth table -> multilinear ANF bitmask."""
    a = tt[:]
    N = 1 << n
    for i in range(n):
        step = 1 << i
        for mask in range(N):
            if mask & step:
                a[mask] ^= a[mask ^ step]
    bits = 0
    for m, v in enumerate(a):
        if v & 1:
            bits |= (1 << m)
    return bits


def poly_deg(poly_bits: int) -> int:
    if poly_bits == 0:
        return -1
    d = 0
    x = poly_bits
    while x:
        lsb = x & -x
        m = lsb.bit_length() - 1
        wt = m.bit_count()
        if wt > d:
            d = wt
        x ^= lsb
    return d


def poly_mul_ml(n: int, a_bits: int, b_bits: int) -> int:
    """Exact multilinear multiplication mod (x_i^2 + x_i) via truth-table AND + Mobius."""
    if a_bits == 0 or b_bits == 0:
        return 0
    ea = eval_poly_all(n, a_bits)
    eb = eval_poly_all(n, b_bits)
    return truth_table_to_anf_bits(n, [ea[i] & eb[i] for i in range(1 << n)])


def poly_mul_var_ml(poly_bits: int, var_idx: int) -> int:
    """Multiply multilinear poly by x_{var_idx} mod (x_i^2 + x_i)."""
    res = 0
    bit = 1 << var_idx
    x = poly_bits
    while x:
        lsb = x & -x
        m = lsb.bit_length() - 1
        res ^= (1 << (m | bit))
        x ^= lsb
    return res


def rref_basis_ints(vecs: list[int]) -> list[int]:
    """Exact F_2 RREF basis of integer bitmask vectors (pivots strictly decreasing)."""
    basis: list[int] = []
    for v in vecs:
        x = v
        for b in basis:
            p = b.bit_length() - 1
            if (x >> p) & 1:
                x ^= b
        if x:
            p = x.bit_length() - 1
            basis = [b ^ x if ((b >> p) & 1) else b for b in basis]
            basis.append(x)
            basis.sort(reverse=True)
    return basis


def reduce_mod_basis(v: int, basis: list[int]) -> int:
    x = v
    for b in basis:
        p = b.bit_length() - 1
        if (x >> p) & 1:
            x ^= b
    return x


def compute_pc_ideal_degree_D(n: int, axiom_polys: list[int], D: int) -> tuple[list[int], list[int]]:
    """
    Exact multilinear PC derivable subspace I_{<=D} inside F_2[x]_{<=D}^{ML}:
    Starts with all axioms of deg <= D, repeatedly closes under F_2 linear combinations
    and multiplication by x_i whenever resulting multilinear degree <= D.
    Returns (basis_of_I_D, monomials_of_deg_le_D).
    """
    mons_D = sorted(
        [m for m in range(1 << n) if m.bit_count() <= D],
        key=lambda m: (m.bit_count(), m),
    )
    mon_to_idx = {m: idx for idx, m in enumerate(mons_D)}

    def compress(p_bits: int) -> int:
        out = 0
        x = p_bits
        while x:
            lsb = x & -x
            m = lsb.bit_length() - 1
            out |= (1 << mon_to_idx[m])
            x ^= lsb
        return out

    def decompress(c_bits: int) -> int:
        out = 0
        x = c_bits
        while x:
            lsb = x & -x
            idx = lsb.bit_length() - 1
            out |= (1 << mons_D[idx])
            x ^= lsb
        return out

    basis: list[int] = []
    queue: list[int] = []

    def try_add(p_bits: int) -> None:
        if p_bits == 0 or poly_deg(p_bits) > D:
            return
        c = compress(p_bits)
        red = reduce_mod_basis(c, basis)
        if red:
            p = red.bit_length() - 1
            # Update basis in place
            for k in range(len(basis)):
                if (basis[k] >> p) & 1:
                    basis[k] ^= red
            basis.append(red)
            basis.sort(reverse=True)
            queue.append(decompress(red))

    for ax in axiom_polys:
        try_add(ax)

    head = 0
    while head < len(queue):
        cur = queue[head]
        head += 1
        # Wait: in multilinear PC, x_i * cur can drop or raise degree, or stay <= D.
        # In standard PC degree D, a rule x_i * p is allowed if deg(p) < D (Wait: multiplying
        # a degree-D poly by a variable ALREADY present in every deg-D monomial keeps deg <= D,
        # which in formal PC uses deg <= D+1 via x_i^2-x_i. Standard multilinear PC allows
        # multiplying any p of degree <= D-1 by any x_i!).
        if poly_deg(cur) < D:
            for v in range(n):
                prod = poly_mul_var_ml(cur, v)
                if poly_deg(prod) <= D:
                    try_add(prod)

    return basis, mons_D


# ---------------------------------------------------------------------------
# Small UNSAT benchmark constructors (multilinear axiom polynomials in F_2[x])
# ---------------------------------------------------------------------------

def build_tseitin_k4() -> tuple[int, list[int]]:
    """Tseitin on K4 (6 edges, 4 vertices, charge (1,0,0,0) -> UNSAT, PC deg 1)."""
    edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    charges = [1, 0, 0, 0]
    axioms = []
    for v in range(4):
        p = charges[v]
        for ei, (a, b) in enumerate(edges):
            if a == v or b == v:
                p ^= (1 << (1 << ei))
        axioms.append(p)
    return 6, axioms


def build_tseitin_triangle_ip1() -> tuple[int, list[int]]:
    """
    Tseitin on triangle (3 edges) lifted by IP_1(u_e, v_e) = u_e * v_e (n = 6 vars):
      u0*v0 + u1*v1 = 0,  u1*v1 + u2*v2 = 0,  u2*v2 + u0*v0 + 1 = 0.
    UNSAT! No linear refutation (PC deg 1 impossible), trivial PC deg 2 (sum of 3 axioms = 1).
    """
    e0 = 1 << ((1 << 0) | (1 << 1))
    e1 = 1 << ((1 << 2) | (1 << 3))
    e2 = 1 << ((1 << 4) | (1 << 5))
    return 6, [e0 ^ e1, e1 ^ e2, e2 ^ e0 ^ 1]


def build_php_3_2() -> tuple[int, list[int]]:
    """PHP_3^2: 3 pigeons, 2 holes (n = 6 vars x_{p,h} = 2*p + h)."""
    axioms = []
    # Each pigeon in at least one hole: (1 + x_{p,0})(1 + x_{p,1}) = 0
    for p in range(3):
        v0, v1 = 2 * p, 2 * p + 1
        ax = 1 ^ (1 << (1 << v0)) ^ (1 << (1 << v1)) ^ (1 << ((1 << v0) | (1 << v1)))
        axioms.append(ax)
    # No two pigeons in same hole: x_{p,h} * x_{q,h} = 0
    for h in range(2):
        for p in range(3):
            for q in range(p + 1, 3):
                axioms.append(1 << ((1 << (2 * p + h)) | (1 << (2 * q + h))))
    return 6, axioms


def build_goldreich4_small(m: int, seed: int = 1337) -> tuple[int, list[int], int]:
    """
    Build stretching Goldreich4 instance on m variables with m+1 quadratic pins
    P_i(x) = x_{a1} + x_{a2} + x_b * x_c + y_i = 0, selecting an avoided output y
    (using exact wiring from Eraser Test A for m=5,6 and deterministic expander wiring for m=7,8).
    """
    if m in (5, 6):
        # Match Eraser Test A wiring and targets (21 for m=5, 36 for m=6)
        _, ax_sets, _ = test_a.make_goldreich4_unsat(m)
        axioms = [sum(1 << mon for mon in poly) for poly in ax_sets]
        target_int = sum((1 << i) for i, poly in enumerate(ax_sets) if 0 in poly)
        return m, axioms, target_int

    rng = random.Random(seed + 101 * m)
    wiring = []
    for i in range(m + 1):
        quad = rng.sample(range(m), 4)
        wiring.append(tuple(quad))
    # Find an avoided output y in {0,1}^{m+1}
    attained = set()
    for x in range(1 << m):
        out = 0
        for i, (a1, a2, b, c) in enumerate(wiring):
            bit = ((x >> a1) & 1) ^ ((x >> a2) & 1) ^ (((x >> b) & 1) & ((x >> c) & 1))
            out |= (bit << i)
        attained.add(out)
    # Choose the smallest avoided target
    target_int = None
    for y in range(1 << (m + 1)):
        if y not in attained:
            target_int = y
            break
    assert target_int is not None
    axioms = []
    for i, (a1, a2, b, c) in enumerate(wiring):
        yi = (target_int >> i) & 1
        p = (1 << (1 << a1)) ^ (1 << (1 << a2)) ^ (1 << ((1 << b) | (1 << c))) ^ yi
        axioms.append(p)
    return m, axioms, target_int


def build_goldreich5_small(m: int, seed: int = 2027) -> tuple[int, list[int], int]:
    """
    Stretching degree-3 Goldreich-type PRG on m variables with m+1 cubic pins:
      P_i(x) = x_{a1} + x_{a2} + x_b * x_c * x_d + y_i = 0,
    selecting an avoided output y in {0,1}^{m+1}. Gives higher PC degree on small n!
    """
    rng = random.Random(seed + 131 * m)
    wiring = [tuple(rng.sample(range(m), 5)) for _ in range(m + 1)]
    attained = set()
    for x in range(1 << m):
        out = 0
        for i, (a1, a2, b, c, d) in enumerate(wiring):
            bit = ((x >> a1) & 1) ^ ((x >> a2) & 1) ^ (((x >> b) & 1) & ((x >> c) & 1) & ((x >> d) & 1))
            out |= (bit << i)
        attained.add(out)
    target_int = next(y for y in range(1 << (m + 1)) if y not in attained)
    axioms = []
    for i, (a1, a2, b, c, d) in enumerate(wiring):
        yi = (target_int >> i) & 1
        p = (1 << (1 << a1)) ^ (1 << (1 << a2)) ^ (1 << ((1 << b) | (1 << c) | (1 << d))) ^ yi
        axioms.append(p)
    return m, axioms, target_int


# ---------------------------------------------------------------------------
# Experiment 1: Exact PC Degree & Quotient Dimension Table
# ---------------------------------------------------------------------------

def run_exp1_pc_quotients() -> dict:
    instances = [
        ("Tseitin_K4 (n=6)", *build_tseitin_k4()),
        ("Tseitin_Tri_o_IP1 (n=6)", *build_tseitin_triangle_ip1()),
        ("PHP_3^2 (n=6)", *build_php_3_2()),
    ]
    for m in (5, 6, 7, 8):
        n, axs, tint = build_goldreich4_small(m)
        instances.append((f"Goldreich4_m{m} (target={tint})", n, axs))
    n5, axs5, tint5 = build_goldreich5_small(8)
    instances.append((f"Goldreich5_m8 (target={tint5})", n5, axs5))
    n9, axs9, tint9 = build_goldreich5_small(9)
    instances.append((f"Goldreich5_m9 (target={tint9})", n9, axs9))

    results = {}
    print("=== EXP 1: Exact Multilinear PC Quotient Dimension dim(V_D) & Refutation Degree ===")
    for name, n, axs in instances:
        dims = {}
        ref_deg = None
        max_D = 5 if n <= 7 else 4
        for D in range(1, max_D + 1):
            basis, mons_D = compute_pc_ideal_degree_D(n, axs, D)
            # With graded order, monomial 0 (constant 1) is index 0
            one_in = (reduce_mod_basis(1, basis) == 0)
            dim_V = len(mons_D) - len(basis)
            dims[D] = {"total_mons": len(mons_D), "dim_I": len(basis), "dim_V": dim_V, "refuted": one_in}
            if one_in and ref_deg is None:
                ref_deg = D
        results[name] = {"n": n, "ref_deg": ref_deg, "dims": dims}
        summary = ", ".join(f"D={D}:dimV={dims[D]['dim_V']}{'*' if dims[D]['refuted'] else ''}" for D in dims)
        print(f"  {name:30s} | PC_deg={str(ref_deg):4s} | {summary}")
    return results


# ---------------------------------------------------------------------------
# Experiment 2: Razborov-Smolensky Error & Degree Comparison Across Levels 1, 2, 3
# ---------------------------------------------------------------------------

def random_poly_deg_r(n: int, r: int, rng: random.Random) -> int:
    """Random nonzero multilinear polynomial of exact degree <= r over F_2."""
    mons = [m for m in range(1 << n) if m.bit_count() <= r]
    while True:
        p = 0
        for m in mons:
            if rng.randint(0, 1):
                p |= (1 << m)
        if p != 0:
            return p


def run_exp2_rs_levels() -> dict:
    """
    Compare RS falsity approximation across ALL THREE levels on n = 8 variables:
      Level 1: Res(XOR)     -> OR_{j=1..w} (L_j != 0), deg(L_j) <= 1, width w = 5
      Level 2: Res(PC_2)    -> OR_{j=1..w} (Q_j != 0), deg(Q_j) <= 2, width w = 5
      Level 3: DNF(PC_b)    -> OR_{i=1..W} (AND_{j=1..M} (p_{ij} == 0)), deg(p_{ij}) <= b (b=1, 2)
    Measures exact degree bound, exact false-negative rate on falsifiers, and exact false-positive rate!
    """
    n = 8
    N = 1 << n
    rng = random.Random(42)
    trials = 40
    out = {}

    print("\n=== EXP 2: RS Falsity Approximation — Level 1 Res(XOR) vs Level 2 Res(PC_2) vs Level 3 DNF(PC_b) ===")

    # Level 1 (r=1) & Level 2 (r=2): Clause C = OR_{j=1..w} (p_j != 0), falsified iff all p_j == 0
    for r in (1, 2):
        w = 5
        for t in (1, 2, 3):
            fn_num = fn_den = fp_num = fp_den = 0
            max_deg_obs = 0
            for _ in range(trials):
                ps = [random_poly_deg_r(n, r, rng) for _ in range(w)]
                evals = [eval_poly_all(n, p) for p in ps]
                # Exact falsity: F_C(x) = 1 iff all p_j(x) == 0
                F_exact = [1 if all(evals[j][x] == 0 for j in range(w)) else 0 for x in range(N)]
                # RS approximator: prod_{l=1..t} (1 + sum_j alpha_{l,j} p_j)
                F_tilde = [1] * N
                for _l in range(t):
                    coeffs = [rng.randint(0, 1) for _ in range(w)]
                    for x in range(N):
                        s = 0
                        for j in range(w):
                            if coeffs[j]:
                                s ^= evals[j][x]
                        F_tilde[x] &= (1 ^ s)
                deg_obs = poly_deg(truth_table_to_anf_bits(n, F_tilde))
                if deg_obs > max_deg_obs:
                    max_deg_obs = deg_obs
                for x in range(N):
                    if F_exact[x] == 1:
                        fn_den += 1
                        if F_tilde[x] == 0:
                            fn_num += 1
                    else:
                        fp_den += 1
                        if F_tilde[x] == 1:
                            fp_num += 1
            key = f"L{r}_ResPC{r}_w{w}_t{t}"
            out[key] = {
                "deg_bound": r * t,
                "max_deg_obs": max_deg_obs,
                "fn_num": fn_num, "fn_den": fn_den,
                "fp_num": fp_num, "fp_den": fp_den,
                "fn_rate": fn_num / fn_den if fn_den else 0.0,
                "fp_rate": fp_num / fp_den if fp_den else 0.0,
            }
            print(
                f"  {key:24s} | deg<={r*t:2d} (obs {max_deg_obs:2d}) | "
                f"FN={fn_num:4d}/{fn_den:<5d} ({100*out[key]['fn_rate']:5.1f}%) | "
                f"FP={fp_num:4d}/{fp_den:<5d} ({100*out[key]['fp_rate']:5.1f}%)"
            )

    # Level 3: Depth-3.5 DNF(PC_b): C = OR_{i=1..W} (AND_{j=1..M} (p_{ij} == 0))
    # Exact falsity: F_C(x) = 1 iff for EVERY i, term T_i(x) == 0.
    # Two-level RS:
    #   Inner: T_tilde_i(x) = prod_{l=1..t1} (1 + sum_j alpha_{i,l,j} p_{ij}(x))   [deg <= b * t1]
    #   Outer: F_tilde_C(x) = prod_{s=1..t2} (1 + sum_i beta_{s,i} T_tilde_i(x))   [deg <= b * t1 * t2]
    for b in (1, 2):
        W, M = 6, 4
        for (t1, t2) in [(1, 2), (2, 2), (3, 2)]:
            fn_num = fn_den = fp_num = fp_den = 0
            max_deg_obs = 0
            for _ in range(trials):
                terms_exact = []
                terms_tilde = []
                for _i in range(W):
                    ps = [random_poly_deg_r(n, b, rng) for _ in range(M)]
                    evals = [eval_poly_all(n, p) for p in ps]
                    T_ex = [1 if all(evals[j][x] == 0 for j in range(M)) else 0 for x in range(N)]
                    T_ti = [1] * N
                    for _l in range(t1):
                        coeffs = [rng.randint(0, 1) for _ in range(M)]
                        for x in range(N):
                            s = 0
                            for j in range(M):
                                if coeffs[j]:
                                    s ^= evals[j][x]
                            T_ti[x] &= (1 ^ s)
                    terms_exact.append(T_ex)
                    terms_tilde.append(T_ti)
                # Exact falsity of outer OR: 1 iff all T_ex_i == 0
                F_exact = [1 if all(terms_exact[i][x] == 0 for i in range(W)) else 0 for x in range(N)]
                # Outer RS falsity: prod_{s=1..t2} (1 + sum_i beta_{s,i} T_tilde_i)
                F_tilde = [1] * N
                for _s in range(t2):
                    bcoeffs = [rng.randint(0, 1) for _ in range(W)]
                    for x in range(N):
                        s = 0
                        for i in range(W):
                            if bcoeffs[i]:
                                s ^= terms_tilde[i][x]
                        F_tilde[x] &= (1 ^ s)
                deg_obs = poly_deg(truth_table_to_anf_bits(n, F_tilde))
                if deg_obs > max_deg_obs:
                    max_deg_obs = deg_obs
                for x in range(N):
                    if F_exact[x] == 1:
                        fn_den += 1
                        if F_tilde[x] == 0:
                            fn_num += 1
                    else:
                        fp_den += 1
                        if F_tilde[x] == 1:
                            fp_num += 1
            key = f"L3_DNF_PC{b}_W{W}M{M}_t{t1}x{t2}"
            out[key] = {
                "deg_bound": b * t1 * t2,
                "max_deg_obs": max_deg_obs,
                "fn_num": fn_num, "fn_den": fn_den,
                "fp_num": fp_num, "fp_den": fp_den,
                "fn_rate": fn_num / fn_den if fn_den else 0.0,
                "fp_rate": fp_num / fp_den if fp_den else 0.0,
            }
            print(
                f"  {key:24s} | deg<={b*t1*t2:2d} (obs {max_deg_obs:2d}) | "
                f"FN={fn_num:4d}/{fn_den:<5d} ({100*out[key]['fn_rate']:5.1f}%) | "
                f"FP={fp_num:4d}/{fp_den:<5d} ({100*out[key]['fp_rate']:5.1f}%)"
            )
    return out


# ---------------------------------------------------------------------------
# Experiment 3: Live Miniature Pang Common-Multiplier Engine inside V_D
#               on Goldreich4_m8 (PC deg >= 4) & Goldreich4_m7 (PC deg >= 4)
# ---------------------------------------------------------------------------

def quotient_basis_and_proj(n: int, basis_I: list[int], mons_D: list[int]) -> tuple[list[int], dict[int, int]]:
    """
    Given RREF basis of I_{<=D} (indexed by mons_D), return:
      - free_mons: list of monomials forming a basis of V_D = F_2[x]_{<=D} / I_{<=D}
      - mon_to_idx: map from monomial bitmask to index in mons_D
    """
    mon_to_idx = {m: idx for idx, m in enumerate(mons_D)}
    pivots = {b.bit_length() - 1 for b in basis_I}
    free_indices = [idx for idx in range(len(mons_D)) if idx not in pivots]
    return free_indices, mon_to_idx


def mult_map_matrix_mod_I(
    n: int,
    E_bits: int,
    basis_I_D: list[int],
    mons_D: list[int],
    mon_to_idx_D: dict[int, int],
    free_D0_mons: list[int],
) -> list[int]:
    """
    Exact F_2 matrix of the multiplication map M_E : V_{D0} -> V_D,
      g |-> (E * g mod I_bool) mod I_{<=D}.
    Returns list of len(free_D0_mons) integer bitmasks (each is the reduced vector in V_D).
    Requires deg(E) + D0 <= D.
    """
    e_eval = eval_poly_all(n, E_bits)
    N = 1 << n
    rows = []
    for m in free_D0_mons:
        # Compute E * x^m mod I_bool via truth table
        tt = [e_eval[x] if ((x & m) == m) else 0 for x in range(N)]
        prod_bits = truth_table_to_anf_bits(n, tt)
        # Compress into mons_D
        c = 0
        tmp = prod_bits
        while tmp:
            lsb = tmp & -tmp
            mon = lsb.bit_length() - 1
            assert mon in mon_to_idx_D, f"Degree overflow! mon deg {mon.bit_count()} > D"
            c |= (1 << mon_to_idx_D[mon])
            tmp ^= lsb
        red = reduce_mod_basis(c, basis_I_D)
        rows.append(red)
    return rows


def kernel_dim_of_stacked_maps(all_rows_by_col: list[list[int]], n_cols: int) -> int:
    """
    Given a list of multiplication maps M_{E_u} : V_{D0} -> V_D, where M_{E_u}[j] is the
    image of basis vector j of V_{D0}, compute exact dim(bigcap_u ker(M_{E_u})) over F_2!
    Equivalently: n_cols - rank(stacked matrix whose j-th column is the concatenation of M_{E_u}[j]).
    """
    # Build columns as big Python ints (packing each map's output bitmask sequentially)
    # Wait: faster to find rank of the matrix whose rows are the stacked map rows, OR
    # column rank == row rank! Since we have column vectors directly (one per basis element j of V_{D0}),
    # stack each map's output vector for column j into one giant bitmask!
    shift = 0
    cols = [0] * n_cols
    for M_rows in all_rows_by_col:
        max_bit = max((v.bit_length() for v in M_rows), default=1)
        for j in range(n_cols):
            cols[j] |= (M_rows[j] << shift)
        shift += max_bit
    rk = len(rref_basis_ints(cols))
    return n_cols - rk


def run_exp3_pang_multiplication_rank() -> dict:
    """
    On Goldreich5_m9 (or Goldreich5_m8 — picking the first with PC_deg >= 5 so D=4 has dim(V_4) > 0!):
    Measure exact multiplication-map rank ratio rk(M_E : V_{D0} -> V_D) / dim(V_{D0})
    and common-multiplier survival dim(bigcap_{u=1}^S ker(M_{E_u})) for:
      - Level 1 (r=1): t-factor RS product E = prod_{l=1..t} (1 + L_l), degree t
      - Level 2 (r=2): t-factor RS product E = prod_{l=1..t} (1 + Q_l), degree 2*t
      - Level 3 (2-level DNF(PC_b)): E = prod_{s=1..t2} (1 + sum_i beta_i T_tilde_i), degree b*t1*t2
    at the SAME ambient PC quotient V_D!
    """
    chosen = None
    for label, (n_c, axs_c, tint_c) in [
        ("Goldreich5_m9", build_goldreich5_small(9)),
        ("Goldreich5_m8", build_goldreich5_small(8)),
        ("Goldreich4_m8", build_goldreich4_small(8)),
    ]:
        for D in (4, 3):
            bI, mD = compute_pc_ideal_degree_D(n_c, axs_c, D)
            if reduce_mod_basis(1, bI) != 0:
                chosen = (label, n_c, axs_c, tint_c, D, bI, mD)
                break
        if chosen and chosen[4] >= 4:
            break
    assert chosen is not None
    inst_label, n, axs, tint, D_use, basis_I_D, mons_D = chosen
    free_D, mon_to_idx_D = quotient_basis_and_proj(n, basis_I_D, mons_D)
    dim_VD = len(free_D)

    print(f"\n=== EXP 3: Live Pang Common-Multiplier Engine on {inst_label} (target={tint}, D={D_use}, dim(V_D)={dim_VD}) ===")

    rng = random.Random(2026)
    results = {"instance": inst_label, "n": n, "target": tint, "D": D_use, "dim_VD": dim_VD, "regimes": {}}

    # Test single-factor / multi-factor RS witnesses E of degree deg_E = 1, 2, 3, 4 (with D0 = D - deg_E)
    # Specifically compare at FIXED D0 = 1 (so max affordable deg_E = D - 1 = 3) and FIXED D0 = 2 (max deg_E = 2)!
    for D0 in (1, 2):
        # Basis of V_{D0} inside V_D: monomials of deg <= D0 that are free in I_{<=D}
        free_D0_mons = [mons_D[idx] for idx in free_D if mons_D[idx].bit_count() <= D0]
        dim_V0 = len(free_D0_mons)
        deg_budget = D_use - D0
        print(f"\n  --- Domain V_{D0} (dim={dim_V0}) -> Codomain V_{D_use} (dim={dim_VD}), Error Degree Budget <= {deg_budget} ---")

        def eval_regime(label: str, gen_E_fn, deg_E: int, trials: int = 30, S_max: int = 8):
            if deg_E > deg_budget:
                print(f"    {label:38s} | deg={deg_E} > budget {deg_budget} -> OVERFLOWS PC DEGREE BUDGET!")
                results["regimes"][f"D0={D0}_{label}"] = {"overflow": True, "deg_E": deg_E, "budget": deg_budget}
                return
            ranks = []
            sample_maps = []
            for tr in range(trials):
                E_bits = gen_E_fn()
                M_rows = mult_map_matrix_mod_I(n, E_bits, basis_I_D, mons_D, mon_to_idx_D, free_D0_mons)
                rk = len(rref_basis_ints(M_rows))
                ranks.append(rk)
                if tr < S_max:
                    sample_maps.append(M_rows)
            avg_rk = sum(ranks) / len(ranks)
            # Common-multiplier survival for S = 1, 2, 4, 8 independent witnesses
            surv = {}
            for S in (1, 2, 4, 8):
                if S <= len(sample_maps):
                    surv[S] = kernel_dim_of_stacked_maps(sample_maps[:S], dim_V0)
            results["regimes"][f"D0={D0}_{label}"] = {
                "overflow": False, "deg_E": deg_E, "dim_V0": dim_V0,
                "min_rk": min(ranks), "avg_rk": avg_rk, "max_rk": max(ranks),
                "avg_rk_frac": avg_rk / dim_V0,
                "common_mult_ker_dim": surv,
            }
            surv_str = ", ".join(f"S={s}:ker={surv[s]}" for s in sorted(surv))
            print(
                f"    {label:38s} | deg={deg_E} | rk/dim0={avg_rk:4.1f}/{dim_V0} "
                f"({100*avg_rk/dim_V0:5.1f}%, range {min(ranks)}..{max(ranks)}) | {surv_str}"
            )

        def make_rs_prod(r: int, t: int) -> int:
            res = 1
            for _ in range(t):
                p = random_poly_deg_r(n, r, rng)
                res = poly_mul_ml(n, res, p ^ 1)
            return res

        def make_dnf_rs_prod(b: int, t1: int, t2: int, W: int = 4) -> int:
            # Outer product of t2 sums of inner t1-factor deg-b RS terms
            res = 1
            for _s in range(t2):
                outer_sum = 0
                for _i in range(W):
                    if rng.randint(0, 1):
                        outer_sum ^= make_rs_prod(b, t1)
                res = poly_mul_ml(n, res, outer_sum ^ 1)
            return res

        # Level 1 (r=1): t = 1, 2, 3
        for t in (1, 2, 3):
            eval_regime(f"L1 Res(XOR) r=1, t={t}", lambda t=t: make_rs_prod(1, t), deg_E=1 * t)
        # Level 2 (r=2): t = 1, 2
        for t in (1, 2):
            eval_regime(f"L2 Res(PC_2) r=2, t={t}", lambda t=t: make_rs_prod(2, t), deg_E=2 * t)
        # Level 3 (DNF(PC_b)): b=1 with t1*t2 = 1*2, 2*2; b=2 with t1*t2 = 1*2, 2*2
        eval_regime("L3 DNF(PC_1) b=1, t1=1, t2=2", lambda: make_dnf_rs_prod(1, 1, 2), deg_E=2)
        eval_regime("L3 DNF(PC_1) b=1, t1=2, t2=2", lambda: make_dnf_rs_prod(1, 2, 2), deg_E=4)
        eval_regime("L3 DNF(PC_2) b=2, t1=2, t2=2", lambda: make_dnf_rs_prod(2, 2, 2), deg_E=8)

    return results


def run_exp3b_rank_shrinkage_law() -> dict:
    """
    Clean exact measurement of the multiplication-map rank shrinkage on pure multilinear space
      M_E : F_2[x]_{<=D0} -> F_2[x]_{<=D0 + deg(E)}
    (representing the ambient upper bound before quotienting by I_{<=D}!) on n = 8 variables:
      - Single factor E = (1 + P) of degree r = 1, 2, 3 for domain D0 = 1, 2, 3, 4:
        Tests our exact algebraic hypothesis:
          * For r = 1 (linear): ker(M_{1+L}) = L * V_{D0-1}, rank = binom(n-1, <=D0),
            exact shrinkage ratio = binom(n-1, <=D0) / binom(n, <=D0) ~ 1 - D0/n!
          * For r = 2 (quadratic): for irreducible/generic Q, ker(M_{1+Q}) = Q * V_{D0-2},
            giving ZERO kernel when D0 < 2, and shrinkage ~ (D0/n)^2 instead of D0/n!
          * For r = 3 (cubic): ZERO kernel when D0 < 3, shrinkage ~ (D0/n)^3!
      - Multi-factor RS products E = prod_{l=1..t} (1 + P_l) comparing r=1 vs r=2 vs 2-level DNF!
    """
    n = 8
    N = 1 << n
    rng = random.Random(99)
    print("\n=== EXP 3B: Exact Multiplication-Map Rank Shrinkage on F_2[x]_{<=D0} (n=8) by Degree r ===")
    out = {}

    for D0 in (1, 2, 3, 4):
        mons_0 = [m for m in range(N) if m.bit_count() <= D0]
        dim0 = len(mons_0)
        for r in (1, 2, 3):
            if D0 + r > n:
                continue
            # Sample 15 random nonzero degree-exact-r polynomials P
            rks = []
            for _ in range(15):
                while True:
                    P = random_poly_deg_r(n, r, rng)
                    if poly_deg(P) == r:
                        break
                E = P ^ 1
                e_eval = eval_poly_all(n, E)
                cols = []
                for m in mons_0:
                    tt = [e_eval[x] if ((x & m) == m) else 0 for x in range(N)]
                    cols.append(truth_table_to_anf_bits(n, tt))
                rks.append(len(rref_basis_ints(cols)))
            avg_rk = sum(rks) / len(rks)
            avg_ker = dim0 - avg_rk
            # Theoretical lower bound on ker dim from P * F_2[x]_{<=D0-r}: dim(F_2[x]_{<=D0-r})
            dim_lower = sum(1 for m in range(N) if m.bit_count() <= D0 - r) if D0 >= r else 0
            key = f"D0={D0}_r={r}"
            out[key] = {
                "D0": D0, "r": r, "dim0": dim0,
                "min_rk": min(rks), "avg_rk": avg_rk, "max_rk": max(rks),
                "avg_ker": avg_ker, "ker_frac": avg_ker / dim0,
                "binom_D0_minus_r": dim_lower,
            }
            print(
                f"  D0={D0} (dim={dim0:3d}), r={r} | rk={avg_rk:5.1f}/{dim0:3d} "
                f"(range {min(rks):3d}..{max(rks):3d}) | ker={avg_ker:5.1f} ({100*avg_ker/dim0:5.1f}%) "
                f"[binom(n,<={D0-r})={dim_lower:3d}]"
            )

    # Also compare multi-factor t=1,2,3 at D0=3 for r=1 vs r=2 (exact degree = r*t)
    print("\n  --- Multi-factor RS products at D0 = 3 (dim = 93) on n = 8 ---")
    mons_0 = [m for m in range(N) if m.bit_count() <= 3]
    dim0 = len(mons_0)
    for label, r, t in [("L1 r=1, t=1 (deg 1)", 1, 1), ("L1 r=1, t=2 (deg 2)", 1, 2), ("L1 r=1, t=3 (deg 3)", 1, 3),
                        ("L2 r=2, t=1 (deg 2)", 2, 1), ("L2 r=2, t=2 (deg 4)", 2, 2)]:
        rks = []
        for _ in range(12):
            E = 1
            for _l in range(t):
                while True:
                    P = random_poly_deg_r(n, r, rng)
                    if poly_deg(P) == r:
                        break
                E = poly_mul_ml(n, E, P ^ 1)
            e_eval = eval_poly_all(n, E)
            cols = []
            for m in mons_0:
                tt = [e_eval[x] if ((x & m) == m) else 0 for x in range(N)]
                cols.append(truth_table_to_anf_bits(n, tt))
            rks.append(len(rref_basis_ints(cols)))
        avg_rk = sum(rks) / len(rks)
        out[f"multi_{label}"] = {"avg_rk": avg_rk, "min_rk": min(rks), "max_rk": max(rks), "dim0": dim0, "rk_frac": avg_rk / dim0}
        print(f"  {label:24s} | avg rk={avg_rk:5.1f}/{dim0} ({100*avg_rk/dim0:5.1f}%, range {min(rks)}..{max(rks)})")
    return out


def main() -> None:
    t0 = time.time()
    r1 = run_exp1_pc_quotients()
    r2 = run_exp2_rs_levels()
    r3 = run_exp3_pang_multiplication_rank()
    r3b = run_exp3b_rank_shrinkage_law()
    elapsed = time.time() - t0
    out_path = os.path.join(THIS_DIR, "eraser_2a_results.json")
    with open(out_path, "w") as f:
        json.dump(
            {"elapsed_s": elapsed, "exp1_pc_quotients": r1, "exp2_rs_levels": r2, "exp3_pang_rank": r3, "exp3b_rank_shrinkage": r3b},
            f, indent=2,
        )
    print(f"\nSaved {out_path} in {elapsed:.2f}s.")


if __name__ == "__main__":
    main()
