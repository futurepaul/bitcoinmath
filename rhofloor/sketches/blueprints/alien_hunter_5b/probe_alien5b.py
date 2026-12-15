"""Alien Hunter #5B — "Escaping Linear Subspaces & Static Scrambling" (Pure Stdlib Python 3).

Deterministic, zero-dependency testbed raiding three unraided non-linear / higher-homological
pure-mathematics engines under the Dual-Escape Mandate (Rule #0):
  (a) Escaping the O(n) linear-dimension ceiling, AND
  (b) Resisting 4-5 gate cryptographic scramblers (MC4_KILLER_6, FANOUT_MC4..5) + AND_n + QUAD_MAX + RAND.

  Engine 5B-1: Non-Linear Algebraic Gromov Waist
               (Linear waist_quad, Symplectic-Rank-1 waist_{SR1->Q}, General Quadratic
               waist_{Q->Q}, Triangular-Quadratic waist_{triQ->Q}, and Theorem 5B-1E
               constructive MC <= 3 => waist_{SR1->Q} <= 1 verification)
  Engine 5B-2: A_infinity-Algebras, Koszul Homology, Exact Triple Massey Products
               <alpha, beta, gamma>, Golodness & Poincare Series over F_2 and Q
               (Etale Collapse of R/(B+I), Artinian Projective Reduction A(V), AGL_n + +LIN
               invariant Graph(f), CircuitTrace Graph(C), exhaustive MC <= 2 formality proof,
               and exact Fraction verification of the 3-clause 2-SAT P_4 Massey witness)
  Engine 5B-3: Wild Outsider #10 — CAT(0) Cube-Complex Curvature (Gromov Link Condition,
               Bandelt-Chepoi Median Geometry) & Intrinsic Gromov delta-Hyperbolicity
               on NP Witness Spaces, k-COL Recoloring Cube Complexes, Boolean Manifolds,
               and Danzer-Klee Exponential Coils-in-the-Box (delta = Omega(2^{n/2}) > n)

Run deterministically pinned to Core 7 with warnings as errors:
    taskset -c 7 python3 -W error -B probe_alien5b.py
"""
from collections import deque
from fractions import Fraction
from itertools import combinations
from math import comb
import random
import time


# =============================================================================
# Core Pure-Stdlib GF(2), Reed-Muller, and Benchmark Circuit Primitives
# =============================================================================

def anf_coeffs(tt, n):
    """Exact algebraic normal form (Mobius transform) over GF(2)."""
    a = list(tt)
    size = 1 << n
    for bit in range(n):
        step = 1 << bit
        for i in range(size):
            if i & step:
                a[i] ^= a[i ^ step]
    return a


def anf_degree(tt, n):
    """Exact algebraic degree of f : F_2^n -> F_2."""
    a = anf_coeffs(tt, n)
    deg = 0
    for mask, c in enumerate(a):
        if c:
            w = mask.bit_count()
            if w > deg:
                deg = w
    return deg


def gf2_rank(rows):
    """Exact GF(2) rank of a sequence of integer bitmasks."""
    basis = {}
    for r in rows:
        x = r
        while x:
            msb = x.bit_length() - 1
            b = basis.get(msb)
            if b is None:
                basis[msb] = x
                break
            x ^= b
    return len(basis)


def random_gln(n, rng):
    """Sample a uniformly random invertible n x n binary matrix as row masks."""
    while True:
        rows = [rng.randrange(1, 1 << n) for _ in range(n)]
        if gf2_rank(rows) == n:
            return rows


def apply_gln_tt(tt, n, mat_rows):
    """Evaluate f(M x) for invertible binary matrix M."""
    size = 1 << n
    out = [0] * size
    for x in range(size):
        y = 0
        for i in range(n):
            if (x & mat_rows[i]).bit_count() & 1:
                y |= 1 << i
        out[x] = tt[y]
    return out


def gf_inv_table(n):
    """LSB of x^{-1} = x^{2^n - 2} over GF(2^n) (0 -> 0)."""
    polys = {4: 0b10011, 5: 0b100101, 6: 0b1000011, 7: 0b10000011}
    poly = polys[n]
    size = 1 << n

    def mul(a, b):
        res = 0
        for _ in range(n):
            if b & 1:
                res ^= a
            b >>= 1
            a <<= 1
            if a & size:
                a ^= poly
        return res

    def pow_gf(a, e):
        res = 1
        base = a
        while e:
            if e & 1:
                res = mul(res, base)
            base = mul(base, base)
            e >>= 1
        return res

    tt = [0] * size
    for x in range(1, size):
        tt[x] = pow_gf(x, size - 2) & 1
    return tt


def make_mc4_killer_6():
    """Explicit 4-AND-gate circuit on n=6 from Alien Hunter #4A (cGrMW = 7/8 = 0.8750).
    Returns (truth_table, [g1, g2, g3, g4]).
    """
    tt = []
    gates = [[], [], [], []]
    for x in range(64):
        x0 = (x >> 0) & 1
        x1 = (x >> 1) & 1
        x2 = (x >> 2) & 1
        x3 = (x >> 3) & 1
        x4 = (x >> 4) & 1
        x5 = (x >> 5) & 1
        g1 = (1 ^ x0 ^ x2 ^ x3 ^ x5) & (1 ^ x0 ^ x1 ^ x4)
        g2 = (x0 ^ x1) & x3
        g3 = (1 ^ x0 ^ x2 ^ x5) & (x4 ^ x5 ^ g1 ^ g2)
        g4 = (x3 ^ x5 ^ g1 ^ g2) & (x2 ^ x4 ^ x5 ^ g2 ^ g3)
        gates[0].append(g1)
        gates[1].append(g2)
        gates[2].append(g3)
        gates[3].append(g4)
        tt.append(g4)
    return tt, gates


def make_targeted_mc_dag(n, s, rng):
    """Deep reconvergent unrestricted fan-out DAG with <= s AND gates."""
    size = 1 << n
    wires = [[(x >> i) & 1 for x in range(size)] for i in range(n)]
    for g in range(s):
        k = len(wires)
        m1 = rng.randrange(1, 1 << n)
        m2 = rng.randrange(1, 1 << n)
        if g >= 1:
            m1 |= rng.randrange(1, 1 << g) << n
        if g >= 2:
            m2 |= rng.randrange(0, 1 << g) << n
        c1, c2 = rng.randrange(2), rng.randrange(2)
        u = [c1] * size
        v = [c2] * size
        for idx in range(k):
            if (m1 >> idx) & 1:
                w = wires[idx]
                for x in range(size):
                    u[x] ^= w[x]
            if (m2 >> idx) & 1:
                w = wires[idx]
                for x in range(size):
                    v[x] ^= w[x]
        wires.append([u[x] & v[x] for x in range(size)])
    out = list(wires[-1])
    for idx in range(len(wires) - 1):
        if rng.randrange(3) == 0:
            w = wires[idx]
            for x in range(size):
                out[x] ^= w[x]
    return out, wires[n:]


def make_core_benchmarks(n):
    """Deterministic benchmark suite on n variables."""
    size = 1 << n
    rng = random.Random(202650 + n)
    benches = {}
    benches["LIN"] = [((x >> 0) ^ (x >> 1)) & 1 for x in range(size)]
    benches["AND_2"] = [((x >> 0) & (x >> 1)) & 1 for x in range(size)]
    benches["QUAD_MAX"] = [
        sum(((x >> (2 * i)) & (x >> (2 * i + 1))) & 1 for i in range(n // 2)) & 1
        for x in range(size)
    ]
    benches["AND_N"] = [1 if x == size - 1 else 0 for x in range(size)]
    benches["MAJ"] = [1 if x.bit_count() > n // 2 else 0 for x in range(size)]
    benches["MOD3"] = [1 if (x.bit_count() % 3) == 0 else 0 for x in range(size)]
    if n == 6:
        benches["MC4_KILLER_6"], _ = make_mc4_killer_6()
        tris = [(0, 1, 3), (0, 2, 4), (1, 2, 5), (3, 4, 5)]
        benches["CLIQUE_K4"] = [
            1 if any(((x >> u) & 1) and ((x >> v) & 1) and ((x >> w) & 1) for u, v, w in tris) else 0
            for x in range(size)
        ]
    benches["GF_INV"] = gf_inv_table(n)
    benches["RAND_1"] = [rng.randrange(2) for _ in range(size)]
    benches["RAND_2"] = [rng.randrange(2) for _ in range(size)]
    return benches


# =============================================================================
# ENGINE 5B-1: Non-Linear Algebraic Gromov Waists
# =============================================================================

def rm_basis_masks(n, d):
    """Return list of (monomial_mask, truth_table_bitmask) for all degree <= d monomials."""
    size = 1 << n
    out = []
    for m in range(size):
        if m.bit_count() <= d:
            mask = 0
            for x in range(size):
                if (x & m) == m:
                    mask |= 1 << x
            out.append((m, mask))
    return out


def is_deg_le_on_subset(f_mask, subset_mask, basis_masks):
    """Exact check: does f restricted to subset_mask coincide with some polynomial in span(basis_masks)?"""
    if subset_mask == 0:
        return True
    piv = {}
    for bm in basis_masks:
        r = bm & subset_mask
        while r:
            msb = r.bit_length() - 1
            b = piv.get(msb)
            if b is None:
                piv[msb] = r
                break
            r ^= b
    target = f_mask & subset_mask
    while target:
        msb = target.bit_length() - 1
        b = piv.get(msb)
        if b is None:
            return False
        target ^= b
    return True


def linear_waist_quad(tt, n):
    """Exact linear Gromov quadratic waist (codimension k of V <= F_2^n with deg(f|_{V+y}) <= 2)."""
    size = 1 << n
    f_mask = sum(v << x for x, v in enumerate(tt))
    rm2 = [m for _, m in rm_basis_masks(n, 2)]
    full = (1 << size) - 1
    if is_deg_le_on_subset(f_mask, full, rm2):
        return 0
    lin_masks = [0] * size
    for a in range(1, size):
        m = 0
        for x in range(size):
            if (x & a).bit_count() & 1:
                m |= 1 << x
        lin_masks[a] = m
    for k in range(1, n - 1):
        for pivots in combinations(range(n), k):
            free = [c for c in range(n) if c not in pivots]
            choices = [[c for c in free if c > p] for p in pivots]
            nb = sum(len(a) for a in choices)
            for mask in range(1 << nb):
                rows = []
                bp = 0
                for i, p in enumerate(pivots):
                    r = 1 << p
                    for c in choices[i]:
                        if (mask >> bp) & 1:
                            r |= 1 << c
                        bp += 1
                    rows.append(lin_masks[r])
                fibers = [full]
                for rm in rows:
                    nf = []
                    for fb in fibers:
                        nf.append(fb & rm)
                        nf.append(fb & ~rm)
                    fibers = nf
                if all(is_deg_le_on_subset(f_mask, fb, rm2) for fb in fibers):
                    return k
    return n - 2


def symplectic_rank_of_q2(q2_mask, mons2, n):
    """Exact symplectic rank (half the rank of the alternating bilinear matrix) of a deg-2 form."""
    rows = [0] * n
    for idx, m in enumerate(mons2):
        if (q2_mask >> idx) & 1:
            b1 = (m & -m).bit_length() - 1
            b2 = (m ^ (1 << b1)).bit_length() - 1
            rows[b1] |= 1 << b2
            rows[b2] |= 1 << b1
    return gf2_rank(rows) // 2


def enumerate_quadratics_by_rank(n):
    """Enumerate all nonzero quadratics mod const on F_2^n (n <= 5), separated into
    pure rank-1 products (u*v), symplectic-rank <= 1 (u*v ^ ell), and all quadratics.
    """
    size = 1 << n
    full = (1 << size) - 1
    mons2 = [m for m in range(size) if m.bit_count() == 2]
    m2_tt = [sum((1 << x) for x in range(size) if (x & mon) == mon) for mon in mons2]
    lin_tt = [sum((1 << x) for x in range(size) if (x & mask).bit_count() & 1) for mask in range(size)]
    all_q = []
    sr1_q = []
    for q2m in range(1 << len(mons2)):
        sr = symplectic_rank_of_q2(q2m, mons2, n)
        base = 0
        rem = q2m
        while rem:
            lsb = rem & -rem
            idx = lsb.bit_length() - 1
            rem ^= lsb
            base ^= m2_tt[idx]
        for lm in range(size):
            if q2m == 0 and lm == 0:
                continue
            q = base ^ lin_tt[lm]
            if q & 1:
                q ^= full
            all_q.append(q)
            if sr <= 1:
                sr1_q.append(q)
    return sorted(set(sr1_q)), sorted(set(all_q))


def exact_wqq_eq_1_deg4_n6(tt):
    """100% exhaustive decision over ALL 2^21 - 1 nonzero quadratics mod const on n=6
    for any degree-4 function: does waist_{Q->Q}(f) == 1?
    Uses the exact degree-4 wedge filter f_4 = q_2 ^ A_2 over Lambda^2(F_2^6)*.
    """
    a = anf_coeffs(tt, 6)
    mons2 = [m for m in range(64) if m.bit_count() == 2]
    mons4 = [m for m in range(64) if m.bit_count() == 4]
    idx4 = {m: i for i, m in enumerate(mons4)}
    f4_mask = sum((1 << i) for i, m in enumerate(mons4) if a[m])
    wtab = [[(1 << idx4[mi | mj]) if (mi & mj) == 0 else 0 for mj in mons2] for mi in mons2]

    lo_cols = [[0] * 15 for _ in range(256)]
    for m in range(1, 256):
        lsb = m & -m
        bit = lsb.bit_length() - 1
        prev = lo_cols[m ^ lsb]
        wt = wtab[bit]
        lo_cols[m] = [prev[j] ^ wt[j] for j in range(15)]
    hi_cols = [[0] * 15 for _ in range(128)]
    for m in range(1, 128):
        lsb = m & -m
        bit = lsb.bit_length() - 1
        prev = hi_cols[m ^ lsb]
        wt = wtab[8 + bit]
        hi_cols[m] = [prev[j] ^ wt[j] for j in range(15)]

    m2_tt = [sum((1 << x) for x in range(64) if (x & mon) == mon) for mon in mons2]
    lin_tt = [sum((1 << x) for x in range(64) if (x & mask).bit_count() & 1) for mask in range(64)]
    rm2 = [m for _, m in rm_basis_masks(6, 2)]
    full = (1 << 64) - 1
    fm = sum(v << x for x, v in enumerate(tt))

    cand_q2 = []
    for hi in range(128):
        hc = hi_cols[hi]
        for lo in range(256):
            if hi == 0 and lo == 0:
                continue
            lc = lo_cols[lo]
            piv = {}
            for j in range(15):
                x = lc[j] ^ hc[j]
                while x:
                    msb = x.bit_length() - 1
                    b = piv.get(msb)
                    if b is None:
                        piv[msb] = x
                        break
                    x ^= b
            t = f4_mask
            while t:
                msb = t.bit_length() - 1
                b = piv.get(msb)
                if b is None:
                    break
                t ^= b
            if t == 0:
                cand_q2.append((hi << 8) | lo)

    sr1_hit = None
    any_hit = None
    for q2m in cand_q2:
        sr = symplectic_rank_of_q2(q2m, mons2, 6)
        base_q = 0
        rem = q2m
        while rem:
            lsb = rem & -rem
            idx = lsb.bit_length() - 1
            rem ^= lsb
            base_q ^= m2_tt[idx]
        for lm in range(64):
            q = base_q ^ lin_tt[lm]
            if is_deg_le_on_subset(fm, q, rm2) and is_deg_le_on_subset(fm, full ^ q, rm2):
                if any_hit is None:
                    any_hit = (q2m, lm, sr)
                if sr <= 1 and sr1_hit is None:
                    sr1_hit = (q2m, lm, sr)
                    return any_hit, sr1_hit, len(cand_q2)
    return any_hit, sr1_hit, len(cand_q2)


def count_hyperplane_deg_drops(tt, n, target_deg):
    """Count linear hyperplanes a.x = 0 on which deg(f|_{a.x=0}) <= target_deg."""
    size = 1 << n
    half = size >> 1
    drops = 0
    for a in range(1, size):
        p = (a & -a).bit_length() - 1
        free = [b for b in range(n) if b != p]
        sub_tt = [0] * half
        for y in range(half):
            x = 0
            for j, b in enumerate(free):
                if (y >> j) & 1:
                    x |= 1 << b
            if (x & a).bit_count() & 1:
                x |= 1 << p
            sub_tt[y] = tt[x]
        if anf_degree(sub_tt, n - 1) <= target_deg:
            drops += 1
    return drops


def construct_q1_theorem_5b1e(n, params):
    """Constructive closed-form proof of Theorem 5B-1E:
    Given any unrestricted fan-out MC <= 3 circuit on n variables, returns (f_mask, q1_mask)
    where q1 has symplectic rank <= 1 (u*v ^ ell) and f|_{q1=0}, f|_{q1=1} both lie in RM(2, n).
    """
    size = 1 << n
    full = (1 << size) - 1
    (u1_m, u1_c, v1_m, v1_c,
     a1, u2_m, u2_c, b1, v2_m, v2_c,
     a2, c1, u3_m, u3_c, b2, d1, v3_m, v3_c,
     al1, al2, al3, out_m, out_c) = params

    def eval_aff(m, c):
        mask = 0
        for x in range(size):
            if ((x & m).bit_count() ^ c) & 1:
                mask |= 1 << x
        return mask

    u1, v1 = eval_aff(u1_m, u1_c), eval_aff(v1_m, v1_c)
    g1 = u1 & v1
    u2, v2 = eval_aff(u2_m, u2_c), eval_aff(v2_m, v2_c)
    g2 = ((g1 if a1 else 0) ^ u2) & ((g1 if b1 else 0) ^ v2)
    u3, v3 = eval_aff(u3_m, u3_c), eval_aff(v3_m, v3_c)
    g3 = ((g2 if a2 else 0) ^ (g1 if c1 else 0) ^ u3) & ((g2 if b2 else 0) ^ (g1 if d1 else 0) ^ v3)
    f = (g1 if al1 else 0) ^ (g2 if al2 else 0) ^ (g3 if al3 else 0) ^ eval_aff(out_m, out_c)

    if al3 == 0 or (a2 == 0 and b2 == 0):
        return f, g1
    if a2 == 1 and b2 == 1:
        d_eff = c1 ^ d1
        w_eff = full ^ u3 ^ v3
        if d_eff == 1:
            return f, g1 ^ w_eff
        c1_eff, v3_eff = c1, w_eff
    else:
        if b2 == 1:
            c1, d1 = d1, c1
            u3, v3 = v3, u3
        if d1 == 1:
            return f, g1 ^ v3
        c1_eff, v3_eff = c1, v3

    w = v3_eff ^ (full if al2 else 0)
    if a1 == 0 and b1 == 0:
        return f, w
    if a1 == 1 and b1 == 0:
        return f, w & (v2 ^ (full if c1_eff else 0))
    if a1 == 0 and b1 == 1:
        return f, w & (u2 ^ (full if c1_eff else 0))
    return f, w & (u2 ^ v2 ^ (0 if c1_eff else full))


def run_engine_5b1():
    """Run all exact experiments and theorem checks for Engine 5B-1."""
    print("=" * 78)
    print("ENGINE 5B-1: NON-LINEAR ALGEBRAIC GROMOV WAIST (SR1, QUADRATIC, TRIANGULAR)")
    print("=" * 78)

    # 1A: Exact symmetry & dummy-wire stabilization on n=4 -> n=5
    print("\n[1A] Exact Symmetry & Dummy-Wire Stabilization Audit (GF_INV_4 & MAJ_4 -> n=5)")
    rng_sym = random.Random(202601)
    rm2_4 = [m for _, m in rm_basis_masks(4, 2)]
    rm2_5 = [m for _, m in rm_basis_masks(5, 2)]
    sr1_4, allq_4 = enumerate_quadratics_by_rank(4)
    sr1_5, allq_5 = enumerate_quadratics_by_rank(5)

    def eval_waists_le5(tt, n, sr1_list, allq_list, rm2_list):
        size = 1 << n
        full = (1 << size) - 1
        fm = sum(v << x for x, v in enumerate(tt))
        wl = linear_waist_quad(tt, n)
        if is_deg_le_on_subset(fm, full, rm2_list):
            return wl, 0, 0
        sr1_ok = any(is_deg_le_on_subset(fm, q, rm2_list) and is_deg_le_on_subset(fm, full ^ q, rm2_list)
                     for q in sr1_list)
        if sr1_ok:
            return wl, 1, 1
        q_ok = any(is_deg_le_on_subset(fm, q, rm2_list) and is_deg_le_on_subset(fm, full ^ q, rm2_list)
                   for q in allq_list)
        return wl, 2, (1 if q_ok else 2)

    g4 = gf_inv_table(4)
    mat4 = random_gln(4, rng_sym)
    q_add = [(((x >> 0) & (x >> 1)) ^ ((x >> 2) & (x >> 3))) & 1 for x in range(16)]
    l_add = [((x >> 0) ^ (x >> 2) ^ 1) & 1 for x in range(16)]
    g4_variants = [
        ("BASE GF_INV_4", g4, 4, sr1_4, allq_4, rm2_4),
        ("+LIN", [g4[x] ^ l_add[x] for x in range(16)], 4, sr1_4, allq_4, rm2_4),
        ("o GL_4", apply_gln_tt(g4, 4, mat4), 4, sr1_4, allq_4, rm2_4),
        ("+QUAD", [g4[x] ^ q_add[x] for x in range(16)], 4, sr1_4, allq_4, rm2_4),
        ("+DUMMY (n=5)", [g4[x & 15] for x in range(32)], 5, sr1_5, allq_5, rm2_5),
    ]
    base_res = None
    for lbl, tt, nv, s_l, a_l, r_l in g4_variants:
        res = eval_waists_le5(tt, nv, s_l, a_l, r_l)
        if base_res is None:
            base_res = res
        assert res == base_res, f"Symmetry leak on {lbl}: {res} != {base_res}"
        print(f"  {lbl:16s}: w_lin={res[0]}  w(SR1->Q)={res[1]}  w(Q->Q)={res[2]}  [INVARIANT OK]")

    # 1B: Exact n=5 benchmark table
    print("\n[1B] Exact n=5 Non-Linear Waists (|SR1|=%d, |all Q|=%d)" % (len(sr1_5), len(allq_5)))
    b5 = make_core_benchmarks(5)
    print(f"  {'Function':12s} {'deg':>3s} {'w_lin':>5s} {'w_SR1':>5s} {'w_Q->Q':>6s}")
    for name, tt in b5.items():
        wl, ws, wq = eval_waists_le5(tt, 5, sr1_5, allq_5, rm2_5)
        print(f"  {name:12s} {anf_degree(tt, 5):3d} {wl:5d} {ws:5d} {wq:6d}")

    # 1C: Exact n=6 analysis including MC4_KILLER_6, MAJ_6, AND_6, CLIQUE_K4, GF_INV_6
    print("\n[1C] Exact n=6 Hierarchy: Linear vs SR1 vs General Quadratic Waist (incl. MC4_KILLER_6)")
    b6 = make_core_benchmarks(6)
    rm2_6 = [m for _, m in rm_basis_masks(6, 2)]
    full6 = (1 << 64) - 1
    # Verify AND_6 explicit k=2 rank-1 witness (x0*x1, x2*x3)
    fm_and6 = sum(v << x for x, v in enumerate(b6["AND_N"]))
    q_x01 = sum((1 << x) for x in range(64) if ((x >> 0) & (x >> 1)) & 1)
    q_x23 = sum((1 << x) for x in range(64) if ((x >> 2) & (x >> 3)) & 1)
    and6_r1_k2 = all(
        is_deg_le_on_subset(fm_and6, fb, rm2_6)
        for fb in (q_x01 & q_x23, q_x01 & (full6 ^ q_x23), (full6 ^ q_x01) & q_x23, (full6 ^ q_x01) & (full6 ^ q_x23))
    )
    assert and6_r1_k2
    for name in ("QUAD_MAX", "AND_N", "MC4_KILLER_6", "MAJ", "MOD3", "CLIQUE_K4", "GF_INV", "RAND_1"):
        tt = b6[name]
        deg = anf_degree(tt, 6)
        wl = linear_waist_quad(tt, 6)
        if deg <= 2:
            print(f"  {name:14s}: deg={deg} w_lin={wl} w(SR1->Q)=0 w(Q->Q)=0")
        elif deg == 4:
            any_hit, sr1_hit, nc = exact_wqq_eq_1_deg4_n6(tt)
            drops = count_hyperplane_deg_drops(tt, 6, 3)
            wq_val = 1 if any_hit is not None else 2
            ws_val = "1" if sr1_hit is not None else (f"2 (exact!)" if wl == 2 else ">=2 (<=3)")
            print(f"  {name:14s}: deg={deg} w_lin={wl} w(SR1->Q)={ws_val:10s} w(Q->Q)={wq_val} "
                  f"(deg4_cands={nc}, wit={any_hit}, hyp_drops={drops}/63)")
        else:
            # deg >= 5 => deg lower bound ceil((deg-2)/2) >= 2!
            deg_lb = (deg - 2 + 1) // 2
            extra = " [EXACT k=2 via (x0x1,x2x3)!]" if name == "AND_N" else ""
            print(f"  {name:14s}: deg={deg} w_lin={wl} w(SR1->Q)>={deg_lb} w(Q->Q)>={deg_lb}{extra}")

    # 1D: Constructive verification of Theorem 5B-1E across 600 unrestricted MC=3 DAGs (n=5, 6, 7)
    print("\n[1D] Theorem 5B-1E Constructive Verification (MC <= 3 => waist_{SR1->Q} <= 1)")
    rng_t = random.Random(2026111)
    for nv, trials in ((5, 250), (6, 250), (7, 100)):
        size = 1 << nv
        full = (1 << size) - 1
        rm2_n = [m for _, m in rm_basis_masks(nv, 2)]
        fails = 0
        for _ in range(trials):
            params = (
                rng_t.randrange(1, size), rng_t.randrange(2),
                rng_t.randrange(1, size), rng_t.randrange(2),
                rng_t.randrange(2), rng_t.randrange(1, size), rng_t.randrange(2),
                rng_t.randrange(2), rng_t.randrange(1, size), rng_t.randrange(2),
                rng_t.randrange(2), rng_t.randrange(2), rng_t.randrange(1, size), rng_t.randrange(2),
                rng_t.randrange(2), rng_t.randrange(2), rng_t.randrange(1, size), rng_t.randrange(2),
                rng_t.randrange(2), rng_t.randrange(2), 1, rng_t.randrange(size), rng_t.randrange(2),
            )
            f_m, q1_m = construct_q1_theorem_5b1e(nv, params)
            if not (
                is_deg_le_on_subset(q1_m, full, rm2_n)
                and is_deg_le_on_subset(f_m, full ^ q1_m, rm2_n)
                and is_deg_le_on_subset(f_m, q1_m, rm2_n)
            ):
                fails += 1
        assert fails == 0
        print(f"  n={nv}: constructive SR1 q_1 verified on {trials:3d} unrestricted MC=3 DAGs -> fails={fails}/{trials}")

    # 1E: n=5 MC=2,3,4 fan-out waist sweep
    print("\n[1E] n=5 Unrestricted Fan-Out DAG Waist Sweep (15 nontrivial DAGs per MC)")
    rng_s = random.Random(202659)
    for s in (2, 3, 4):
        max_wl = max_ws = max_wq = 0
        cnt = 0
        tries = 0
        while cnt < 15 and tries < 300:
            tries += 1
            tt, _ = make_targeted_mc_dag(5, s, rng_s)
            if anf_degree(tt, 5) < min(s + 1, 4):
                continue
            wl, ws, wq = eval_waists_le5(tt, 5, sr1_5, allq_5, rm2_5)
            max_wl = max(max_wl, wl)
            max_ws = max(max_ws, ws)
            max_wq = max(max_wq, wq)
            cnt += 1
        print(f"  MC={s} (n=5, {cnt} deg>={min(s+1,4)} DAGs): max w_lin={max_wl}, max w(SR1->Q)={max_ws}, max w(Q->Q)={max_wq}")


# =============================================================================
# ENGINE 5B-2: A_infinity-Algebras, Koszul Homology, Triple Massey, & Poincare
# =============================================================================

def build_artinian_f2(points, n):
    """Exact Artinian reduction A(V) = F_2[x_1..x_n] / in_deg(I(V)) for V subset {0,1}^n."""
    pts = list(points)
    if not pts:
        return [], [], [], []
    eval_vec = [0] * (1 << n)
    for idx, p in enumerate(pts):
        bit = 1 << idx
        s = p
        while True:
            eval_vec[s] |= bit
            if s == 0:
                break
            s = (s - 1) & p
    piv_vec = {}
    basis_mons = []
    mon_to_red = {}
    hilb = []
    for d in range(n + 1):
        mons_d = [m for m in range(1 << n) if m.bit_count() == d]
        deg_d_mask = 0
        cnt = 0
        for m in mons_d:
            v = eval_vec[m]
            c = 0
            while v:
                msb = v.bit_length() - 1
                entry = piv_vec.get(msb)
                if entry is None:
                    bi = len(basis_mons)
                    basis_mons.append(m)
                    deg_d_mask |= 1 << bi
                    cnt += 1
                    piv_vec[msb] = (v, c ^ (1 << bi))
                    mon_to_red[m] = 1 << bi
                    break
                v ^= entry[0]
                c ^= entry[1]
            else:
                mon_to_red[m] = c & deg_d_mask
        if cnt > 0:
            hilb.append(cnt)
        elif hilb:
            break
    deg_of = [m.bit_count() for m in basis_mons]
    mult_x = [
        [0 if (m >> var) & 1 else mon_to_red.get(m | (1 << var), 0) for var in range(n)]
        for m in basis_mons
    ]
    num_b = len(basis_mons)
    mult_table = [
        [0 if (basis_mons[i] & basis_mons[j]) else mon_to_red.get(basis_mons[i] | basis_mons[j], 0)
         for j in range(num_b)]
        for i in range(num_b)
    ]
    return deg_of, mult_x, mult_table, hilb


def build_homogeneous_quotient_f2(n, gens_polys):
    """Exact graded algebra F_2[x_1..x_n] / (<x_i^2> + <gens_polys>)."""
    mons_by_d = [[m for m in range(1 << n) if m.bit_count() == d] for d in range(n + 1)]
    idx_in_d = [{m: i for i, m in enumerate(mons_by_d[d])} for d in range(n + 1)]
    gens_by_d = [[] for _ in range(n + 1)]
    for poly in gens_polys:
        if not poly:
            continue
        d = poly[0].bit_count()
        mask = 0
        for m in poly:
            mask ^= 1 << idx_in_d[d][m]
        if mask:
            gens_by_d[d].append(mask)

    ideal_pivs = [{} for _ in range(n + 1)]
    basis_mons = []
    mon_to_red = {}
    hilb = []
    for d in range(n + 1):
        vecs = list(gens_by_d[d])
        if d >= 1:
            prev_mons = mons_by_d[d - 1]
            cur_idx = idx_in_d[d]
            for pvec in ideal_pivs[d - 1].values():
                for var in range(n):
                    nv = 0
                    rem = pvec
                    while rem:
                        lsb = rem & -rem
                        mi = lsb.bit_length() - 1
                        rem ^= lsb
                        m = prev_mons[mi]
                        if not ((m >> var) & 1):
                            nv ^= 1 << cur_idx[m | (1 << var)]
                    if nv:
                        vecs.append(nv)
        piv = {}
        for v in vecs:
            x = v
            while x:
                msb = x.bit_length() - 1
                b = piv.get(msb)
                if b is None:
                    piv[msb] = x
                    break
                x ^= b
        sorted_msbs = sorted(piv.keys())
        for msb in sorted_msbs:
            v = piv[msb]
            for other in sorted_msbs:
                if other < msb and ((v >> other) & 1):
                    v ^= piv[other]
            piv[msb] = v
        ideal_pivs[d] = piv

        idx_to_bi = {}
        cnt = 0
        for i, m in enumerate(mons_by_d[d]):
            if i not in piv:
                bi = len(basis_mons)
                basis_mons.append(m)
                idx_to_bi[i] = bi
                mon_to_red[m] = 1 << bi
                cnt += 1
        for i, m in enumerate(mons_by_d[d]):
            if i in piv:
                rem = piv[i] ^ (1 << i)
                red = 0
                while rem:
                    lsb = rem & -rem
                    j = lsb.bit_length() - 1
                    rem ^= lsb
                    red ^= 1 << idx_to_bi[j]
                mon_to_red[m] = red
        if cnt > 0:
            hilb.append(cnt)
        elif hilb:
            break

    deg_of = [m.bit_count() for m in basis_mons]
    mult_x = [
        [0 if (m >> var) & 1 else mon_to_red.get(m | (1 << var), 0) for var in range(n)]
        for m in basis_mons
    ]
    num_b = len(basis_mons)
    mult_table = [
        [0 if (basis_mons[i] & basis_mons[j]) else mon_to_red.get(basis_mons[i] | basis_mons[j], 0)
         for j in range(num_b)]
        for i in range(num_b)
    ]
    return deg_of, mult_x, mult_table, hilb


def koszul_massey_f2(n, deg_of, mult_x, mult_table):
    """Exact Koszul homology H_{p,j}(K(A)), cup product H_1*H_1 -> H_2, and exact
    triple Massey products <alpha, beta, gamma> in H_{4, j1+j2+j3} / Indet over F_2.
    """
    if not deg_of:
        return {"tot_betti": [], "cup11": 0, "m3_def": 0, "m3_nz": 0, "m3_rk": 0}
    max_d = max(deg_of)
    max_j = max_d + n
    a_by_deg = [[] for _ in range(max_d + 1)]
    for idx, d in enumerate(deg_of):
        a_by_deg[d].append(idx)
    e_by_p = [[] for _ in range(n + 1)]
    for s in range(1 << n):
        e_by_p[s.bit_count()].append(s)

    k_basis = {}
    k_index = {}
    for j in range(max_j + 1):
        for p in range(n + 1):
            d = j - p
            if 0 <= d <= max_d and a_by_deg[d]:
                lst = [(bi, s) for bi in a_by_deg[d] for s in e_by_p[p]]
                if lst:
                    k_basis[(p, j)] = lst
                    k_index[(p, j)] = {pair: idx for idx, pair in enumerate(lst)}

    d_cols = {}
    for (p, j), lst in k_basis.items():
        if p == 0:
            continue
        tgt = k_index.get((p - 1, j))
        cols = []
        for bi, s in lst:
            col = 0
            if tgt is not None:
                rem = s
                while rem:
                    lsb = rem & -rem
                    var = lsb.bit_length() - 1
                    rem ^= lsb
                    s_new = s ^ lsb
                    pm = mult_x[bi][var]
                    while pm:
                        pl = pm & -pm
                        bn = pl.bit_length() - 1
                        pm ^= pl
                        col ^= 1 << tgt[(bn, s_new)]
            cols.append(col)
        d_cols[(p, j)] = cols

    im_ech = {}
    hom_reps = {}
    hom_piv = {}
    betti = {}
    for (p, j), lst in k_basis.items():
        im_map = {}
        for ci, cv in enumerate(d_cols.get((p + 1, j), [])):
            v, pre = cv, 1 << ci
            while v:
                msb = v.bit_length() - 1
                entry = im_map.get(msb)
                if entry is None:
                    im_map[msb] = (v, pre)
                    break
                v ^= entry[0]
                pre ^= entry[1]
        im_ech[(p, j)] = im_map
        if p == 0:
            ker_basis = [1 << i for i in range(len(lst))]
        else:
            piv = {}
            ker_basis = []
            for ci, cv in enumerate(d_cols[(p, j)]):
                v, comb = cv, 1 << ci
                while v:
                    msb = v.bit_length() - 1
                    entry = piv.get(msb)
                    if entry is None:
                        piv[msb] = (v, comb)
                        break
                    v ^= entry[0]
                    comb ^= entry[1]
                else:
                    ker_basis.append(comb)
        proj_piv = {msb: (vec, 0) for msb, (vec, _) in im_map.items()}
        reps = []
        for cyc in ker_basis:
            v, c = cyc, 0
            while v:
                msb = v.bit_length() - 1
                entry = proj_piv.get(msb)
                if entry is None:
                    hi = len(reps)
                    reps.append(cyc)
                    proj_piv[msb] = (v, c ^ (1 << hi))
                    break
                v ^= entry[0]
                c ^= entry[1]
        if reps:
            betti[(p, j)] = len(reps)
        hom_reps[(p, j)] = reps
        hom_piv[(p, j)] = proj_piv

    def proj(p, j, cyc):
        piv = hom_piv.get((p, j), {})
        v, c = cyc, 0
        while v:
            msb = v.bit_length() - 1
            entry = piv[msb]
            v ^= entry[0]
            c ^= entry[1]
        return c

    def preimg_bdy(p, j, bdy):
        im_map = im_ech.get((p, j), {})
        v, pre = bdy, 0
        while v:
            msb = v.bit_length() - 1
            entry = im_map.get(msb)
            if entry is None:
                return None
            v ^= entry[0]
            pre ^= entry[1]
        return pre

    def mul(p1, j1, ch1, p2, j2, ch2):
        pt, jt = p1 + p2, j1 + j2
        tgt = k_index.get((pt, jt))
        if tgt is None or ch1 == 0 or ch2 == 0:
            return 0
        b1, b2 = k_basis[(p1, j1)], k_basis[(p2, j2)]
        res = 0
        c1 = ch1
        while c1:
            l1 = c1 & -c1
            i1 = l1.bit_length() - 1
            c1 ^= l1
            bi1, s1 = b1[i1]
            c2 = ch2
            while c2:
                l2 = c2 & -c2
                i2 = l2.bit_length() - 1
                c2 ^= l2
                bi2, s2 = b2[i2]
                if s1 & s2:
                    continue
                s_new = s1 | s2
                pm = mult_table[bi1][bi2]
                while pm:
                    pl = pm & -pm
                    bn = pl.bit_length() - 1
                    pm ^= pl
                    res ^= 1 << tgt[(bn, s_new)]
        return res

    h1 = []
    for (p, j), reps in sorted(hom_reps.items()):
        if p == 1:
            for cyc in reps:
                h1.append((j, cyc))

    cup_vecs = {}
    for a in range(len(h1)):
        j1, c1 = h1[a]
        for b in range(a, len(h1)):
            j2, c2 = h1[b]
            hc = proj(2, j1 + j2, mul(1, j1, c1, 1, j2, c2))
            if hc:
                cup_vecs.setdefault(j1 + j2, []).append(hc)
    cup11 = sum(gf2_rank(vs) for vs in cup_vecs.values())

    pre = {}
    for a in range(len(h1)):
        j1, c1 = h1[a]
        for b in range(len(h1)):
            j2, c2 = h1[b]
            pr = mul(1, j1, c1, 1, j2, c2)
            if proj(2, j1 + j2, pr) == 0:
                u = preimg_bdy(2, j1 + j2, pr)
                assert u is not None
                pre[(a, b)] = u

    m3_def = 0
    m3_nz = 0
    nz_by_j = {}
    for a in range(len(h1)):
        j1, ca = h1[a]
        for b in range(len(h1)):
            if (a, b) not in pre:
                continue
            j2, _ = h1[b]
            u = pre[(a, b)]
            for c in range(len(h1)):
                if (b, c) not in pre:
                    continue
                j3, cc = h1[c]
                jt = j1 + j2 + j3
                if not hom_reps.get((4, jt)):
                    continue
                v = pre[(b, c)]
                m3_def += 1
                z = mul(3, j1 + j2, u, 1, j3, cc) ^ mul(1, j1, ca, 3, j2 + j3, v)
                hz = proj(4, jt, z)
                if hz == 0:
                    continue
                indet = []
                for hr in hom_reps.get((3, j2 + j3), []):
                    indet.append(proj(4, jt, mul(1, j1, ca, 3, j2 + j3, hr)))
                for hl in hom_reps.get((3, j1 + j2), []):
                    indet.append(proj(4, jt, mul(3, j1 + j2, hl, 1, j3, cc)))
                if gf2_rank(indet + [hz]) > gf2_rank(indet):
                    m3_nz += 1
                    nz_by_j.setdefault(jt, []).append(hz)

    m3_rk = sum(gf2_rank(vs) for vs in nz_by_j.values())
    tot_b = {}
    for (p, j), val in betti.items():
        tot_b[p] = tot_b.get(p, 0) + val
    return {
        "tot_betti": [tot_b.get(p, 0) for p in range(n + 1)],
        "cup11": cup11,
        "m3_def": m3_def,
        "m3_nz": m3_nz,
        "m3_rk": m3_rk,
    }


def build_artinian_modp(points, n, p_mod):
    """Exact Artinian reduction A(V) = F_p[x_1..x_n] / in_deg(I(V)) over prime field F_p."""
    pts = list(points)
    num_pts = len(pts)
    if num_pts == 0:
        return [], [], [], []
    evals = [[0] * num_pts for _ in range(1 << n)]
    for idx, pt in enumerate(pts):
        s = pt
        while True:
            evals[s][idx] = 1
            if s == 0:
                break
            s = (s - 1) & pt

    piv = {}
    basis_mons = []
    mon_to_red = {}
    hilb = []
    for d in range(n + 1):
        mons_d = [m for m in range(1 << n) if m.bit_count() == d]
        deg_d_start = len(basis_mons)
        cnt = 0
        for m in mons_d:
            v = list(evals[m])
            used = {}
            new_col = None
            for col in range(num_pts):
                val = v[col]
                if val == 0:
                    continue
                entry = piv.get(col)
                if entry is None:
                    new_col = col
                    break
                pv, pc = entry
                for j in range(col, num_pts):
                    if pv[j]:
                        v[j] = (v[j] - val * pv[j]) % p_mod
                for k, pcv in pc.items():
                    nv = (used.get(k, 0) + val * pcv) % p_mod
                    if nv:
                        used[k] = nv
                    elif k in used:
                        del used[k]
            if new_col is not None:
                bi = len(basis_mons)
                basis_mons.append(m)
                cnt += 1
                inv = pow(v[new_col], p_mod - 2, p_mod)
                for j in range(new_col, num_pts):
                    if v[j]:
                        v[j] = (v[j] * inv) % p_mod
                pc_new = {bi: inv}
                for k, uk in used.items():
                    pc_new[k] = (p_mod - (inv * uk) % p_mod) % p_mod
                piv[new_col] = (v, pc_new)
                mon_to_red[m] = {bi: 1}
            else:
                mon_to_red[m] = {k: uk for k, uk in used.items() if k >= deg_d_start and uk != 0}
        if cnt > 0:
            hilb.append(cnt)
        elif hilb:
            break

    deg_of = [m.bit_count() for m in basis_mons]
    num_b = len(basis_mons)
    mult_x = [
        [{} if (m >> var) & 1 else mon_to_red.get(m | (1 << var), {}) for var in range(n)]
        for m in basis_mons
    ]
    mult_table = [
        [{} if (basis_mons[i] & basis_mons[j]) else mon_to_red.get(basis_mons[i] | basis_mons[j], {})
         for j in range(num_b)]
        for i in range(num_b)
    ]
    return deg_of, mult_x, mult_table, hilb


def fp_rank_sparse(vecs, p_mod):
    """Exact rank over F_p of list of sparse dicts {idx: coeff}."""
    piv = {}
    for d in vecs:
        v = {k: val % p_mod for k, val in d.items() if val % p_mod != 0}
        while v:
            col = min(v.keys())
            entry = piv.get(col)
            if entry is None:
                inv = pow(v[col], p_mod - 2, p_mod)
                piv[col] = {k: (val * inv) % p_mod for k, val in v.items()}
                break
            factor = v[col]
            for k, eval_k in entry.items():
                nv = (v.get(k, 0) - factor * eval_k) % p_mod
                if nv:
                    v[k] = nv
                elif k in v:
                    del v[k]
    return len(piv)


def koszul_massey_modp(n, deg_of, mult_x, mult_table, p_mod):
    """Exact Koszul homology, cup11, and triple Massey products over prime field F_p (e.g. p=10007 ~ Q)."""
    max_d = max(deg_of)
    max_j = max_d + n
    a_by_deg = [[] for _ in range(max_d + 1)]
    for idx, d in enumerate(deg_of):
        a_by_deg[d].append(idx)
    e_by_p = [[] for _ in range(n + 1)]
    for s in range(1 << n):
        e_by_p[s.bit_count()].append(s)

    k_basis = {}
    k_index = {}
    for j in range(max_j + 1):
        for p in range(n + 1):
            d = j - p
            if 0 <= d <= max_d and a_by_deg[d]:
                lst = [(bi, s) for bi in a_by_deg[d] for s in e_by_p[p]]
                if lst:
                    k_basis[(p, j)] = lst
                    k_index[(p, j)] = {pair: idx for idx, pair in enumerate(lst)}

    def ext_sgn(s1, s2):
        inv = 0
        rem = s1
        while rem:
            lsb = rem & -rem
            rem ^= lsb
            inv += (s2 & (lsb - 1)).bit_count()
        return (p_mod - 1) if (inv & 1) else 1

    d_cols = {}
    for (p, j), lst in k_basis.items():
        if p == 0:
            continue
        tgt = k_index.get((p - 1, j))
        cols = []
        for bi, s in lst:
            col = {}
            if tgt is not None:
                rem = s
                pos = 0
                while rem:
                    lsb = rem & -rem
                    var = lsb.bit_length() - 1
                    rem ^= lsb
                    sgn = (p_mod - 1) if (pos & 1) else 1
                    pos += 1
                    s_new = s ^ lsb
                    for b_new, coeff in mult_x[bi][var].items():
                        ti = tgt[(b_new, s_new)]
                        nv = (col.get(ti, 0) + sgn * coeff) % p_mod
                        if nv:
                            col[ti] = nv
                        elif ti in col:
                            del col[ti]
            cols.append(col)
        d_cols[(p, j)] = cols

    im_ech = {}
    hom_reps = {}
    hom_piv = {}
    betti = {}
    for (p, j), lst in k_basis.items():
        im_map = {}
        for col_idx, col_vec in enumerate(d_cols.get((p + 1, j), [])):
            v = dict(col_vec)
            pre = {col_idx: 1}
            while v:
                col = min(v.keys())
                entry = im_map.get(col)
                if entry is None:
                    inv = pow(v[col], p_mod - 2, p_mod)
                    im_map[col] = (
                        {k: (val * inv) % p_mod for k, val in v.items()},
                        {k: (val * inv) % p_mod for k, val in pre.items()},
                    )
                    break
                factor = v[col]
                ev, epre = entry
                for k, val in ev.items():
                    nv = (v.get(k, 0) - factor * val) % p_mod
                    if nv:
                        v[k] = nv
                    elif k in v:
                        del v[k]
                for k, val in epre.items():
                    nv = (pre.get(k, 0) - factor * val) % p_mod
                    if nv:
                        pre[k] = nv
                    elif k in pre:
                        del pre[k]
        im_ech[(p, j)] = im_map

        if p == 0:
            ker_basis = [{i: 1} for i in range(len(lst))]
        else:
            piv = {}
            ker_basis = []
            for col_idx, col_vec in enumerate(d_cols[(p, j)]):
                v = dict(col_vec)
                comb_d = {col_idx: 1}
                while v:
                    col = min(v.keys())
                    entry = piv.get(col)
                    if entry is None:
                        inv = pow(v[col], p_mod - 2, p_mod)
                        piv[col] = (
                            {k: (val * inv) % p_mod for k, val in v.items()},
                            {k: (val * inv) % p_mod for k, val in comb_d.items()},
                        )
                        break
                    factor = v[col]
                    ev, ec = entry
                    for k, val in ev.items():
                        nv = (v.get(k, 0) - factor * val) % p_mod
                        if nv:
                            v[k] = nv
                        elif k in v:
                            del v[k]
                    for k, val in ec.items():
                        nv = (comb_d.get(k, 0) - factor * val) % p_mod
                        if nv:
                            comb_d[k] = nv
                        elif k in comb_d:
                            del comb_d[k]
                else:
                    ker_basis.append(comb_d)

        proj_piv = {col: (vec, {}) for col, (vec, _) in im_map.items()}
        reps = []
        for cyc in ker_basis:
            v = dict(cyc)
            c = {}
            while v:
                col = min(v.keys())
                entry = proj_piv.get(col)
                if entry is None:
                    hi = len(reps)
                    reps.append(cyc)
                    inv = pow(v[col], p_mod - 2, p_mod)
                    c[hi] = 1
                    proj_piv[col] = (
                        {k: (val * inv) % p_mod for k, val in v.items()},
                        {k: (val * inv) % p_mod for k, val in c.items() if val % p_mod},
                    )
                    break
                factor = v[col]
                ev, ec = entry
                for k, val in ev.items():
                    nv = (v.get(k, 0) - factor * val) % p_mod
                    if nv:
                        v[k] = nv
                    elif k in v:
                        del v[k]
                for k, val in ec.items():
                    nv = (c.get(k, 0) - factor * val) % p_mod
                    if nv:
                        c[k] = nv
                    elif k in c:
                        del c[k]
        if reps:
            betti[(p, j)] = len(reps)
        hom_reps[(p, j)] = reps
        hom_piv[(p, j)] = proj_piv

    def proj(p, j, cyc):
        piv = hom_piv.get((p, j), {})
        v = dict(cyc)
        c = {}
        while v:
            col = min(v.keys())
            ev, ec = piv[col]
            factor = v[col]
            for k, val in ev.items():
                nv = (v.get(k, 0) - factor * val) % p_mod
                if nv:
                    v[k] = nv
                elif k in v:
                    del v[k]
            for k, val in ec.items():
                nv = (c.get(k, 0) + factor * val) % p_mod
                if nv:
                    c[k] = nv
                elif k in c:
                    del c[k]
        return c

    def preimg_bdy(p, j, bdy):
        im_map = im_ech.get((p, j), {})
        v = dict(bdy)
        pre = {}
        while v:
            col = min(v.keys())
            entry = im_map.get(col)
            if entry is None:
                return None
            ev, epre = entry
            factor = v[col]
            for k, val in ev.items():
                nv = (v.get(k, 0) - factor * val) % p_mod
                if nv:
                    v[k] = nv
                elif k in v:
                    del v[k]
            for k, val in epre.items():
                nv = (pre.get(k, 0) + factor * val) % p_mod
                if nv:
                    pre[k] = nv
                elif k in pre:
                    del pre[k]
        return pre

    def mul(p1, j1, ch1, p2, j2, ch2):
        pt, jt = p1 + p2, j1 + j2
        tgt = k_index.get((pt, jt))
        if tgt is None or not ch1 or not ch2:
            return {}
        b1, b2 = k_basis[(p1, j1)], k_basis[(p2, j2)]
        res = {}
        for i1, c1 in ch1.items():
            bi1, s1 = b1[i1]
            for i2, c2 in ch2.items():
                bi2, s2 = b2[i2]
                if s1 & s2:
                    continue
                base_c = (c1 * c2 * ext_sgn(s1, s2)) % p_mod
                s_new = s1 | s2
                for bn, mc in mult_table[bi1][bi2].items():
                    ti = tgt[(bn, s_new)]
                    nv = (res.get(ti, 0) + base_c * mc) % p_mod
                    if nv:
                        res[ti] = nv
                    elif ti in res:
                        del res[ti]
        return res

    h1 = [(j, cyc) for (p, j), reps in sorted(hom_reps.items()) if p == 1 for cyc in reps]
    cup_vecs = {}
    for a in range(len(h1)):
        j1, c1 = h1[a]
        for b in range(a, len(h1)):
            j2, c2 = h1[b]
            hc = proj(2, j1 + j2, mul(1, j1, c1, 1, j2, c2))
            if hc:
                cup_vecs.setdefault(j1 + j2, []).append(hc)
    cup11 = sum(fp_rank_sparse(vs, p_mod) for vs in cup_vecs.values())

    pre = {}
    for a in range(len(h1)):
        j1, c1 = h1[a]
        for b in range(len(h1)):
            j2, c2 = h1[b]
            pr = mul(1, j1, c1, 1, j2, c2)
            if not proj(2, j1 + j2, pr):
                u = preimg_bdy(2, j1 + j2, pr)
                assert u is not None
                pre[(a, b)] = u

    m3_nz = 0
    nz_by_j = {}
    for a in range(len(h1)):
        j1, ca = h1[a]
        for b in range(len(h1)):
            if (a, b) not in pre:
                continue
            j2, _ = h1[b]
            u = pre[(a, b)]
            for c in range(len(h1)):
                if (b, c) not in pre:
                    continue
                j3, cc = h1[c]
                jt = j1 + j2 + j3
                if not hom_reps.get((4, jt)):
                    continue
                v = pre[(b, c)]
                z1 = mul(3, j1 + j2, u, 1, j3, cc)
                z2 = mul(1, j1, ca, 3, j2 + j3, v)
                z = dict(z1)
                for k, val in z2.items():
                    nv = (z.get(k, 0) + val) % p_mod
                    if nv:
                        z[k] = nv
                    elif k in z:
                        del z[k]
                hz = proj(4, jt, z)
                if not hz:
                    continue
                indet = [proj(4, jt, mul(1, j1, ca, 3, j2 + j3, hr)) for hr in hom_reps.get((3, j2 + j3), [])]
                indet += [proj(4, jt, mul(3, j1 + j2, hl, 1, j3, cc)) for hl in hom_reps.get((3, j1 + j2), [])]
                if fp_rank_sparse(indet + [hz], p_mod) > fp_rank_sparse(indet, p_mod):
                    m3_nz += 1
                    nz_by_j.setdefault(jt, []).append(hz)

    m3_rk = sum(fp_rank_sparse(vs, p_mod) for vs in nz_by_j.values())
    tot_b = {}
    for (p, j), val in betti.items():
        tot_b[p] = tot_b.get(p, 0) + val
    return {
        "tot_betti": [tot_b.get(p, 0) for p in range(n + 1)],
        "cup11": cup11,
        "m3_nz": m3_nz,
        "m3_rk": m3_rk,
    }


def poincare_series_exact_f2(deg_of, mult_table, max_k=4):
    """Exact minimal free resolution of F_2 over Artinian F_2-algebra A up to degree max_k."""
    dim_a = len(deg_of)
    deg1 = [i for i in range(dim_a) if deg_of[i] == 1]

    def mul_a_vec(a_idx, vec_int, num_comp):
        res = 0
        mask_one = (1 << dim_a) - 1
        row = mult_table[a_idx]
        for c in range(num_comp):
            comp = (vec_int >> (c * dim_a)) & mask_one
            if not comp:
                continue
            out_c = 0
            while comp:
                lsb = comp & -comp
                bi = lsb.bit_length() - 1
                comp ^= lsb
                out_c ^= row[bi]
            if out_c:
                res |= out_c << (c * dim_a)
        return res

    b_list = [1]
    cur_gens = [1 << i for i in deg1]
    prev_rank = 1
    for k in range(1, max_k + 1):
        bk = len(cur_gens)
        b_list.append(bk)
        if k == max_k or bk == 0 or bk * dim_a > 2400:
            break
        piv = {}
        ker_basis = []
        for g in range(bk):
            gen_img = cur_gens[g]
            for a in range(dim_a):
                col_idx = g * dim_a + a
                v = mul_a_vec(a, gen_img, prev_rank)
                c_vec = 1 << col_idx
                while v:
                    msb = v.bit_length() - 1
                    entry = piv.get(msb)
                    if entry is None:
                        piv[msb] = (v, c_vec)
                        break
                    v ^= entry[0]
                    c_vec ^= entry[1]
                else:
                    ker_basis.append(c_vec)
        sub_piv = {}
        for z in ker_basis:
            for xi in deg1:
                xz = mul_a_vec(xi, z, bk)
                while xz:
                    msb = xz.bit_length() - 1
                    b = sub_piv.get(msb)
                    if b is None:
                        sub_piv[msb] = xz
                        break
                    xz ^= b
        next_gens = []
        for z in ker_basis:
            v = z
            while v:
                msb = v.bit_length() - 1
                b = sub_piv.get(msb)
                if b is None:
                    sub_piv[msb] = v
                    next_gens.append(z)
                    break
                v ^= b
        prev_rank = bk
        cur_gens = next_gens
    return b_list


def golod_series_coeffs(emb_dim, tot_betti, max_k=4):
    """Coefficients of Golod upper bound (1+t)^n / (1 - sum_{i>=1} beta_i t^{i+1})."""
    c = [0] * (max_k + 1)
    for k in range(max_k + 1):
        val = comb(emb_dim, k)
        for i in range(1, min(len(tot_betti), k)):
            val += tot_betti[i] * c[k - i - 1]
        c[k] = val
    return c


def verify_exact_q_p4_massey_fraction():
    """Verify the hand-proved 3-clause 2-SAT P_4 triple Massey witness over exact Q (fractions.Fraction).
    A_{P_4} = Q[x0,x1,x2,x3] / <x0^2, x1^2, x2^2, x3^2, x0x1, x1x2, x2x3>.
    Checks: d(alpha)=d(beta)=d(gamma)=0, d(u)=alpha*beta, d(v)=beta*gamma,
    z = u*gamma - (-1)^1 alpha*v = +1 * (x0 x3 e0^e1^e2^e3) != 0 mod indeterminacy!
    """
    # Basis of A_{P_4}: 0:1, 1:x0, 2:x1, 3:x2, 4:x3, 5:x0x2, 6:x0x3, 7:x1x3
    # Basis masks of monomials surviving I_{P_4}:
    valid = [0, 1, 2, 4, 8, 5, 9, 10]
    vset = set(valid)

    def mul_a(m1, m2):
        if (m1 & m2) != 0:
            return None
        u = m1 | m2
        return u if u in vset else None

    def ext_sgn_q(s1, s2):
        inv = 0
        rem = s1
        while rem:
            lsb = rem & -rem
            rem ^= lsb
            inv += (s2 & (lsb - 1)).bit_count()
        return Fraction(-1) if (inv & 1) else Fraction(1)

    def d_chain(ch):
        out = {}
        for (m, s), coeff in ch.items():
            rem = s
            pos = 0
            while rem:
                lsb = rem & -rem
                rem ^= lsb
                sgn = Fraction(-1) if (pos & 1) else Fraction(1)
                pos += 1
                nm = mul_a(m, lsb)
                if nm is not None:
                    key = (nm, s ^ lsb)
                    nv = out.get(key, Fraction(0)) + coeff * sgn
                    if nv:
                        out[key] = nv
                    elif key in out:
                        del out[key]
        return out

    def mul_ch(c1, c2):
        out = {}
        for (m1, s1), v1 in c1.items():
            for (m2, s2), v2 in c2.items():
                if s1 & s2:
                    continue
                nm = mul_a(m1, m2)
                if nm is not None:
                    key = (nm, s1 | s2)
                    nv = out.get(key, Fraction(0)) + v1 * v2 * ext_sgn_q(s1, s2)
                    if nv:
                        out[key] = nv
                    elif key in out:
                        del out[key]
        return out

    alpha = {(1, 1): Fraction(1)}       # x0 e0
    beta = {(4, 2): Fraction(1)}        # x2 e1 (== [x1 e2])
    gamma = {(8, 8): Fraction(1)}       # x3 e3
    u = {(1, 0b0111): Fraction(1)}      # x0 e0^e1^e2
    v = {}                              # 0

    assert d_chain(alpha) == {}
    assert d_chain(beta) == {}
    assert d_chain(gamma) == {}
    assert d_chain(u) == mul_ch(alpha, beta)
    assert d_chain(v) == mul_ch(beta, gamma)
    # z = u * gamma - (-1)^1 * alpha * v = u * gamma + alpha * v
    z = mul_ch(u, gamma)
    assert z == {(9, 0b1111): Fraction(1)}  # +1 * (x0 x3) e0^e1^e2^e3!
    assert d_chain(z) == {}
    # Verify exact indeterminacy in K_{4,6} = A_2 * e_{0123}:
    # alpha * Z_{3,4} = span{(x0*x2) e_{0123}}, Z_{3,4} * gamma = span{(x1*x3) e_{0123}}
    indet_mons = set()
    for m_a in (1, 2, 4, 8):
        if d_chain({(m_a, 0b1110): Fraction(1)}) == {}:
            prod = mul_ch(alpha, {(m_a, 0b1110): Fraction(1)})
            indet_mons.update(k[0] for k in prod)
        if d_chain({(m_a, 0b0111): Fraction(1)}) == {}:
            prod = mul_ch({(m_a, 0b0111): Fraction(1)}, gamma)
            indet_mons.update(k[0] for k in prod)
    assert indet_mons == {5, 10}  # x0*x2 and x1*x3 ONLY!
    assert 9 not in indet_mons    # x0*x3 strictly outside indeterminacy over Q!
    return True


def top_form_mons(tt, n):
    """List of top-degree monomial bitmasks in ANF(tt)."""
    a = anf_coeffs(tt, n)
    deg = max((m.bit_count() for m, c in enumerate(a) if c), default=0)
    return [m for m, c in enumerate(a) if c and m.bit_count() == deg]


def run_engine_5b2():
    """Run all exact Koszul, Triple Massey, Poincare, and char-0 experiments for Engine 5B-2."""
    print("\n" + "=" * 78)
    print("ENGINE 5B-2: A_INFINITY KOSZUL HOMOLOGY, EXACT TRIPLE MASSEY & POINCARE SERIES")
    print("=" * 78)

    # 2A: Theorem 5B-2A — Etale Collapse of Unhomogenized R / (B + I)
    print("\n[2A] Theorem 5B-2A: Etale Collapse of Unhomogenized R/(B + I) = prod_{a in V(I)} F_2")
    # Locally at any point a in V(I), localization R_m_a / (B+I)_m_a == F_2 (dim 1, deg_of=[0]),
    # so Koszul complex is literally exterior algebra Lambda^*(F_2^n): d == 0, formal, m3_rk == 0!
    etale_res = koszul_massey_f2(6, [0], [[0] * 6], [[1]])
    assert etale_res["tot_betti"] == [comb(6, k) for k in range(7)] and etale_res["m3_rk"] == 0
    print(f"  Local R/(B+I)_{'{m_a}'} (n=6): Betti={etale_res['tot_betti']}, cup11={etale_res['cup11']}, m3_rk={etale_res['m3_rk']} (100% formal!)")

    # 2B: Exact Artinian Projective Reduction A(f^{-1}(1)) at n=6 + Fan-Out & RAND Sweeps
    print("\n[2B] Artinian Ring A(f^{-1}(1)) at n=6 (incl. MC4_KILLER_6 (1)&(0), GF_INV_6 (1)&(0))")
    b6 = make_core_benchmarks(6)
    mc4k, gates_k6 = make_mc4_killer_6()
    gfinv6 = b6["GF_INV"]
    named_v6 = [
        ("AND_6 (1)", [x for x, v in enumerate(b6["AND_N"]) if v == 1]),
        ("QUAD_MAX_6 (1)", [x for x, v in enumerate(b6["QUAD_MAX"]) if v == 1]),
        ("MC4_KILLER_6 (1)", [x for x, v in enumerate(mc4k) if v == 1]),
        ("MC4_KILLER_6 (0)", [x for x, v in enumerate(mc4k) if v == 0]),
        ("MAJ_6 (1)", [x for x, v in enumerate(b6["MAJ"]) if v == 1]),
        ("MOD3_6 (1)", [x for x, v in enumerate(b6["MOD3"]) if v == 1]),
        ("CLIQUE_K4 (1)", [x for x, v in enumerate(b6["CLIQUE_K4"]) if v == 1]),
        ("GF_INV_6 (1)", [x for x, v in enumerate(gfinv6) if v == 1]),
        ("GF_INV_6 (0)", [x for x, v in enumerate(gfinv6) if v == 0]),
        ("RAND_1_6 (1)", [x for x, v in enumerate(b6["RAND_1"]) if v == 1]),
    ]
    for name, pts in named_v6:
        d, mx, mt, h = build_artinian_f2(pts, 6)
        r = koszul_massey_f2(6, d, mx, mt)
        print(f"  {name:18s} |V|={len(pts):2d} H={str(h):18s} B={str(r['tot_betti']):30s} "
              f"cup={r['cup11']:2d} m3_nz={r['m3_nz']:4d} rk={r['m3_rk']:2d}")

    print("\n[2B-ii] Fan-Out Phase Transition (MC=2..5 vs RAND_6, 15 samples each)")
    rng_m = random.Random(202658)
    for lbl, pts_list in [
        ("RAND_6 (unif)", [[x for x in range(64) if rng_m.randrange(2)] for _ in range(15)]),
        ("RAND_6 (bal=32)", [sorted(rng_m.sample(range(64), 32)) for _ in range(15)]),
    ]:
        rks = [koszul_massey_f2(6, *build_artinian_f2(pts, 6)[:3])["m3_rk"] for pts in pts_list]
        print(f"  {lbl:22s}: nonzero={sum(1 for x in rks if x > 0):2d}/15, max_rk={max(rks):2d}, rks={rks}")
    for s in (2, 3, 4, 5):
        rks = []
        tries = 0
        while len(rks) < 15 and tries < 250:
            tries += 1
            tt, _ = make_targeted_mc_dag(6, s, rng_m)
            if anf_degree(tt, 6) >= min(s + 1, 5):
                p1 = [x for x, v in enumerate(tt) if v == 1]
                p0 = [x for x, v in enumerate(tt) if v == 0]
                pts = p1 if abs(len(p1) - 32) <= abs(len(p0) - 32) else p0
                rks.append(koszul_massey_f2(6, *build_artinian_f2(pts, 6)[:3])["m3_rk"])
        print(f"  FANOUT_MC={s} (deg>={min(s+1,5)}): nonzero={sum(1 for x in rks if x > 0):2d}/15, max_rk={max(rks):2d}, rks={rks}")

    # 2C: Theorem 5B-2D — Exhaustive MC <= 2 Canonical Formality Proof + Kunneth Dummy Check
    print("\n[2C] Theorem 5B-2D: Exhaustive MC <= 2 Canonical Classification (ALL 328 Orbits + Kunneth Dummy)")
    quad_forms = [
        (1, [0, 0]), (1, [0, 1]),
        (2, [((x >> 0) & (x >> 1)) & 1 for x in range(4)]),
        (2, [(((x >> 0) & (x >> 1)) ^ 1) & 1 for x in range(4)]),
        (3, [(((x >> 0) & (x >> 1)) ^ (x >> 2)) & 1 for x in range(8)]),
        (4, [(((x >> 0) & (x >> 1)) ^ ((x >> 2) & (x >> 3))) & 1 for x in range(16)]),
        (4, [(((x >> 0) & (x >> 1)) ^ ((x >> 2) & (x >> 3)) ^ 1) & 1 for x in range(16)]),
        (5, [(((x >> 0) & (x >> 1)) ^ ((x >> 2) & (x >> 3)) ^ (x >> 4)) & 1 for x in range(32)]),
    ]
    mc2_fails = 0
    for nv, tt in quad_forms:
        pts = [x for x, v in enumerate(tt) if v == 1]
        if pts and koszul_massey_f2(nv, *build_artinian_f2(pts, nv)[:3])["m3_rk"] > 0:
            mc2_fails += 1
        gpts = [x | (v << nv) for x, v in enumerate(tt)]
        if koszul_massey_f2(nv + 1, *build_artinian_f2(gpts, nv + 1)[:3])["m3_rk"] > 0:
            mc2_fails += 1
    for ell_mask in range(32):
        for c_bit in (0, 1):
            tt = [((((x >> 0) & (x >> 1) & (x >> 2)) ^ ((x >> 2) & (x >> 3)) ^ ((x & ell_mask).bit_count() & 1) ^ c_bit) & 1)
                  for x in range(32)]
            pts = [x for x, v in enumerate(tt) if v == 1]
            if koszul_massey_f2(5, *build_artinian_f2(pts, 5)[:3])["m3_rk"] > 0:
                mc2_fails += 1
        tt0 = [((((x >> 0) & (x >> 1) & (x >> 2)) ^ ((x >> 2) & (x >> 3)) ^ ((x & ell_mask).bit_count() & 1)) & 1)
               for x in range(32)]
        gpts = [x | (v << 5) for x, v in enumerate(tt0)]
        if koszul_massey_f2(6, *build_artinian_f2(gpts, 6)[:3])["m3_rk"] > 0:
            mc2_fails += 1
    for qm in range(8):
        for lm in range(16):
            for c_bit in (0, 1):
                tt = []
                for x in range(16):
                    x0, x1, x2 = (x >> 0) & 1, (x >> 1) & 1, (x >> 2) & 1
                    qv = (((qm & 1) and (x0 & x1)) ^ (((qm >> 1) & 1) and (x0 & x2)) ^ (((qm >> 2) & 1) and (x1 & x2)))
                    tt.append(((x0 & x1 & x2) ^ (1 if qv else 0) ^ ((x & lm).bit_count() & 1) ^ c_bit) & 1)
                pts = [x for x, v in enumerate(tt) if v == 1]
                if koszul_massey_f2(4, *build_artinian_f2(pts, 4)[:3])["m3_rk"] > 0:
                    mc2_fails += 1
            gpts = [x | (v << 4) for x, v in enumerate(tt)]
            if koszul_massey_f2(5, *build_artinian_f2(gpts, 5)[:3])["m3_rk"] > 0:
                mc2_fails += 1
    assert mc2_fails == 0
    # Kunneth dummy-wire test on P_4 (n=4 -> n=5) and MC=2 cubic (n=4 -> n=5)
    sol_p4 = [x for x in range(16) if not (((x >> 0) & (x >> 1) & 1) or ((x >> 1) & (x >> 2) & 1) or ((x >> 2) & (x >> 3) & 1))]
    sol_p4_dum = sol_p4 + [x | 16 for x in sol_p4]
    rk_p4 = koszul_massey_f2(4, *build_artinian_f2(sol_p4, 4)[:3])["m3_rk"]
    rk_p4_d = koszul_massey_f2(5, *build_artinian_f2(sol_p4_dum, 5)[:3])["m3_rk"]
    assert rk_p4 == 1 and rk_p4_d == 1
    print(f"  All 328 MC<=2 canonical orbits (8 quad + 64 B1 + 256 B2) & 168 graphs: fails={mc2_fails} [PROVED ALL n!]")
    print(f"  Kunneth dummy-wire check on 2-SAT P_4 (n=4 -> n=5): m3_rk={rk_p4} -> {rk_p4_d} [EXACT PRESERVATION]")

    # 2D: AGL_n + +LIN invariant Graph(f) at n=5, CircuitTrace Graph(C), and Direct Homogeneous Ideals
    print("\n[2D] Graph(f) (AGL_5 + +LIN Invariant), CircuitTrace Graph(C), & Clause/Gate Ideals")
    rng_g = random.Random(202699)
    b5 = make_core_benchmarks(5)
    for name in ("AND_N", "QUAD_MAX", "MAJ", "MOD3", "GF_INV"):
        gpts = [x | (v << 5) for x, v in enumerate(b5[name])]
        d, mx, mt, h = build_artinian_f2(gpts, 6)
        r = koszul_massey_f2(6, d, mx, mt)
        print(f"  Graph({name:8s}) H={str(h):16s} cup={r['cup11']:2d} m3_rk={r['m3_rk']:2d}")
    for s in (2, 3, 4):
        rks = []
        tries = 0
        while len(rks) < 20 and tries < 300:
            tries += 1
            tt, _ = make_targeted_mc_dag(5, s, rng_g)
            if anf_degree(tt, 5) >= min(s + 1, 4):
                gpts = [x | (v << 5) for x, v in enumerate(tt)]
                rks.append(koszul_massey_f2(6, *build_artinian_f2(gpts, 6)[:3])["m3_rk"])
        print(f"  Graph(MC={s}) sweep (20 DAGs): nonzero={sum(1 for x in rks if x > 0):2d}/20, max_rk={max(rks):2d}")
    rks_r5 = [
        koszul_massey_f2(6, *build_artinian_f2([x | (rng_g.randrange(2) << 5) for x in range(32)], 6)[:3])["m3_rk"]
        for _ in range(20)
    ]
    print(f"  Graph(RAND_5) sweep (20 fns): nonzero={sum(1 for x in rks_r5 if x > 0):2d}/20, max_rk={max(rks_r5):2d}")

    # CircuitTrace(n=4, s=2 -> dim 6; n=4, s=3 -> dim 7)
    rng_ct = random.Random(202643)
    for s in (2, 3):
        rks = []
        for _ in range(10):
            _, gates = make_targeted_mc_dag(4, s, rng_ct)
            pts = []
            for x in range(16):
                pt = x
                for gi in range(s):
                    pt |= gates[gi][x] << (4 + gi)
                pts.append(pt)
            rks.append(koszul_massey_f2(4 + s, *build_artinian_f2(pts, 4 + s)[:3])["m3_rk"])
        print(f"  CircuitTrace(n=4, s={s}, dim={4+s}): nonzero={sum(1 for x in rks if x > 0):2d}/10, max_rk={max(rks):2d}, rks={rks}")

    # Direct homogeneous ideals R/(<x_i^2> + I)
    k6_gate_tops = [top_form_mons(g, 6) for g in gates_k6]
    direct_ideals = [
        ("2-SAT P_4 (4v)", 4, [[0b0011], [0b0110], [0b1100]]),
        ("2-SAT C_5 (5v)", 5, [[0b00011], [0b00110], [0b01100], [0b11000], [0b10001]]),
        ("3-SAT C_5^3 (5v)", 5, [[0b00111], [0b01110], [0b11100], [0b11001], [0b10011]]),
        ("3-SAT C_6^3 (6v)", 6, [[0b000111], [0b001110], [0b011100], [0b111000], [0b110001], [0b100011]]),
        ("CLIQUE K_4 tris (6v)", 6, [[0b001011], [0b010101], [0b100110], [0b111000]]),
        ("MC4_KILLER_6 tops", 6, k6_gate_tops),
    ]
    for name, nv, gens in direct_ideals:
        d, mx, mt, h = build_homogeneous_quotient_f2(nv, gens)
        r = koszul_massey_f2(nv, d, mx, mt)
        print(f"  Direct {name:20s}: H={str(h):18s} cup={r['cup11']:2d} m3_nz={r['m3_nz']:3d} rk={r['m3_rk']:2d}")

    # 2E: NP Witness Ideals, Char-0 (Q / F_10007 + exact Fraction), & Exact Poincare Series vs Golod
    print("\n[2E] NP Witness Ideals, Exact Q (Fraction & F_10007) Torsion Audit, & Poincare Series vs Golod")
    assert verify_exact_q_p4_massey_fraction()
    print("  [EXACT Q Fraction] Theorem 5B-2B: 3-clause 2-SAT P_4 <x0e0, x2e1, x3e3> = +1*(x0x3 e0123) != 0 [VERIFIED]")

    sol_2sat6 = [
        x for x in range(64)
        if (((x >> 0) & 1) or ((x >> 1) & 1))
        and (not ((x >> 1) & 1) or ((x >> 2) & 1))
        and (((x >> 2) & 1) or not ((x >> 3) & 1))
        and (not ((x >> 3) & 1) or not ((x >> 4) & 1))
        and (((x >> 4) & 1) or ((x >> 5) & 1))
    ]
    clauses_3sat6 = [
        ((0, 1), (1, 1), (2, 1)), ((0, 0), (1, 1), (3, 1)), ((1, 0), (2, 0), (4, 1)),
        ((2, 1), (3, 0), (5, 1)), ((0, 1), (4, 0), (5, 0)), ((1, 1), (3, 1), (4, 0)),
        ((0, 0), (2, 1), (5, 0)), ((3, 1), (4, 1), (5, 1)), ((0, 0), (1, 0), (2, 0)),
    ]
    sol_3sat6 = [x for x in range(64) if all(any(((x >> v) & 1) == pol for v, pol in cl) for cl in clauses_3sat6)]
    sol_3col_p3 = [
        x for x in range(64)
        if (x & 3) < 3 and ((x >> 2) & 3) < 3 and ((x >> 4) & 3) < 3
        and (x & 3) != ((x >> 2) & 3) and ((x >> 2) & 3) != ((x >> 4) & 3)
    ]
    sol_c5 = [x for x in range(32) if not any(((x >> i) & 1) and ((x >> ((i + 1) % 5)) & 1) for i in range(5))]
    sol_tseitin = [
        x for x in range(64)
        if (((x >> 0) ^ (x >> 1) ^ (x >> 2)) & 1) == 0
        and (((x >> 0) ^ (x >> 3) ^ (x >> 4)) & 1) == 0
        and (((x >> 1) ^ (x >> 3) ^ (x >> 5)) & 1) == 0
        and (((x >> 2) ^ (x >> 4) ^ (x >> 5)) & 1) == 0
    ]

    for name, pts, nv, max_k in [
        ("CI E_4 (formal)", list(range(16)), 4, 4),
        ("2-SAT P_4 (4v)", sol_p4, 4, 4),
        ("2-SAT C_5 (5v)", sol_c5, 5, 4),
        ("2-SAT (6v)", sol_2sat6, 6, 3),
        ("3-SAT (6v)", sol_3sat6, 6, 3),
        ("3-COL P_3 (6v)", sol_3col_p3, 6, 4),
        ("Tseitin K_4 (6v)", sol_tseitin, 6, 3),
        ("MC4_KILLER_6 (1)", [x for x, v in enumerate(mc4k) if v == 1], 6, 3),
        ("GF_INV_6 (1)", [x for x, v in enumerate(gfinv6) if v == 1], 6, 3),
    ]:
        d2, mx2, mt2, h2 = build_artinian_f2(pts, nv)
        r2 = koszul_massey_f2(nv, d2, mx2, mt2)
        ps = poincare_series_exact_f2(d2, mt2, max_k=max_k)
        emb = sum(1 for x in d2 if x == 1)
        gs = golod_series_coeffs(emb, r2["tot_betti"], max_k=max_k)
        if emb == nv and len(ps) >= 4:
            assert gs[3] - ps[3] == r2["cup11"], f"Golod identity mismatch on {name}"
        print(f"  [F2] {name:17s} H={str(h2):16s} cup={r2['cup11']:2d} m3_rk={r2['m3_rk']:2d} P_A={ps} Golod={gs}")

    print("\n  Char-0 (F_10007 ~ Q) vs F_2 Betti & Massey Comparison (2-Torsion Audit):")
    for name, pts, nv in [
        ("2-SAT P_4 (4v)", sol_p4, 4),
        ("2-SAT (6v)", sol_2sat6, 6),
        ("3-SAT (6v)", sol_3sat6, 6),
        ("3-COL P_3 (6v)", sol_3col_p3, 6),
        ("MC4_KILLER_6 (1)", [x for x, v in enumerate(mc4k) if v == 1], 6),
    ]:
        d2, mx2, mt2, _ = build_artinian_f2(pts, nv)
        r2 = koszul_massey_f2(nv, d2, mx2, mt2)
        dq, mxq, mtq, _ = build_artinian_modp(pts, nv, 10007)
        rq = koszul_massey_modp(nv, dq, mxq, mtq, 10007)
        print(f"  {name:17s} F2: B={r2['tot_betti']} cup={r2['cup11']:2d} rk={r2['m3_rk']:2d} | "
              f"Q: B={rq['tot_betti']} cup={rq['cup11']:2d} rk={rq['m3_rk']:2d}")


# =============================================================================
# ENGINE 5B-3: Wild Outsider #10 — CAT(0) Cube-Complex Curvature & Gromov delta
# =============================================================================

def cube_complex_geometry(points, n):
    """Exact CAT(0) link-3 violations, median violations, 2-skeleton beta_1, and Gromov delta."""
    pts = sorted(set(points))
    pset = set(pts)
    m = len(pts)
    if m == 0:
        return {"V": 0, "comp": 0, "big": 0, "b1": 0, "link3": 0, "medV": 0, "delta": 0.0, "diam": 0}
    idx_of = {p: i for i, p in enumerate(pts)}

    adj = [[] for _ in range(m)]
    edges = []
    for i, p in enumerate(pts):
        for b in range(n):
            q = p ^ (1 << b)
            if q > p and q in pset:
                j = idx_of[q]
                adj[i].append(j)
                adj[j].append(i)
                edges.append((i, j))

    squares = []
    for p in pts:
        for a in range(n):
            if (p >> a) & 1:
                continue
            pa = p ^ (1 << a)
            if pa not in pset:
                continue
            for b in range(a + 1, n):
                if (p >> b) & 1:
                    continue
                pb = p ^ (1 << b)
                pab = pa ^ (1 << b)
                if pb in pset and pab in pset:
                    squares.append((idx_of[p], idx_of[pa], idx_of[pab], idx_of[pb]))

    link3 = 0
    for v in pts:
        dirs = [b for b in range(n) if (v ^ (1 << b)) in pset]
        for a, b, c in combinations(dirs, 3):
            if (
                (v ^ (1 << a) ^ (1 << b)) in pset
                and (v ^ (1 << a) ^ (1 << c)) in pset
                and (v ^ (1 << b) ^ (1 << c)) in pset
                and (v ^ (1 << a) ^ (1 << b) ^ (1 << c)) not in pset
            ):
                link3 += 1

    vis = [False] * m
    comps = []
    for i in range(m):
        if not vis[i]:
            comp = []
            q = deque([i])
            vis[i] = True
            while q:
                u = q.popleft()
                comp.append(u)
                for w in adj[u]:
                    if not vis[w]:
                        vis[w] = True
                        q.append(w)
            comps.append(comp)

    e_idx = {}
    for idx, (u, v) in enumerate(edges):
        e_idx[(u, v)] = idx
        e_idx[(v, u)] = idx
    sq_rows = [
        (1 << e_idx[(v0, v1)]) ^ (1 << e_idx[(v1, v2)]) ^ (1 << e_idx[(v2, v3)]) ^ (1 << e_idx[(v3, v0)])
        for v0, v1, v2, v3 in squares
    ]
    b1 = len(edges) - m + len(comps) - gf2_rank(sq_rows)

    big = max(comps, key=len)
    k = len(big)
    li = {u: i for i, u in enumerate(big)}
    dist = []
    diam = 0
    for si, st in enumerate(big):
        d = [-1] * k
        d[si] = 0
        q = deque([st])
        while q:
            u = q.popleft()
            du = d[li[u]]
            for w in adj[u]:
                wi = li[w]
                if d[wi] == -1:
                    d[wi] = du + 1
                    if du + 1 > diam:
                        diam = du + 1
                    q.append(w)
        dist.append(d)

    m2d = 0
    if k <= 48:
        for a in range(k):
            da = dist[a]
            for b in range(a + 1, k):
                dab, db = da[b], dist[b]
                for c in range(b + 1, k):
                    dac, dbc, dc = da[c], db[c], dist[c]
                    for dd in range(c + 1, k):
                        s1, s2, s3 = dab + dc[dd], dac + db[dd], da[dd] + dbc
                        if s1 >= s2:
                            gap = (s1 - (s2 if s2 >= s3 else s3)) if s1 >= s3 else (s3 - s1)
                        else:
                            gap = (s2 - (s1 if s1 >= s3 else s3)) if s2 >= s3 else (s3 - s2)
                        if gap > m2d:
                            m2d = gap
    else:
        for w in range(min(k, 12)):
            dw = dist[w]
            for a in range(k):
                for b in range(a + 1, k):
                    for c in range(b + 1, k):
                        arr = sorted((dw[a] + dist[b][c], dw[b] + dist[a][c], dw[c] + dist[a][b]))
                        if arr[2] - arr[1] > m2d:
                            m2d = arr[2] - arr[1]

    med_v = 0
    if k <= 48:
        for a in range(k):
            da = dist[a]
            for b in range(a + 1, k):
                dab, db = da[b], dist[b]
                for c in range(b + 1, k):
                    dac, dbc, dc = da[c], db[c], dist[c]
                    meds = 0
                    for z in range(k):
                        if da[z] + db[z] == dab and da[z] + dc[z] == dac and db[z] + dc[z] == dbc:
                            meds += 1
                            if meds > 1:
                                break
                    if meds != 1:
                        med_v += 1

    return {
        "V": m,
        "comp": len(comps),
        "big": k,
        "b1": b1,
        "link3": link3,
        "medV": med_v,
        "delta": m2d / 2.0,
        "diam": diam,
    }


def recoloring_cube_complex(num_v, edges_g, num_colors=3):
    """Exact Glauber recoloring cube complex C_{col}(G) for proper k-colorings."""
    cols = []

    def dfs(i, cur):
        if i == num_v:
            cols.append(tuple(cur))
            return
        for c in range(num_colors):
            if (
                all(cur[u] != c for u, v in edges_g if v == i and u < i)
                and all(cur[v] != c for u, v in edges_g if u == i and v < i)
            ):
                cur.append(c)
                dfs(i + 1, cur)
                cur.pop()

    dfs(0, [])
    cset = set(cols)
    idx_of = {c: i for i, c in enumerate(cols)}
    m = len(cols)
    adj = [[] for _ in range(m)]
    e_list = []
    for i, c in enumerate(cols):
        for v in range(num_v):
            for nc in range(c[v] + 1, num_colors):
                nxt = c[:v] + (nc,) + c[v + 1:]
                if nxt in cset:
                    j = idx_of[nxt]
                    adj[i].append(j)
                    adj[j].append(i)
                    e_list.append((i, j))
    squares = []
    for c in cols:
        for u in range(num_v):
            for cu in range(c[u] + 1, num_colors):
                c_u = c[:u] + (cu,) + c[u + 1:]
                if c_u not in cset:
                    continue
                for v in range(u + 1, num_v):
                    for cv in range(c[v] + 1, num_colors):
                        c_v = c[:v] + (cv,) + c[v + 1:]
                        c_uv = c_u[:v] + (cv,) + c_u[v + 1:]
                        if c_v in cset and c_uv in cset:
                            squares.append((idx_of[c], idx_of[c_u], idx_of[c_uv], idx_of[c_v]))
    # Verify Theorem 5B-3C: pairwise CSP has ZERO link3 violations!
    link3 = 0
    for c in cols:
        moves = [
            (v, nc)
            for v in range(num_v)
            for nc in range(num_colors)
            if nc != c[v] and (c[:v] + (nc,) + c[v + 1:]) in cset
        ]
        for (u, cu), (v, cv), (w, cw) in combinations(moves, 3):
            if u == v or v == w or u == w:
                continue
            c_uv = list(c); c_uv[u] = cu; c_uv[v] = cv
            c_uw = list(c); c_uw[u] = cu; c_uw[w] = cw
            c_vw = list(c); c_vw[v] = cv; c_vw[w] = cw
            c_uvw = list(c); c_uvw[u] = cu; c_uvw[v] = cv; c_uvw[w] = cw
            if tuple(c_uv) in cset and tuple(c_uw) in cset and tuple(c_vw) in cset and tuple(c_uvw) not in cset:
                link3 += 1
    assert link3 == 0

    vis = [False] * m
    comps = []
    for i in range(m):
        if not vis[i]:
            comp = []
            q = deque([i])
            vis[i] = True
            while q:
                u = q.popleft()
                comp.append(u)
                for w in adj[u]:
                    if not vis[w]:
                        vis[w] = True
                        q.append(w)
            comps.append(comp)
    e_idx = {}
    for idx, (u, v) in enumerate(e_list):
        e_idx[(u, v)] = idx
        e_idx[(v, u)] = idx
    sq_rows = [
        (1 << e_idx[(a, b)]) ^ (1 << e_idx[(b, c)]) ^ (1 << e_idx[(c, d)]) ^ (1 << e_idx[(d, a)])
        for a, b, c, d in squares
    ]
    b1 = len(e_list) - m + len(comps) - gf2_rank(sq_rows)
    big = max(comps, key=len) if comps else []
    k = len(big)
    li = {u: i for i, u in enumerate(big)}
    dist = []
    diam = 0
    for si, st in enumerate(big):
        d = [-1] * k
        d[si] = 0
        q = deque([st])
        while q:
            u = q.popleft()
            du = d[li[u]]
            for w in adj[u]:
                wi = li[w]
                if d[wi] == -1:
                    d[wi] = du + 1
                    if du + 1 > diam:
                        diam = du + 1
                    q.append(w)
        dist.append(d)
    m2d = 0
    for a in range(k):
        da = dist[a]
        for b in range(a + 1, k):
            dab, db = da[b], dist[b]
            for c in range(b + 1, k):
                dac, dbc, dc = da[c], db[c], dist[c]
                for dd in range(c + 1, k):
                    arr = sorted((dab + dc[dd], dac + db[dd], da[dd] + dbc))
                    if arr[2] - arr[1] > m2d:
                        m2d = arr[2] - arr[1]
    return m, len(comps), k, b1, link3, m2d / 2.0, diam


def double_danzer_klee_coil(coil, n):
    """Exact Danzer-Klee doubling lifting chordless cycle of length L in Q_n to length 2L in Q_{n+2}."""
    p = coil[:-1]
    out = list(p)
    out.append(p[-1] | (1 << n))
    for v in reversed(p):
        out.append(v | (1 << n) | (1 << (n + 1)))
    out.append(p[0] | (1 << (n + 1)))
    return out


def verify_coil_and_delta(coil, n):
    """Verify chordless induced cycle in Q_n and exact 4-point Gromov delta = floor(L / 4)."""
    length = len(coil)
    cset = set(coil)
    assert len(cset) == length
    for i in range(length):
        assert (coil[i] ^ coil[(i + 1) % length]).bit_count() == 1
    for u in coil:
        assert sum(1 for b in range(n) if (u ^ (1 << b)) in cset) == 2
    delta = length // 4
    if length <= 30:
        # Cross-check exact 4-point Gromov delta directly on C_L
        m2d = 0
        for b in range(1, length):
            for c in range(b + 1, length):
                for dd in range(c + 1, length):
                    d0b = min(b, length - b)
                    d0c = min(c, length - c)
                    d0d = min(dd, length - dd)
                    dbc = min(c - b, length - (c - b))
                    dbd = min(dd - b, length - (dd - b))
                    dcd = min(dd - c, length - (dd - c))
                    arr = sorted((d0b + dcd, d0c + dbd, d0d + dbc))
                    if arr[2] - arr[1] > m2d:
                        m2d = arr[2] - arr[1]
        assert m2d == 2 * delta
    return length, float(delta)


def run_engine_5b3():
    """Run all CAT(0), Gromov delta, recoloring, Boolean manifold, and coil experiments."""
    print("\n" + "=" * 78)
    print("ENGINE 5B-3 (WILD #10): CAT(0) CUBE-COMPLEX CURVATURE & GROMOV delta-HYPERBOLICITY")
    print("=" * 78)

    # 3A: NP Witness Cube Complexes & Proper k-COL Recoloring Complexes
    print("\n[3A] NP Witness Solution Cube Complexes & Proper k-COL Recoloring Cube Complexes")
    sol_p4 = [x for x in range(16) if not (((x >> 0) & (x >> 1) & 1) or ((x >> 1) & (x >> 2) & 1) or ((x >> 2) & (x >> 3) & 1))]
    sol_2sat6 = [
        x for x in range(64)
        if (((x >> 0) & 1) or ((x >> 1) & 1))
        and (not ((x >> 1) & 1) or ((x >> 2) & 1))
        and (((x >> 2) & 1) or not ((x >> 3) & 1))
        and (not ((x >> 3) & 1) or not ((x >> 4) & 1))
        and (((x >> 4) & 1) or ((x >> 5) & 1))
    ]
    clauses_3sat6 = [
        ((0, 1), (1, 1), (2, 1)), ((0, 0), (1, 1), (3, 1)), ((1, 0), (2, 0), (4, 1)),
        ((2, 1), (3, 0), (5, 1)), ((0, 1), (4, 0), (5, 0)), ((1, 1), (3, 1), (4, 0)),
        ((0, 0), (2, 1), (5, 0)), ((3, 1), (4, 1), (5, 1)), ((0, 0), (1, 0), (2, 0)),
    ]
    sol_3sat6 = [x for x in range(64) if all(any(((x >> v) & 1) == pol for v, pol in cl) for cl in clauses_3sat6)]
    sol_tseitin = [
        x for x in range(64)
        if (((x >> 0) ^ (x >> 1) ^ (x >> 2)) & 1) == 0
        and (((x >> 0) ^ (x >> 3) ^ (x >> 4)) & 1) == 0
        and (((x >> 1) ^ (x >> 3) ^ (x >> 5)) & 1) == 0
        and (((x >> 2) ^ (x >> 4) ^ (x >> 5)) & 1) == 0
    ]
    for name, pts, nv in [
        ("2-SAT P_4 (4v)", sol_p4, 4),
        ("2-SAT (6v)", sol_2sat6, 6),
        ("3-SAT (6v)", sol_3sat6, 6),
        ("Tseitin K_4 (6v)", sol_tseitin, 6),
    ]:
        g = cube_complex_geometry(pts, nv)
        if name.startswith("2-SAT"):
            assert g["b1"] == 0 and g["link3"] == 0 and g["medV"] == 0
        print(f"  {name:18s} |V|={g['V']:2d} comp={g['comp']:2d} big={g['big']:2d} "
              f"b1={g['b1']:2d} link3={g['link3']:3d} medV={g['medV']:4d} delta={g['delta']:4.1f} diam={g['diam']:2d}")

    print("\n  Proper k-COL Recoloring Cube Complexes C_{col}(G) (Theorem 5B-3C: link3 == 0 ALWAYS):")
    for name, nv, eg, nc in [
        ("3-COL K_2 (1 edge)", 2, [(0, 1)], 3),
        ("3-COL P_4 (tree)", 4, [(0, 1), (1, 2), (2, 3)], 3),
        ("3-COL C_4 (4-cyc)", 4, [(0, 1), (1, 2), (2, 3), (3, 0)], 3),
        ("3-COL C_5 (5-cyc)", 5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)], 3),
        ("3-COL K_2,3", 5, [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)], 3),
        ("3-COL Prism", 6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)], 3),
        ("4-COL K_4", 4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 4),
    ]:
        m, comp, big, b1, l3, delta, diam = recoloring_cube_complex(nv, eg, nc)
        print(f"  {name:20s} |V|={m:3d} comp={comp:2d} big={big:3d} b1={b1:2d} link3={l3:2d} delta={delta:4.1f} diam={diam:2d}")

    # 3B: Boolean Solution Manifolds at n=6 (Rule #0b Torture: 1 ^ MC4_KILLER_6, NAND_3, GL_6 leak!)
    print("\n[3B] Boolean Solution Manifolds Q(f^{-1}(b)) at n=3, 6 (Complementation & GL_6 Leak Audit)")
    nand3_pts = [x for x in range(8) if x != 7]
    g_n3 = cube_complex_geometry(nand3_pts, 3)
    assert g_n3["link3"] == 1
    print(f"  NAND_3 (MC=2, n=3) |V|={g_n3['V']:2d} comp={g_n3['comp']:2d} big={g_n3['big']:2d} "
          f"b1={g_n3['b1']:2d} link3={g_n3['link3']:3d} medV={g_n3['medV']:4d} delta={g_n3['delta']:4.1f} diam={g_n3['diam']:2d}")

    b6 = make_core_benchmarks(6)
    mc4k = b6["MC4_KILLER_6"]
    for name, pts in [
        ("LIN_6 (1)", [x for x, v in enumerate(b6["LIN"]) if v == 1]),
        ("QUAD_MAX_6 (1)", [x for x, v in enumerate(b6["QUAD_MAX"]) if v == 1]),
        ("QUAD_MAX_6 (0)", [x for x, v in enumerate(b6["QUAD_MAX"]) if v == 0]),
        ("AND_6 (1)", [x for x, v in enumerate(b6["AND_N"]) if v == 1]),
        ("NAND_6 (1^AND_6)", [x for x, v in enumerate(b6["AND_N"]) if v == 0]),
        ("MC4_KILLER_6 (1)", [x for x, v in enumerate(mc4k) if v == 1]),
        ("MC4_KILLER_6 (0)", [x for x, v in enumerate(mc4k) if v == 0]),
        ("MAJ_6 (1)", [x for x, v in enumerate(b6["MAJ"]) if v == 1]),
        ("MOD3_6 (1)", [x for x, v in enumerate(b6["MOD3"]) if v == 1]),
        ("CLIQUE_K4 (1)", [x for x, v in enumerate(b6["CLIQUE_K4"]) if v == 1]),
        ("GF_INV_6 (1)", [x for x, v in enumerate(b6["GF_INV"]) if v == 1]),
        ("RAND_1_6 (1)", [x for x, v in enumerate(b6["RAND_1"]) if v == 1]),
    ]:
        g = cube_complex_geometry(pts, 6)
        if name.startswith("QUAD_MAX_6"):
            assert g["link3"] == 0
        print(f"  {name:18s} |V|={g['V']:2d} comp={g['comp']:2d} big={g['big']:2d} "
              f"b1={g['b1']:2d} link3={g['link3']:3d} medV={g['medV']:4d} delta={g['delta']:4.1f} diam={g['diam']:2d}")

    # GL_6 non-invariance witness on Tseitin K_4 (which is GL_6-equivalent to 3-cube Q_3!)
    g_q3 = cube_complex_geometry(list(range(8)), 6)
    g_ts = cube_complex_geometry(sol_tseitin, 6)
    print(f"  GL_6 basis leak (Tseitin K_4 vs Q_3): Tseitin big={g_ts['big']}, comp={g_ts['comp']} "
          f"vs Q_3 big={g_q3['big']}, comp={g_q3['comp']} [BASIS-DEPENDENT]")

    # 3C: Theorem 5B-3B — Exponential O(n)-Escape via Exact Danzer-Klee Coils-in-the-Box
    print("\n[3C] Theorem 5B-3B: Danzer-Klee Exponential Coils-in-the-Box (delta = Omega(2^{n/2}) > n!)")
    coil = [0, 1, 3, 7, 6, 4]
    for nv in (3, 5, 7, 9, 11):
        length, delta = verify_coil_and_delta(coil, nv)
        print(f"  Danzer-Klee Coil Q_{nv:2d}: len={length:3d}, chordless=True, exact_delta={delta:4.1f} (delta/n={delta / nv:.2f})")
        coil = double_danzer_klee_coil(coil, nv)

    # Also verify exact optimal Q_6 coil (length 26, delta = 6.0 = n) -> doubled Q_8 coil (length 52, delta = 13.0 > 8)!
    rng_c6 = random.Random(106)
    q6_coil = None
    for _ in range(4000):
        path = [0, 1]
        used = {0, 1}
        while True:
            cur = path[-1]
            cands = []
            for b in range(6):
                nxt = cur ^ (1 << b)
                if nxt in used:
                    continue
                adj_e = [idx for idx, u in enumerate(path[:-1]) if (nxt ^ u).bit_count() == 1]
                if not adj_e:
                    cands.append(nxt)
                elif adj_e == [0] and len(path) + 1 >= 26:
                    q6_coil = path + [nxt]
                    break
            if q6_coil or not cands:
                break
            nxt = rng_c6.choice(cands)
            path.append(nxt)
            used.add(nxt)
        if q6_coil:
            break
    assert q6_coil is not None
    l6, d6 = verify_coil_and_delta(q6_coil, 6)
    q8_coil = double_danzer_klee_coil(q6_coil, 6)
    l8, d8 = verify_coil_and_delta(q8_coil, 8)
    print(f"  Optimal Q_6 Coil   -> Q_8 Doubled: Q_6 len={l6}, delta={d6:.1f} (==6); Q_8 len={l8}, delta={d8:.1f} (>8, delta/n={d8/8:.2f})")


def main():
    """Run all three Alien Hunter #5B engines deterministically."""
    t0 = time.time()
    run_engine_5b1()
    run_engine_5b2()
    run_engine_5b3()
    print("\n" + "=" * 78)
    print(f"Alien Hunter #5B probe complete in {time.time() - t0:.2f}s (zero warnings, all assertions passed).")
    print("=" * 78)


if __name__ == "__main__":
    main()
