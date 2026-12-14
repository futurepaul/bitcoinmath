#!/usr/bin/env python3
"""
Track 48 Stage 1 Neon Explorer Computational Verification Probe
===============================================================
Covers:
  1. T48.1  Iterated Leibniz partition-rank identities (1 <= p < k: 2^p - 1; p = k: 2^k - 2)
  2. T48.2  Universal all-(s, p, k) lower-degree partition-rank rigidity & T48.3 mixed-bidegree decoupling
  3. T48.4  Universal all-(s, k) same-degree partition-rank Koszul rigidity (resolving WL2B.1)
            including s = 1 k = 3 threshold slash (13 -> 7) and 14D s = 2, 3 quartic Koszul witnesses
  4. T48.5  Elementary all-(s, k, R) non-vacuity via Naslund's 8-line diagonal-tensor proof + simplex code
            + T48.5b explicit floor(m/2) partition-rank decomposition of gamma_2(Omega_m)
            + N48.1 falsification of naive multi-form pointwise-vanishing span at s >= 3
  5. W48A   Rim Wall 48A: pure-(4, 4) n = 2 counterexample falsifying abstract degree-4 subspace peeling
            (verified on F_2^12 Galois F_8^4 2-forms across 200 random hyperplanes)
  6. T48.6  7-line Universal (d, p) Square-Free Q-Ideal Theorem & T48.7 4r degree-6 contraction cut lemma
  7. T48.8  End-to-end Chronological Quadratic-Pool Cascade on nested (2, 2) + (3, 3) + (4, 4) deg-8 circuits
            + exact arithmetic checks for B_8(t) = 6 t^5 + 9 t^4 + 4 t^3 + 7 t^2 + 4 t
  8. T48.9  Nonlinear variety-cut output-dimension non-erasure for MM_n (unconditional ceil(3n^2/4) - sum d_i)
     T48.10 Exact determinantal-variety minimum degree D_min({rk(A) <= k}) = n(m - k)
            + exact D_min({AB = 0}) = n^2 at n = 2, 3 and D_min({rk(A) <= 2}) = 8 at n = 4
     W48B   Rim Wall 48B: OR-packing sharpness (r = ceil(n^2 / 2) quadratics annihilate AB identically)

Run pinned to Core 6:
  taskset -c 6 python3 -W error -B probe_track48.py
"""

from __future__ import annotations

import itertools
import random
import resource
import time


# ============================================================================
# Exterior algebra utilities over F_2 (sparse dict: bitmask -> 1)
# ============================================================================

def ext_add(*fs: dict[int, int]) -> dict[int, int]:
    res: dict[int, int] = {}
    for f in fs:
        for u in f:
            if u in res:
                del res[u]
            else:
                res[u] = 1
    return res


def ext_mul(f: dict[int, int], g: dict[int, int]) -> dict[int, int]:
    res: dict[int, int] = {}
    for s in f:
        for t in g:
            if (s & t) == 0:
                u = s | t
                if u in res:
                    del res[u]
                else:
                    res[u] = 1
    return res


def ext_contract(f: dict[int, int], v_mask: int) -> dict[int, int]:
    res: dict[int, int] = {}
    bits = [i for i in range(v_mask.bit_length()) if (v_mask >> i) & 1]
    for s in f:
        for i in bits:
            if (s >> i) & 1:
                u = s ^ (1 << i)
                if u in res:
                    del res[u]
                else:
                    res[u] = 1
    return res


def ext_eval(f: dict[int, int], vecs: list[int]) -> int:
    cur = f
    for v in vecs:
        cur = ext_contract(cur, v)
    return 1 if (0 in cur) else 0


def rand_form(N: int, k: int, rng: random.Random) -> dict[int, int]:
    f: dict[int, int] = {}
    for comb in itertools.combinations(range(N), k):
        if rng.getrandbits(1):
            m = 0
            for i in comb:
                m |= 1 << i
            f[m] = 1
    return f


def rank_f2_bitrows(rows: list[int]) -> int:
    pivs: dict[int, int] = {}
    for r in rows:
        cur = r
        while cur:
            hb = cur.bit_length() - 1
            if hb in pivs:
                cur ^= pivs[hb]
            else:
                pivs[hb] = cur
                break
    return len(pivs)


def in_span_f2(vec: int, basis: list[int]) -> bool:
    pivs: dict[int, int] = {}
    for b in basis:
        cur = b
        while cur:
            hb = cur.bit_length() - 1
            if hb in pivs:
                cur ^= pivs[hb]
            else:
                pivs[hb] = cur
                break
    cur = vec
    while cur:
        hb = cur.bit_length() - 1
        if hb in pivs:
            cur ^= pivs[hb]
        else:
            return False
    return True


def form2_symplectic_rank(f: dict[int, int], N: int) -> int:
    rows = [0] * N
    for mask in f:
        b1 = (mask & -mask).bit_length() - 1
        b2 = (mask ^ (1 << b1)).bit_length() - 1
        rows[b1] |= 1 << b2
        rows[b2] |= 1 << b1
    return rank_f2_bitrows(rows)


def f8_mul(a: int, b: int) -> int:
    res = 0
    for i in range(3):
        if (b >> i) & 1:
            res ^= a << i
    for i in range(4, 2, -1):
        if (res >> i) & 1:
            res ^= 0b1011 << (i - 3)
    return res


def build_galois_f8_2forms(m: int) -> tuple[int, list[dict[int, int]]]:
    """Three F_2-components of standard nondegenerate F_8-symplectic form on (F_8)^{2m} = F_2^{6m}."""
    r = 3
    N = 2 * m * r
    forms: list[dict[int, int]] = [{} for _ in range(r)]
    for block in range(m):
        for i in range(r):
            for j in range(r):
                prod = f8_mul(1 << i, 1 << j)
                u = (2 * block) * r + i
                v = (2 * block + 1) * r + j
                mask = (1 << u) | (1 << v)
                for comp in range(r):
                    if (prod >> comp) & 1:
                        forms[comp][mask] = 1
    return N, forms


# ============================================================================
# PROBE 1: T48.1 Iterated Leibniz Partition-Rank Identities & T48.2/T48.3
# ============================================================================

def probe_1_leibniz_and_mixed_decoupling() -> str:
    rng = random.Random(4801)
    N = 9
    checks = 0

    # 1a. Helper all-products lemma: m < a and m < b => all 2^m terms are positive-degree ProductForms
    for a in range(2, 5):
        for b in range(2, 5):
            for m in range(1, min(a, b)):
                A = rand_form(N, a, rng)
                B = rand_form(N, b, rng)
                vs = [rng.randrange(1 << N) for _ in range(m)]
                lhs = ext_mul(A, B)
                for v in vs:
                    lhs = ext_contract(lhs, v)
                rhs: dict[int, int] = {}
                pos_count = 0
                for smask in range(1 << m):
                    ac, bc = A, B
                    sz = 0
                    for idx in range(m):
                        if (smask >> idx) & 1:
                            ac = ext_contract(ac, vs[idx])
                            sz += 1
                        else:
                            bc = ext_contract(bc, vs[idx])
                    deg_a = a - sz
                    deg_b = b - (m - sz)
                    assert deg_a >= 1 and deg_b >= 1
                    pos_count += 1
                    rhs = ext_add(rhs, ext_mul(ac, bc))
                assert lhs == rhs and pos_count == (1 << m)
                checks += 1

    # 1b. Main Leibniz identities for all 1 <= p <= k <= 5
    for k in range(2, 6):
        for p in range(1, k + 1):
            for _ in range(4):
                A = rand_form(N, p, rng)
                B = rand_form(N, k, rng)
                vs = [rng.randrange(1 << N) for _ in range(p)]
                lhs = ext_mul(B, A)
                for v in vs:
                    lhs = ext_contract(lhs, v)
                rhs = {}
                prod_terms = 0
                scalar_terms = 0
                for smask in range(1 << p):
                    ac, bc = A, B
                    sz = 0
                    for idx in range(p):
                        if (smask >> idx) & 1:
                            ac = ext_contract(ac, vs[idx])
                            sz += 1
                        else:
                            bc = ext_contract(bc, vs[idx])
                    deg_a = p - sz
                    deg_b = k - (p - sz)
                    rhs = ext_add(rhs, ext_mul(bc, ac))
                    if deg_a > 0 and deg_b > 0:
                        prod_terms += 1
                    else:
                        scalar_terms += 1
                assert lhs == rhs
                if p < k:
                    assert prod_terms == (1 << p) - 1 and scalar_terms == 1
                else:
                    assert prod_terms == (1 << k) - 2 and scalar_terms == 2
                checks += 1

    # 1c. T48.3 Mixed-Bidegree Decoupling verification in D = 6 ((2,4)+(3,3)) and D = 8 ((3,5)+(4,4) & (2,6)+(3,5)+(4,4))
    mixed_checks = 0
    for D, p, k, balanced_degs in [
        (6, 2, 4, [(3, 3)]),
        (8, 3, 5, [(4, 4)]),
        (8, 2, 6, [(3, 5), (4, 4)]),
    ]:
        s, r = 2, len(balanced_degs)
        Cs = [rand_form(N, p, rng) for _ in range(s)]
        Bs = [rand_form(N, k, rng) for _ in range(s)]
        Xs = [rand_form(N, a, rng) for a, _ in balanced_degs]
        Ys = [rand_form(N, b, rng) for _, b in balanced_degs]
        total = {}
        for j in range(s):
            total = ext_add(total, ext_mul(Cs[j], Bs[j]))
        for i in range(r):
            total = ext_add(total, ext_mul(Xs[i], Ys[i]))
        vs = [rng.randrange(1 << N) for _ in range(p)]
        contracted = total
        for v in vs:
            contracted = ext_contract(contracted, v)
        # Reconstruct: contracted + sum_j C_j(v) B_j must equal a sum of (2^p - 1)*s + 2^p*r ProductForms!
        lin_comb = {}
        for j in range(s):
            if ext_eval(Cs[j], vs):
                lin_comb = ext_add(lin_comb, Bs[j])
        prods_sum = {}
        n_prods = 0
        for j in range(s):
            for smask in range(1 << p):
                if smask == (1 << p) - 1:
                    continue
                cc, bc = Cs[j], Bs[j]
                for idx in range(p):
                    if (smask >> idx) & 1:
                        cc = ext_contract(cc, vs[idx])
                    else:
                        bc = ext_contract(bc, vs[idx])
                prods_sum = ext_add(prods_sum, ext_mul(cc, bc))
                n_prods += 1
        for i, (a, b) in enumerate(balanced_degs):
            assert a > p and b > p
            for smask in range(1 << p):
                xc, yc = Xs[i], Ys[i]
                for idx in range(p):
                    if (smask >> idx) & 1:
                        xc = ext_contract(xc, vs[idx])
                    else:
                        yc = ext_contract(yc, vs[idx])
                prods_sum = ext_add(prods_sum, ext_mul(xc, yc))
                n_prods += 1
        assert ext_add(contracted, lin_comb) == prods_sum
        assert n_prods == ((1 << p) - 1) * s + (1 << p) * r
        mixed_checks += 1

    return f"Probe 1 OK | {checks} Leibniz checks (1<=p<=k<=5) | {mixed_checks} mixed-bidegree decoupling checks"


# ============================================================================
# PROBE 2: T48.4 Multi-Form Koszul Rigidity, T48.5 Naslund Non-Vacuity, N48.1
# ============================================================================

def probe_2_multiform_koszul_and_nonvacuity() -> str:
    rng = random.Random(4848)

    # 2a. 14D multi-form quartic Koszul witnesses: s = 2 (ker = 3) and s = 3 (ker = 6, ker(L3) = 0)
    N = 14
    c3m = [sum(1 << i for i in c) for c in itertools.combinations(range(N), 3)]
    c4m = [sum(1 << i for i in c) for c in itertools.combinations(range(N), 4)]
    c7_idx = {sum(1 << i for i in c): idx for idx, c in enumerate(itertools.combinations(range(N), 7))}
    c8_idx = {sum(1 << i for i in c): idx for idx, c in enumerate(itertools.combinations(range(N), 8))}

    B_list = [rng.sample(c4m, 60) for _ in range(3)]
    for s_val in (2, 3):
        pivs: dict[int, int] = {}
        nullity = 0
        for B in B_list[:s_val]:
            for u in c4m:
                col = 0
                for b in B:
                    if (u & b) == 0:
                        col ^= 1 << c8_idx[u | b]
                cur = col
                while cur:
                    hb = cur.bit_length() - 1
                    if hb in pivs:
                        cur ^= pivs[hb]
                    else:
                        pivs[hb] = cur
                        break
                else:
                    nullity += 1
        expected_ker = s_val * (s_val + 1) // 2
        assert nullity == expected_ker, f"s={s_val}: got {nullity} vs {expected_ker}"

    # Verify s = 3 Lambda^3 ^ Lambda^4 -> Lambda^7 is injective (ker = 0)
    pivs3: dict[int, int] = {}
    null3 = 0
    for B in B_list:
        for u in c3m:
            col = 0
            for b in B:
                if (u & b) == 0:
                    col ^= 1 << c7_idx[u | b]
            cur = col
            while cur:
                hb = cur.bit_length() - 1
                if hb in pivs3:
                    cur ^= pivs3[hb]
                else:
                    pivs3[hb] = cur
                    break
            else:
                null3 += 1
    assert null3 == 0

    # 2b. T48.5 Naslund 8-line RREF pivot-sum Hamming weight lemma (>= dim W) + simplex weight 2^{s-1}
    rref_checks = 0
    for R_dim in range(4, 14):
        for k_dim in range(1, R_dim + 1):
            for _ in range(5):
                # Random subspace of dimension <= k_dim via RREF
                pivs_r: dict[int, int] = {}
                for _ in range(k_dim):
                    v = rng.randrange(1, 1 << R_dim)
                    cur = v
                    while cur:
                        hb = cur.bit_length() - 1
                        if hb in pivs_r:
                            cur ^= pivs_r[hb]
                        else:
                            # Eliminate any lower pivot bits from cur (true RREF!)
                            for phb in sorted(pivs_r, reverse=True):
                                if (cur >> phb) & 1:
                                    cur ^= pivs_r[phb]
                            # Back-reduce existing pivots against cur
                            for phb in list(pivs_r):
                                if (pivs_r[phb] >> hb) & 1:
                                    pivs_r[phb] ^= cur
                            pivs_r[hb] = cur
                            break
                # Sum of ALL RREF basis vectors has 1 in every pivot column -> weight >= len(pivs_r)!
                sum_vec = 0
                for row in pivs_r.values():
                    sum_vec ^= row
                assert sum_vec.bit_count() >= len(pivs_r)
                rref_checks += 1

    # Simplex code check: for s = 1..6, every nonzero c in F_2^s has exact weight 2^{s-1}
    for s_val in range(1, 7):
        for c in range(1, 1 << s_val):
            wt = sum(1 for a in range(1 << s_val) if ((c & a).bit_count() & 1) == 1)
            assert wt == (1 << (s_val - 1))

    # Verify theta_{k, R} diagonal tensor evaluation equals Diag_{k, R} for k = 3, 4
    for k_deg, R_blk in [(3, 4), (4, 3)]:
        theta = {}
        for j in range(R_blk):
            m = 0
            for t in range(k_deg):
                m |= 1 << (k_deg * j + t)
            theta[m] = 1
        for _ in range(20):
            cs = [rng.randrange(1 << R_blk) for _ in range(k_deg)]
            vecs = []
            for t in range(k_deg):
                v = 0
                for j in range(R_blk):
                    if (cs[t] >> j) & 1:
                        v |= 1 << (k_deg * j + t)
                vecs.append(v)
            val = ext_eval(theta, vecs)
            diag_val = 0
            for j in range(R_blk):
                prod = 1
                for t in range(k_deg):
                    prod &= (cs[t] >> j) & 1
                diag_val ^= prod
            assert val == diag_val

    # 2c. T48.5b Explicit floor(m/2)-term partition-rank decomposition of gamma_2(Omega_m)
    for m in range(2, 11):
        k_terms = m // 2
        accum: set[tuple[int, int]] = set()
        for t in range(k_terms):
            L = {2 * t} | set(range(2 * t + 2, m))
            R = {2 * t + 1} | set(range(2 * t + 2, m))
            for a in L:
                for b in R:
                    if a == b:
                        continue
                    pair = (min(a, b), max(a, b))
                    if pair in accum:
                        accum.remove(pair)
                    else:
                        accum.add(pair)
        assert accum == set(itertools.combinations(range(m), 2))

    # 2d. N48.1 Counterexample to naive multi-form pointwise-vanishing span at s = 3 on Gr(2, 4)
    # 3 forms on F_2^4 whose common zero set on Gr(2, 4) has only 1 plane -> vanishing space has dim 5 > 3!
    pairs4 = list(itertools.combinations(range(4), 2))
    # Enumerate all 35 2-planes in F_2^4 via RREF
    plucks4: list[int] = []
    for p0, p1 in itertools.combinations(range(4), 2):
        fc0 = [c for c in range(p0 + 1, 4) if c not in (p0, p1)]
        fc1 = [c for c in range(p1 + 1, 4) if c not in (p0, p1)]
        for b0 in range(1 << len(fc0)):
            r0 = 1 << p0
            for idx, c in enumerate(fc0):
                if (b0 >> idx) & 1:
                    r0 |= 1 << c
            for b1 in range(1 << len(fc1)):
                r1 = 1 << p1
                for idx, c in enumerate(fc1):
                    if (b1 >> idx) & 1:
                        r1 |= 1 << c
                pmask = 0
                for pidx, (i, j) in enumerate(pairs4):
                    det = (((r0 >> i) & 1) & ((r1 >> j) & 1)) ^ (((r0 >> j) & 1) & ((r1 >> i) & 1))
                    if det:
                        pmask |= 1 << pidx
                plucks4.append(pmask)
    assert len(plucks4) == 35
    # Explicit 3 forms (span dim 3) with vanishing dim 5 (only 1 zero 2-plane, span(e0, e1)):
    # f1 = e0^e3 + e1^e2, f2 = e0^e2 + e0^e3 + e1^e3, f3 = e2^e3
    f1, f2, f3 = 0b001100, 0b010110, 0b100000
    assert rank_f2_bitrows([f1, f2, f3]) == 3
    zp = [p for p in plucks4 if all(((p & f).bit_count() & 1) == 0 for f in (f1, f2, f3))]
    van_dim = 6 - rank_f2_bitrows(zp)
    assert len(zp) == 1 and van_dim == 5, f"Expected len=1, van_dim=5, got {len(zp)}, {van_dim}"

    return (
        f"Probe 2 OK | 14D s=2,3 quartic ker=3,6 & L3^L4 ker=0 | "
        f"{rref_checks} Naslund RREF + simplex s=1..6 | gamma_2(Omega_m) <= floor(m/2) | "
        f"N48.1 Gr(2,4) span=3 -> van={van_dim} ({len(zp)}/35 zero planes)"
    )


# ============================================================================
# PROBE 3: W48A Rim Wall 48A (Abstract Deg-4 Subspace Peeling Counterexample)
# ============================================================================

def probe_3_rim_wall_48A() -> str:
    # 3a. Exhaustive check in F_2[q0..q_{d-1}] / (q_j^2 - q_j) for d = 2 (0/4) and d = 3 (16/32)
    counts = {}
    for d in (2, 3):
        Npts = 1 << d
        mons = [()] + [(i,) for i in range(d)] + list(itertools.combinations(range(d), 2))

        def mon_tt(m: tuple[int, ...]) -> int:
            tt = 0
            for x in range(Npts):
                val = 1
                for i in m:
                    val &= (x >> i) & 1
                if val:
                    tt |= 1 << x
            return tt

        one = mon_tt(())
        q0 = mon_tt((0,))
        rest = [mon_tt(m) for m in mons if m not in ((), (0,))]
        hits = 0
        for mask in range(1 << len(rest)):
            H = [one] + [(rest[i] ^ q0) if ((mask >> i) & 1) else rest[i] for i in range(len(rest))]
            prods = [a & b for a in H for b in H]
            if in_span_f2(q0, prods):
                hits += 1
        counts[d] = (hits, 1 << len(rest))
    assert counts[2] == (0, 4) and counts[3] == (16, 32)

    # 3b. Explicit pure-(4, 4) n = 2 counterexample on F_2^12 (Galois F_8^4 2-forms, all 7 combos rank 12)
    N, Qs = build_galois_f8_2forms(2)
    assert N == 12
    for mask in range(1, 8):
        comb: dict[int, int] = {}
        for i in range(3):
            if (mask >> i) & 1:
                comb = ext_add(comb, Qs[i])
        assert form2_symplectic_rank(comb, N) == 12

    q_tts = [0, 0, 0]
    for i in range(3):
        tt = 0
        f = Qs[i]
        for x in range(1 << N):
            s = 0
            for mask in f:
                if (x & mask) == mask:
                    s ^= 1
            if s:
                tt |= 1 << x
        q_tts[i] = tt
    one12 = (1 << (1 << N)) - 1
    q0, q1, q2 = q_tts
    A1 = q0 & q1
    B1 = q0 & q1
    A2 = one12 ^ q1 ^ q2 ^ (q0 & q2)
    B2 = q0 ^ q1 ^ (q1 & q2)
    assert ((A1 & B1) ^ (A2 & B2)) == q0

    # Verify q0 NOT in R|_H = span(1, A1, B1, A2, B2)|_H on 200 random hyperplanes of F_2^12
    rng = random.Random(4803)
    for _ in range(200):
        l = rng.randrange(1, 1 << N)
        pts = [x for x in range(1 << N) if ((x & l).bit_count() & 1) == 0]
        basis = []
        for fn in (one12, A1, A2, B2):
            r = 0
            for idx, x in enumerate(pts):
                if (fn >> x) & 1:
                    r |= 1 << idx
            basis.append(r)
        tgt = 0
        for idx, x in enumerate(pts):
            if (q0 >> x) & 1:
                tgt |= 1 << idx
        assert not in_span_f2(tgt, basis)

    return (
        "Probe 3 OK | Rim Wall 48A: F2[q] hits d=2: 0/4, d=3: 16/32 | "
        "pure (4,4) n=2 on F2^12 (rank 12) survives 200/200 hyperplanes"
    )


# ============================================================================
# PROBE 4: T48.6 Square-Free Q-Ideal, T48.7 4r Cut Lemma, T48.8 Deg-8 Circuit Collapse
# ============================================================================

def anf_mobius(tt: list[int], N: int) -> list[int]:
    a = list(tt)
    for i in range(N):
        step = 1 << i
        for start in range(0, 1 << N, step << 1):
            for j in range(start, start + step):
                a[j + step] ^= a[j]
    return a


def anf_deg(tt: list[int], N: int) -> int:
    a = anf_mobius(tt, N)
    md = -1
    for x, v in enumerate(a):
        if v:
            bc = x.bit_count()
            if bc > md:
                md = bc
    return md


def probe_4_deg8_circuit_collapse() -> str:
    rng = random.Random(4804)

    # 4a. T48.6 Square-Free Q-Ideal verification on Galois F_8^4 = F_2^12
    N12, Qs12 = build_galois_f8_2forms(2)
    Q01 = ext_mul(Qs12[0], Qs12[1])
    Q02 = ext_mul(Qs12[0], Qs12[2])
    Q12 = ext_mul(Qs12[1], Qs12[2])
    Q012 = ext_mul(Q01, Qs12[2])
    assert len(Q012) > 0
    for mask in range(1, 8):
        comb = {}
        for idx, F in enumerate((Q01, Q02, Q12)):
            if (mask >> idx) & 1:
                comb = ext_add(comb, F)
        assert len(comb) > 0

    # 4b. T48.7 4r Degree-6 Triple-Contraction Cut Lemma across 20 trials (r = 3, 4 on F_2^10)
    N10 = 10
    cut_checks = 0
    for r in (3, 4):
        Qs = [rand_form(N10, 2, rng) for _ in range(r)]
        qs = {(a, b): rand_form(N10, 2, rng) for a in range(r) for b in range(a + 1, r)}
        F = {}
        for a in range(r):
            for b in range(a + 1, r):
                F = ext_add(F, ext_mul(ext_mul(Qs[a], Qs[b]), qs[(a, b)]))
        for a, b, c in itertools.combinations(range(r), 3):
            F = ext_add(F, ext_mul(ext_mul(Qs[a], Qs[b]), Qs[c]))
        for _ in range(10):
            x, y, z = [rng.randrange(1 << N10) for _ in range(3)]
            G = ext_contract(ext_contract(ext_contract(F, x), y), z)
            lin_rows = []
            for m in range(r):
                for v in (x, y, z):
                    lf = ext_contract(Qs[m], v)
                    row = 0
                    for bmask in lf:
                        row |= bmask
                    if row:
                        lin_rows.append(row)
                lm: dict[int, int] = {}
                for a in range(r):
                    if a == m:
                        continue
                    q_am = qs[(min(a, m), max(a, m))]
                    if ext_eval(Qs[a], [x, y]):
                        lm = ext_add(lm, ext_contract(q_am, z))
                    if ext_eval(Qs[a], [x, z]):
                        lm = ext_add(lm, ext_contract(q_am, y))
                    if ext_eval(Qs[a], [y, z]):
                        lm = ext_add(lm, ext_contract(q_am, x))
                row = 0
                for bmask in lm:
                    row |= bmask
                if row:
                    lin_rows.append(row)
            assert len(lin_rows) <= 4 * r
            K_vecs = [w for w in range(1 << N10) if all(((w & row).bit_count() & 1) == 0 for row in lin_rows)]
            # Basis of K
            pivs: dict[int, int] = {}
            K_basis: list[int] = []
            for w in K_vecs:
                cur = w
                while cur:
                    hb = cur.bit_length() - 1
                    if hb in pivs:
                        cur ^= pivs[hb]
                    else:
                        pivs[hb] = cur
                        K_basis.append(w)
                        break
            for u, v, w in itertools.combinations(K_basis, 3):
                assert ext_eval(G, [u, v, w]) == 0
            cut_checks += 1

    # 4c. T48.8 End-to-end Chronological Quadratic-Pool Cascade on concrete nested (2,2)+(3,3)+(4,4) deg-8 circuit!
    # Construct a concrete circuit over F_2^10 (1024 points) with:
    #   - Good deg<=3 wires: inputs x_0..x_9, quadratics Q_0, Q_1, Q_2, cubics C_0, C_1
    #   - Bad gate w_0 (deg 4): Q_0 * Q_1  [(2,2) gate]
    #   - Bad gate w_1 (deg 4): Q_1 * Q_2  [(2,2) gate]
    #   - Bad gate w_2 (deg 8): (w_0 + C_0) * (w_1 + C_1)  [(4,4) gate using w_0, w_1!]
    #   - Bad gate w_3 (deg 8): (w_0 + C_0 + Q_0) * (w_1 + C_1 + Q_2)  [(4,4) gate!]
    #   - Check a nested cancellation w_2 + w_3 + ... that collapses to deg <= 3!
    #   Actually build an EXACT degree-<=3 relation among nested (4,4) gates:
    #     Let f = w_0 + C_0, h = w_1 + C_1 (both deg 4!).
    #     w_2 = f * h
    #     w_3 = (f + Q_0) * h = f*h + Q_0*w_1 + Q_0*C_1 = f*h + Q_0*Q_1*Q_2 + Q_0*C_1
    #     w_4 = Q_0 * (w_1 + C_1) = Q_0*Q_1*Q_2 + Q_0*C_1  [(2,4) gate!]
    #     Then w_2 + w_3 + w_4 == 0 (identically deg 0!), OR add a non-trivial degree-3 good-wire twist:
    #     Let w_4 = (Q_0 + L) * (w_1 + C_1) where L is linear -> w_2 + w_3 + w_4 = L * (w_1 + C_1) [deg 5].
    #     Even better, build a NON-TRIVIAL degree-<=3 relation where (3,3) + (4,4) mix AND require linear cuts!
    #     Let C_0 = L_0 * Q_0 + L_1 * Q_1 (deg 3, sliceRank 2), C_1 = L_2 * Q_2 (deg 3, sliceRank 1):
    #     w_0 = Q_0 * Q_1 (deg 4)
    #     w_1 = (Q_0 + Q_1) * Q_2 (deg 4)
    #     w_2 = (w_0 + C_0) * (w_1 + C_1) (deg 8!)
    #     w_3 = (w_0 + C_0) * (w_1 + C_1 + L_3) (deg 8!) -> w_2 + w_3 = L_3 * (w_0 + C_0) (deg 5!)
    #     w_4 = w_0 * L_3 (deg 5!) -> w_2 + w_3 + w_4 = L_3 * C_0 (deg 4! Relation4, NOT deg 3!)
    #     w_5 = C_0 * L_3 + ... wait: if w_4 = (w_0 + C_0 + Q_2) * L_3 -> w_2 + w_3 + w_4 = Q_2 * L_3 (DEGREE 3!)!
    #     Notice Q_2 * L_3 is degree 3 and NOT in span(Q_0, Q_1, Q_2, C_0, C_1) globally,
    #     YET cutting L_3 = 0 (1 linear cut!) collapses w_2 + w_3 + w_4 = 0 into the good-wire space!
    N_c = 10
    pts = list(range(1 << N_c))

    def eval_poly(mon_list: list[int]) -> list[int]:
        out = [0] * (1 << N_c)
        for x in pts:
            v = 0
            for m in mon_list:
                if (x & m) == m:
                    v ^= 1
            out[x] = v
        return out

    def xor_v(a: list[int], b: list[int]) -> list[int]:
        return [x ^ y for x, y in zip(a, b)]

    def mul_v(a: list[int], b: list[int]) -> list[int]:
        return [x & y for x, y in zip(a, b)]

    # Build 4 independent quadratics on F_2^10 so Q0*Q1*Q2*Q3 has exact degree 8!
    Q0 = eval_poly([0b0000000011, 0b0000001100, 0b0000110000, 0b0011000000, 0b1100000000])
    Q1 = eval_poly([0b0000000101, 0b0000011000, 0b0001100000, 0b0110000000, 0b1000000010])
    Q2 = eval_poly([0b0000001001, 0b0000100010, 0b0010010000, 0b1001000000, 0b0100000100])
    Q3 = eval_poly([0b0000010001, 0b0000000110, 0b0001001000, 0b0100100000, 0b1000010000])
    L0 = eval_poly([1 << 0])
    L1 = eval_poly([1 << 3])
    L2 = eval_poly([1 << 6])
    L3 = eval_poly([1 << 9])
    C0 = xor_v(mul_v(L0, Q0), mul_v(L1, Q1))
    C1 = mul_v(L2, Q2)
    assert all(anf_deg(Q, N_c) == 2 for Q in (Q0, Q1, Q2, Q3))
    assert anf_deg(C0, N_c) == 3 and anf_deg(C1, N_c) == 3

    w0 = mul_v(Q0, Q1)
    w1 = mul_v(Q2, Q3)
    f2 = xor_v(w0, C0)
    h2 = xor_v(w1, C1)
    assert anf_deg(w0, N_c) == 4 and anf_deg(w1, N_c) == 4
    assert anf_deg(f2, N_c) == 4 and anf_deg(h2, N_c) == 4
    w2 = mul_v(f2, h2)
    w3 = mul_v(f2, xor_v(h2, L3))
    w4 = mul_v(xor_v(f2, Q2), L3)
    assert anf_deg(w2, N_c) == 8 and anf_deg(w3, N_c) == 8 and anf_deg(w4, N_c) == 5

    rel = xor_v(xor_v(w2, w3), w4)
    assert anf_deg(rel, N_c) == 3  # Global degree-3 combination of degree-8 (4,4) gates!
    # Verify on linear subspace K = ker(L3) (codim 1), rel == 0 identically (in good wires G)!
    for x in pts:
        if L3[x] == 0:
            assert rel[x] == 0

    # Second circuit test: genuine mixed Deg-8 + Deg-7 + Deg-6 (3,3) cancellation into a Relation4 (deg 4)
    #   v0 = (w0 + C0) * (w1 + C1)                     [deg 8]
    #   v1 = (w0 + C0 + L3) * (w1 + C1)                [deg 8] -> v0 + v1 = L3 * (w1 + C1) [deg 5]
    #   v2 = (w1 + C1 + C0) * (L3 + C0)                [deg 7]
    #   Instead, construct exact Deg-8 + Deg-7 + Deg-6 cancellation to deg <= 4 where C0*C1 survives at deg 6:
    #     g0 = (w0 + C0) * (w1 + C1)  = w0*w1 + w0*C1 + w1*C0 + C0*C1     [deg 8]
    #     g1 = w0 * w1                                                     [deg 8]
    #     g2 = (w0 + C0) * C1         = w0*C1 + C0*C1                      [deg 7]
    #     g3 = w1 * C0                                                     [deg 7]
    #   Look at g0 + g1 + g2 + g3: ALL deg-8, deg-7, deg-6 terms cancel! Now perturb g2 by adding Q3*L2 to C1:
    #     g2' = (w0 + C0) * (C1 + Q3) = w0*C1 + w0*Q3 + C0*C1 + C0*Q3     [deg 7]
    #   And cancel w0*Q3 via g4 = (w0 + C0) * Q3 = w0*Q3 + C0*Q3? Instead, add a genuine (3,3) gate:
    #     g_a = (w0 + C0) * (w1 + C1)                                      [deg 8]
    #     g_b = (w0 + C1) * (w1 + C0)                                      [deg 8]
    #     g_c = (w0 + w1) * (C0 + C1)                                      [deg 7]
    #   Expand g_a + g_b + g_c:
    #     (w0*w1 + w0*C1 + w1*C0 + C0*C1) + (w0*w1 + w0*C0 + w1*C1 + C0*C1) + (w0*C0 + w0*C1 + w1*C0 + w1*C1) == 0!
    #   Now twist g_b's second operand by adding L3 (so g_b' = (w0 + C1) * (w1 + C0 + L3)) and add g_d = w0 * L3:
    #     g_a + g_b' + g_c + g_d = C1 * L3  (EXACT DEGREE 4, Relation4!)
    #   On K = ker(L3) (1 linear cut), C1 * L3 = 0, collapsing this nested (4,4) Relation4 into G!
    g_a = mul_v(xor_v(w0, C0), xor_v(w1, C1))
    g_b = mul_v(xor_v(w0, C1), xor_v(xor_v(w1, C0), L3))
    g_c = mul_v(xor_v(w0, w1), xor_v(C0, C1))
    g_d = mul_v(w0, L3)
    assert anf_deg(g_a, N_c) == 8 and anf_deg(g_b, N_c) == 8
    assert anf_deg(g_c, N_c) == 7 and anf_deg(g_d, N_c) == 5
    rel4 = xor_v(xor_v(g_a, g_b), xor_v(g_c, g_d))
    assert anf_deg(rel4, N_c) == 4  # Exact Relation4 from cancelling two deg-8 (4,4) gates + deg-7 + deg-5!
    assert rel4 == mul_v(C1, L3)
    for x in pts:
        if L3[x] == 0:
            assert rel4[x] == 0

    # 4d. Verify exact arithmetic inequalities for unstructuredDeg8CutBudget B_8(t) for t = 0..100
    def R_peel(t: int) -> int:
        return 12 * t**3 + 2 * t**2 - 2 * t + 2 if t >= 1 else 0

    def B8(t: int) -> int:
        return 6 * t**5 + 9 * t**4 + 4 * t**3 + 7 * t**2 + 4 * t

    for t in range(1, 101):
        r_max_before = t * (t - 1)
        r_born = t * (t + 1)
        # Check R_peel(t) dominates all four rank thresholds (Deg 8, Deg 7, Deg 6 after cuts, final Deg 4->3)
        deg8_req = 12 * r_max_before + 2
        deg7_req = 10 * r_max_before + 2
        cuts_to_W3 = 6 * t * r_max_before + 3 * t * (t + 1)
        deg6_req = 8 * r_max_before + 2 + 2 * cuts_to_W3
        final_req = 4 * r_born + 2
        assert R_peel(t) >= max(deg8_req, deg7_req, deg6_req, final_req)
        assert R_peel(t) % 2 == 0
        # Exact total cuts <= drop cuts + sum_{j=1}^t step cuts
        drop_cuts = r_born * ((R_peel(t) - 2) // 2 + 1)
        step_cuts = sum(6 * j * (j * (j - 1)) + 9 * j**2 + 5 * j for j in range(1, t + 1))
        assert drop_cuts + step_cuts <= B8(t)

    return (
        f"Probe 4 OK | Galois Q-ideal indep | {cut_checks} 4r deg-6 cut checks | "
        f"nested deg-8 circuit collapse verified | B_8(t) exact for t=0..100"
    )


# ============================================================================
# PROBE 5: T48.9, T48.10, W48B — Nonlinear Variety-Cut Non-Erasure & Determinantal Degree
# ============================================================================

def mat_rank_rect(a: int, m: int, n: int) -> int:
    rows = [(a >> (n * i)) & ((1 << n) - 1) for i in range(m)]
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if (rows[i] >> c) & 1:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(m):
            if i != r and ((rows[i] >> c) & 1):
                rows[i] ^= rows[r]
        r += 1
    return r


def dual_rm_nullities(S: list[int], N: int, max_dual_deg: int) -> dict[int, int]:
    """Return {primal_deg: dim{P supported on S, deg P <= primal_deg}} for primal_deg >= N - 1 - max_dual_deg."""
    M = len(S)
    var_mask = [0] * N
    for idx, x in enumerate(S):
        bit = 1 << idx
        for i in range(N):
            if (x >> i) & 1:
                var_mask[i] |= bit
    all_ones = (1 << M) - 1
    pivs: dict[int, int] = {}
    out: dict[int, int] = {}
    for deg_dual in range(max_dual_deg + 1):
        for comb in itertools.combinations(range(N), deg_dual):
            vec = all_ones
            for i in comb:
                vec &= var_mask[i]
            if not vec:
                continue
            cur = vec
            while cur:
                hb = cur.bit_length() - 1
                if hb in pivs:
                    cur ^= pivs[hb]
                else:
                    pivs[hb] = cur
                    break
            if len(pivs) == M:
                break
        primal_d = N - 1 - deg_dual
        out[primal_d] = M - len(pivs)
        if len(pivs) == M:
            break
    return out


def probe_5_variety_cuts_and_determinantal_degree() -> str:
    # 5a. Verify the exact algebraic identity underlying T48.9 for all n = 1..25, s = 0..n^2, k = 0..n:
    #     (n - k)^2 + max(0, k*n - s) >= ceil(3*n^2 / 4) - s
    for n in range(1, 26):
        ceil_3q = (3 * n * n + 3) // 4
        for s in range(n * n + 1):
            for k in range(n + 1):
                lhs = (n - k) ** 2 + max(0, k * n - s)
                assert lhs >= ceil_3q - s

    # 5b. Exact D_min({AB = 0}) = n^2 and exact subspace-indicator nullities at n = 2 and n = 3
    # n = 2 (N = 8):
    Z2 = []
    for a in range(16):
        rows = [(a >> (2 * i)) & 3 for i in range(2)]
        ker = [v for v in range(4) if all(((r & v).bit_count() & 1) == 0 for r in rows)]
        for c0 in ker:
            for c1 in ker:
                b = 0
                for i in range(2):
                    rb = ((c0 >> i) & 1) | (((c1 >> i) & 1) << 1)
                    b |= rb << (2 * i)
                Z2.append(a | (b << 4))
    assert len(Z2) == 58
    n2_res = dual_rm_nullities(Z2, 8, 4)
    assert n2_res[4] == 5 and n2_res[3] == 0  # 5 = 1 + 3 + 1 = sum q-binom(2, k)

    # n = 3 (N = 18):
    Z3 = []
    for a in range(512):
        rows = [(a >> (3 * i)) & 7 for i in range(3)]
        ker = [v for v in range(8) if all(((r & v).bit_count() & 1) == 0 for r in rows)]
        for c0 in ker:
            for c1 in ker:
                for c2 in ker:
                    b = 0
                    for i in range(3):
                        rb = ((c0 >> i) & 1) | (((c1 >> i) & 1) << 1) | (((c2 >> i) & 1) << 2)
                        b |= rb << (3 * i)
                    Z3.append(a | (b << 9))
    assert len(Z3) == 6168
    n3_res = dual_rm_nullities(Z3, 18, 9)
    assert n3_res[9] == 16 and n3_res[8] == 0  # 16 = 1 + 7 + 7 + 1 = sum q-binom(3, k)

    # 5c. Exact determinantal minimum degree D_min({rk(A) <= k}) = n(m - k) across rectangular & square cases
    det_checks = [
        (2, 2, 1, 2, 5),
        (2, 3, 1, 3, 3),
        (2, 4, 1, 4, 3),
        (3, 3, 1, 6, 13),
        (3, 3, 2, 3, 14),
        (3, 4, 1, 8, 7),
        (4, 4, 1, 12, 29),
        (4, 4, 2, 8, 70),  # 70 = 35 row-spaces + 35 col-spaces!
    ]
    for m, n, k, expected_dmin, expected_null in det_checks:
        N_m = m * n
        S = [a for a in range(1 << N_m) if mat_rank_rect(a, m, n) <= k]
        res = dual_rm_nullities(S, N_m, k * n)
        assert res[expected_dmin] == expected_null, f"({m},{n},{k}) at d={expected_dmin}: {res[expected_dmin]} vs {expected_null}"
        assert res[expected_dmin - 1] == 0, f"({m},{n},{k}) at d={expected_dmin-1}: {res[expected_dmin-1]}"

    # 5d. Verify our 3-line k = 1 bipartite edge-cover monomial reduction on ALL 512 monomials of 3x3 matrices!
    S31 = [a for a in range(512) if mat_rank_rect(a, 3, 3) <= 1]
    reduced_count = 0
    for mon_mask in range(1, 512):
        if mon_mask.bit_count() <= 3:
            continue
        rows_touched = sorted({i for i in range(3) if any((mon_mask >> (3 * i + j)) & 1 for j in range(3))})
        cols_touched = sorted({j for j in range(3) if any((mon_mask >> (3 * i + j)) & 1 for i in range(3))})
        L = max(len(rows_touched), len(cols_touched))
        assert L <= 3
        new_mask = 0
        for idx in range(L):
            r = rows_touched[idx % len(rows_touched)]
            c = cols_touched[idx % len(cols_touched)]
            new_mask |= 1 << (3 * r + c)
        assert new_mask.bit_count() <= 3
        for a in S31:
            assert ((a & mon_mask) == mon_mask) == ((a & new_mask) == new_mask)
        reduced_count += 1
    assert reduced_count == 512 - (1 + 9 + 36 + 84)

    # 5e. Verify T48.9 / W48B on n = 2 quadratic varieties (random + OR-packing sharpness!)
    # Represent MM_2 outputs on 256 points
    mm2_out = [[0] * 256 for _ in range(4)]
    for x in range(256):
        a, b = x & 15, (x >> 4) & 15
        a00, a01, a10, a11 = (a >> 0) & 1, (a >> 1) & 1, (a >> 2) & 1, (a >> 3) & 1
        b00, b01, b10, b11 = (b >> 0) & 1, (b >> 1) & 1, (b >> 2) & 1, (b >> 3) & 1
        mm2_out[0][x] = (a00 & b00) ^ (a01 & b10)
        mm2_out[1][x] = (a00 & b01) ^ (a01 & b11)
        mm2_out[2][x] = (a10 & b00) ^ (a11 & b10)
        mm2_out[3][x] = (a10 & b01) ^ (a11 & b11)

    # W48B OR-packing: r = 2 = ceil(2^2 / 2) quadratic eqs kill AB identically:
    #   q1 = a00 + a01 + a00*a01 = 0, q2 = a10 + a11 + a10*a11 = 0 -> A = 0 -> AB = 0!
    V_or = [
        x for x in range(256)
        if (((x >> 0) & 1) | ((x >> 1) & 1)) == 0 and (((x >> 2) & 1) | ((x >> 3) & 1)) == 0
    ]
    assert len(V_or) == 16 and all(mm2_out[k][x] == 0 for k in range(4) for x in V_or)

    # Random single quadratic equation q_1 (sum d_i = 2) on MM_2 MUST leave dim >= 4 - 2 = 2 (and >= 3 - 2 = 1)!
    rng = random.Random(4805)
    mons2 = [()] + [(i,) for i in range(8)] + list(itertools.combinations(range(8), 2))
    min_dim_r1 = 5
    for _ in range(100):
        # random zero-constant quadratic (so 0 in V -> V nonempty!)
        coeffs = [0] + [rng.getrandbits(1) for _ in range(len(mons2) - 1)]
        V = []
        for x in range(256):
            v = 0
            for c, m in zip(coeffs, mons2):
                if c:
                    ok = 1
                    for i in m:
                        ok &= (x >> i) & 1
                    v ^= ok
            if v == 0:
                V.append(x)
        assert len(V) > 0
        # Compute dim span{1, (AB)_ij|_V} - 1
        one_v = (1 << len(V)) - 1
        rows = [one_v]
        for k in range(4):
            r = 0
            for idx, x in enumerate(V):
                if mm2_out[k][x]:
                    r |= 1 << idx
            rows.append(r)
        dim_aff = rank_f2_bitrows(rows) - 1
        assert dim_aff >= 4 - 2  # Sharp n^2 - 2 = 2!
        if dim_aff < min_dim_r1:
            min_dim_r1 = dim_aff

    # Explicit OR-packed quadratic q_1 = a00 + a01 + a00*a01 = a00 | a01 achieves sharp dim_aff == 2!
    V_row0 = [x for x in range(256) if (((x >> 0) & 1) | ((x >> 1) & 1)) == 0]
    one_r0 = (1 << len(V_row0)) - 1
    rows_r0 = [one_r0] + [
        sum((1 << idx) for idx, x in enumerate(V_row0) if mm2_out[k][x]) for k in range(4)
    ]
    dim_or1 = rank_f2_bitrows(rows_r0) - 1
    assert dim_or1 == 2  # Sharp n^2 - 2 = 2!

    return (
        f"Probe 5 OK | D_min(AB=0): n=2 -> 4 (null 5), n=3 -> 9 (null 16) | "
        f"D_min(rk<=k)=n(m-k) verified (incl 4x4 rk<=2 -> 8, null 70) | "
        f"3x3 rk<=1 {reduced_count} mons reduced | MM_2 r=1 rand min_dim={min_dim_r1}, OR-pack dim={dim_or1}, r=2 kills all"
    )


def main() -> None:
    t0 = time.time()
    for fn in (
        probe_1_leibniz_and_mixed_decoupling,
        probe_2_multiform_koszul_and_nonvacuity,
        probe_3_rim_wall_48A,
        probe_4_deg8_circuit_collapse,
        probe_5_variety_cuts_and_determinantal_degree,
    ):
        print(fn())
    rss_mib = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0
    print(f"ALL TRACK 48 PROBES PASSED in {time.time() - t0:.2f}s (peak RSS {rss_mib:.1f} MiB)")


if __name__ == "__main__":
    main()
