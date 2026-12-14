#!/usr/bin/env python3
"""
Track 57 (Neon Explorer #15 — Three-Axis Convergence: Leap C)
Deterministic Core-2 Verification & Falsification Harness.

Run:
    taskset -c 2 python3 -W error -B probe_track57.py

Covers:
  [A1] T57.A1: Universal Arbitrary-Distribution Linear-Probe TT* Ceiling O((log^2 N)/delta)
  [A2] T57.A2: Universal Shift-Invariant Nonlinear Kernel Welch-Collision Ceiling O((log^2 N)/delta)
  [A3] T57.A3: Explicit Polynomial-Rank Weil-Alman F_2 Rigidity Omega_M((p^2/r) log^2 p) up to p^{1/2-eps}
  [NA] N57.A1 & N57.A2: Higher-Degree RM_3 / Tr((x+y)^d) Collapse, F_4 Kloosterman L_1-Blowup,
       Non-Abelian SL_2(F_3) / H_3(F_3), & PG(2, q) Hamada / Sparsity Falsifications
  [B1] T57.B1 & N57.B3: Exact Zero-Annihilator Peeling for NC^0_2 (N = m+1) and Dense QuadPrinter (N = C(m,2)+1),
       plus exact N = C(m,2) sharpness witness
  [B2] T57.B2 & N57.B1 & N57.B2: Exhaustive 256-gate NC^0_3 classification, fixed-target kills,
       and Sub-Quadratic Greedy t-Vertex Linearization-Union Pure-Nat Avoid (N = O(m^2 / log m))
  [B3] T57.B3 & T57.B4: Non-Wrap-Around Shifted-Weil Rigid Linear Subspace W_D, Field-Action Code Subspace W_Code,
       Gabidulin MRD Difference-Cancellation White-Box Solver for A*(LR)+b, Pullback Solver for A*(LR+S)+b,
       and QuadPrinter = Projected Rank-1 Bilinear Equivalence
"""

from fractions import Fraction
import math
import random
import time
from itertools import combinations, product


# ============================================================================
# Shared Exact F_2 & Modular Linear Algebra Primitives
# ============================================================================

def f2_rank_masks(rows):
    pivots = {}
    for r in rows:
        v = r
        while v:
            lsb = (v & -v).bit_length() - 1
            if lsb in pivots:
                v ^= pivots[lsb]
            else:
                pivots[lsb] = v
                break
    return len(pivots)


def f2_left_kernel_basis(rows):
    pivots = {}
    ker = []
    for i, r in enumerate(rows):
        v = r
        c = 1 << i
        while v:
            lsb = (v & -v).bit_length() - 1
            if lsb in pivots:
                pv, pc = pivots[lsb]
                v ^= pv
                c ^= pc
            else:
                pivots[lsb] = (v, c)
                break
        else:
            ker.append(c)
    return ker


def f2_right_kernel_basis(rows, ncols):
    pivs = {}
    for r in rows:
        v = r
        while v:
            lsb = (v & -v).bit_length() - 1
            if lsb in pivs:
                v ^= pivs[lsb]
            else:
                pivs[lsb] = v
                break
    free_cols = [c for c in range(ncols) if c not in pivs]
    basis = []
    for fc in free_cols:
        z = 1 << fc
        for col in sorted(pivs.keys(), reverse=True):
            if bin((pivs[col] & ~(1 << col)) & z).count("1") & 1:
                z |= (1 << col)
        basis.append(z)
    return basis


def rank_mod_p(mat, p):
    rows = [row[:] for row in mat]
    nrows, ncols = len(rows), len(rows[0])
    rk = 0
    for col in range(ncols):
        piv = next((r for r in range(rk, nrows) if rows[r][col] % p != 0), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv_p = pow(rows[rk][col], p - 2, p)
        rows[rk] = [(v * inv_p) % p for v in rows[rk]]
        for r in range(nrows):
            if r != rk and rows[r][col] % p != 0:
                fac = rows[r][col]
                rows[r] = [(rows[r][j] - fac * rows[rk][j]) % p for j in range(ncols)]
        rk += 1
    return rk


def legendre_matrix(p):
    qr = set((x * x) % p for x in range(1, p))
    return [[1 if ((x + y) % p != 0 and (x + y) % p not in qr) else 0
             for y in range(p)] for x in range(p)]


def gf16_mul(a, b):
    res = 0
    for i in range(4):
        if (b >> i) & 1:
            res ^= (a << i)
    for bit in range(6, 3, -1):
        if (res >> bit) & 1:
            res ^= (0b10011 << (bit - 4))
    return res


# ============================================================================
# [A1] T57.A1: Universal Arbitrary-Distribution Linear-Probe TT* Ceiling
# ============================================================================

def check_A1_arbitrary_distribution_ceiling():
    print("[A1] T57.A1: Arbitrary-Distribution Weight-Split Welch-Collision Ceiling")
    # Verify on non-uniform / mixed-weight probe distributions mu over F_2^N (N = 23, L_23)
    p = 23
    Lp = legendre_matrix(p)
    delta = 0.08
    c_decay = 2.0  # (1 - 2*delta)^wt

    # Build a mixed-weight non-uniform probe distribution mu on weights w in {1, 2, 3, 14}
    rng = random.Random(5701)
    probes = []
    weights_mu = []
    # Mix light weights (1, 2, 3) and genuinely heavy weight (14)
    raw_items = (
        [(1, (i,)) for i in range(p)]
        + [(2, S) for S in rng.sample(list(combinations(range(p), 2)), 60)]
        + [(3, S) for S in rng.sample(list(combinations(range(p), 3)), 60)]
        + [(14, tuple(sorted(rng.sample(range(p), 14)))) for _ in range(40)]
    )
    raw_probs = [4.0 if w == 1 else (2.0 if w == 2 else (1.5 if w == 3 else 1.0)) for w, _ in raw_items]
    z_norm = sum(raw_probs)
    for (w, S), pr in zip(raw_items, raw_probs):
        v = [0] * p
        for col in S:
            for r in range(p):
                v[r] ^= Lp[r][col]
        sgn = [1 if bit == 0 else -1 for bit in v]
        probes.append((w, S, sgn))
        weights_mu.append(pr / z_norm)

    # Expected signal against i.i.d. delta-noise: b = sum_a mu(a) (1 - 2*delta)^wt(a)
    b = sum(mu * ((1.0 - c_decay * delta) ** w) for (w, _, _), mu in zip(probes, weights_mu))
    assert b > p ** (-0.25), "Signal should exceed Welch threshold for nontrivial regime"

    # Weighted Welch second moment: E_{a,b~mu}[<p_a, p_b>^2] >= 1 / p
    m = len(probes)
    e_sq = 0.0
    e_fourth = 0.0
    for i in range(m):
        vi = probes[i][2]
        mi = weights_mu[i]
        for j in range(m):
            vj = probes[j][2]
            ov = sum(vi[r] * vj[r] for r in range(p)) / p
            ov2 = ov * ov
            e_sq += mi * weights_mu[j] * ov2
            e_fourth += mi * weights_mu[j] * ov2 * ov2
    assert e_sq >= 1.0 / p - 1e-12
    assert e_fourth >= (1.0 / p) ** 2 - 1e-12

    # Weight-split threshold W = floor(ln(2/b) / (c_decay * delta))
    W = int(math.floor(math.log(2.0 / b) / (c_decay * delta)))
    mu_light = sum(mu for (w, _, _), mu in zip(probes, weights_mu) if w <= W)
    assert mu_light >= b / 2.0 - 1e-12
    # Exact |S_W| = sum_{j=0}^W C(p, j)
    card_SW = sum(math.comb(p, j) for j in range(min(W, p) + 1))
    diag_coll = sum(mu * mu for (w, _, _), mu in zip(probes, weights_mu) if w <= W)
    assert diag_coll >= (mu_light ** 2) / card_SW - 1e-15
    assert e_fourth >= diag_coll - 1e-15
    M_cert = (b ** 8) / e_fourth
    upper_bound = 4.0 * card_SW
    assert M_cert <= upper_bound + 1e-9
    print(f"  N={p}, delta={delta}, b={b:.4f}, W={W}, mu(S_W)={mu_light:.4f} >= b/2={b/2:.4f}")
    print(f"  Weighted Welch E[ov^2]={e_sq:.5f} >= 1/N={1/p:.5f}; M_cert={M_cert:.2f} <= 4|S_W|={upper_bound:.0f} (OK)")


# ============================================================================
# [A2] T57.A2: Universal Shift-Invariant Nonlinear Kernel Welch-Collision Ceiling
# ============================================================================

def check_A2_nonlinear_kernel_ceiling():
    print("\n[A2] T57.A2: Universal Shift-Invariant Nonlinear Kernel Ceiling")
    # Part 1: Verify sharp two-case lemma (w0 + u)^4 <= w0^2 + u^2 / R for mu <= 1/4, R <= 1
    worst_margin = 1e9
    for i in range(1001):
        w0 = i / 1000.0
        for j in range(101):
            u = (1.0 - w0) * 0.25 * (j / 100.0)
            margin = (w0 * w0 + u * u) - ((w0 + u) ** 4)
            if margin < worst_margin:
                worst_margin = margin
    assert worst_margin >= -1e-15

    # Part 2: Verify exact Walsh diagonal lower bound E[K(v_a + v_b)^2] >= sum_j w_j^2 / C(N, j)
    # on Legendre L_23 for nonlinear B-tuple Hamming kernels K(u) = (1 - wt(u)/p)^B, B = 1, 2, 3
    p = 23
    Lp = legendre_matrix(p)
    subs = list(combinations(range(p), 2))
    vecs = []
    for c1, c2 in subs:
        vecs.append([Lp[r][c1] ^ Lp[r][c2] for r in range(p)])
    m = len(vecs)
    for B in [1, 2, 3]:
        tot = 0.0
        for a in range(m):
            va = vecs[a]
            for b in range(m):
                vb = vecs[b]
                d = sum(va[r] ^ vb[r] for r in range(p))
                val = (1.0 - d / p) ** B
                tot += val * val
        avg_sq = tot / (m * m)
        if B == 1:
            w = [0.5, 0.5]
        elif B == 2:
            w = [0.25 + 1.0 / (4 * p), 0.5, (p - 1.0) / (4 * p)]
        else:
            w = [
                (1.0 + 3.0 / p) / 8.0,
                (3.0 + (3.0 * p - 2.0) / (p * p)) / 8.0,
                (3.0 * (p - 1.0) / p) / 8.0,
                ((p - 1.0) * (p - 2.0) / (p * p)) / 8.0,
            ]
        assert abs(sum(w) - 1.0) < 1e-12
        lb = sum((w[j] ** 2) / math.comb(p, j) for j in range(B + 1))
        assert avg_sq >= lb - 1e-12
        # Also verify the collapse when mu = 1 / (2 * sqrt(p)): b_K^4 <= E[K^2]
        mu = 1.0 / (2.0 * math.sqrt(p))
        b_K = sum(w[j] * (mu ** j) for j in range(B + 1))
        assert (b_K ** 4) <= lb + 1e-12
        print(f"  B={B} Hamming kernel (p={p}): E[K^2]={avg_sq:.6f} >= sum w_j^2/C(p,j)={lb:.6f} >= b_K^4={b_K**4:.6f}")
    print(f"  Two-case sharp margin min((w0^2 + u^2) - (w0+u)^4) = {worst_margin:.2e} (OK)")


# ============================================================================
# [A3] T57.A3: Explicit Polynomial-Rank Weil-Alman F_2 Rigidity (Beating SSS/Justesen by log N!)
# ============================================================================

def check_A3_poly_rank_weil_alman():
    print("\n[A3] T57.A3: Explicit Polynomial-Rank Weil-Alman F_2 Rigidity (Pure-Nat Dyadic Exponents)")
    # Exact verification of every inequality in the Lean-ready T57.A3 theorem:
    # For M >= 2, B >= 64*M, p >= 2^B, B_k = floor(B*(M-1)/(2M-1)) - 3,
    # even k with B <= 16*M*k and k <= 2^B_k:
    #   delta = B / (128 * M * k), t = M * k, s = 2 * M * k, r = (k * B) // 16,
    #   E_sig = 2 * (B // (32 * M) + 1)
    # Proves: matrixRigidity L_p r > delta * p^2 > (B^2 / (2100 * M)) * (p^2 / r)
    for M in [2, 3, 4, 5, 10]:
        for B in [64 * M, 128 * M, 256 * M]:
            Bk = (B * (M - 1)) // (2 * M - 1) - 3
            k_min = (B + 16 * M - 1) // (16 * M)
            if k_min % 2 == 1:
                k_min += 1
            k_max = 1 << Bk
            for k in [k_min, 1 << (Bk // 2), k_max]:
                if k < k_min or k > k_max:
                    continue
                if k % 2 == 1:
                    k += 1
                assert B <= 16 * M * k and k <= k_max
                delta = Fraction(B, 128 * M * k)
                assert Fraction(0) < 2 * delta <= Fraction(1, 4)
                # 1. Pure-Nat signal exponent E_sig
                E_sig = 2 * (B // (32 * M) + 1)
                # Exact check: 4*delta*k = B/(32*M) <= B//(32*M) + 1 => (1 - 2*delta)^{-k} <= exp(4*delta*k) < 4^(E_sig/2) = 2^E_sig
                assert 4 * delta * k == Fraction(B, 32 * M)
                assert 4 * delta * k < (E_sig // 2)
                if k < (1 << 400):
                    # Direct floating-point cross-check when k fits in float64
                    assert -k * math.log2(1.0 - float(2 * delta)) <= E_sig
                # 2. hsmall: (2*k)^2 <= 2^B (pure integer exponent check!)
                assert 2 * Bk + 2 <= B
                # 3. hcond: k*(k-1) * 2^E_sig < 2^B (pure integer exponent check!)
                assert 2 * Bk + E_sig < B
                # 4. htail: 4^M * k^(2M-1) <= 2^(B*(M-1)) (pure integer exponent check!)
                assert 2 * M + (2 * M - 1) * Bk <= B * (M - 1)
                # 5. hfinal: r + 1 + 4*M*k + 4*M*k*E_sig <= k * (B - Bk) (pure integer!)
                r = (k * B) // 16
                assert r + 1 + 4 * M * k + 4 * M * k * E_sig <= k * (B - Bk)
                # 6. Exact product bound r * delta > B^2 / (2100 * M)
                assert r * delta > Fraction(B * B, 2100 * M)
        alpha_max = (M - 1) / (2 * M - 1)
        print(f"  M={M:2d} (r up to p^{alpha_max:.4f} * log p): ALL pure-Nat dyadic inequalities verified at B={64*M},{128*M},{256*M}!")


# ============================================================================
# [NA] N57.A1 & N57.A2: Higher-Degree RM_3 / Kloosterman / Non-Abelian / PG(2, q)
# ============================================================================

def check_NA_algebraic_falsifications():
    print("\n[NA] N57.A1 & N57.A2: Higher-Degree RM_3, Kloosterman F_4, Non-Abelian Groups, & PG(2,q)")
    # F_{27} = F_3[t] / (t^3 - t + 1)
    def f27_add(a, b):
        return ((a[0] + b[0]) % 3, (a[1] + b[1]) % 3, (a[2] + b[2]) % 3)

    def f27_mul(a, b):
        c = [0] * 5
        for i in range(3):
            for j in range(3):
                c[i + j] = (c[i + j] + a[i] * b[j]) % 3
        c[2] = (c[2] + c[4]) % 3
        c[1] = (c[1] + 2 * c[4] + c[3]) % 3
        c[0] = (c[0] + 2 * c[3]) % 3
        return (c[0], c[1], c[2])

    def f27_pow(a, e):
        res, base = (1, 0, 0), a
        while e > 0:
            if e & 1:
                res = f27_mul(res, base)
            base = f27_mul(base, base)
            e >>= 1
        return res

    def f27_tr(a):
        s = f27_add(f27_add(a, f27_pow(a, 3)), f27_pow(a, 9))
        assert s[1] == 0 and s[2] == 0
        return s[0]

    elems27 = list(product(range(3), repeat=3))
    inv27 = {a: ((0, 0, 0) if a == (0, 0, 0) else f27_pow(a, 25)) for a in elems27}
    blocks = {0: ((1, 0), (0, 1)), 1: ((0, 1), (1, 1)), 2: ((1, 1), (1, 0))}

    def lift_f4_to_f2_rank(M_exp):
        n = len(M_exp)
        M2 = [[0] * (2 * n) for _ in range(2 * n)]
        for i in range(n):
            for j in range(n):
                b = blocks[M_exp[i][j]]
                M2[2 * i][2 * j], M2[2 * i][2 * j + 1] = b[0]
                M2[2 * i + 1][2 * j], M2[2 * i + 1][2 * j + 1] = b[1]
        return rank_mod_p(M2, 2)

    # N57.A1a: Univariate Tr((x+y)^d) & Multivariate RM_3(2,3)
    M_tr1 = [[f27_tr(f27_add(x, y)) for y in elems27] for x in elems27]
    M_tr3 = [[f27_tr(f27_pow(f27_add(x, y), 3)) for y in elems27] for x in elems27]
    M_tr5 = [[f27_tr(f27_pow(f27_add(x, y), 5)) for y in elems27] for x in elems27]
    M_kl = [[f27_tr(inv27[f27_add(x, y)]) for y in elems27] for x in elems27]
    M_rm2_bi = [[((x[0]*y[0] + x[1]*y[1] + x[2]*y[2])**2 + x[0]*y[1] + 2*x[1]*y[2] + x[2]*y[0]) % 3
                 for y in elems27] for x in elems27]

    rk_tr1, rk2_tr1 = rank_mod_p(M_tr1, 3), lift_f4_to_f2_rank(M_tr1)
    rk_tr3, rk2_tr3 = rank_mod_p(M_tr3, 3), lift_f4_to_f2_rank(M_tr3)
    rk_tr5, rk2_tr5 = rank_mod_p(M_tr5, 3), lift_f4_to_f2_rank(M_tr5)
    rk_kl, rk2_kl = rank_mod_p(M_kl, 3), lift_f4_to_f2_rank(M_kl)
    rk_rm2, rk2_rm2 = rank_mod_p(M_rm2_bi, 3), lift_f4_to_f2_rank(M_rm2_bi)
    assert rk_tr1 == 2 and rk2_tr1 == 2
    assert rk_tr3 == 2 and rk2_tr3 == 2
    assert rk_tr5 == 8 and rk2_tr5 == 18
    assert rk_kl == 18 and rk2_kl == 34
    assert rk_rm2 == 9 and rk2_rm2 == 46
    print(f"  [N57.A1a] F_27 rank collapses: Tr(x+y)^1,3 -> (rk3=2, rk2=2/54); Tr(x+y)^5 -> (rk3=8, rk2=18/54); "
          f"RM_3(2,3) biq -> (rk3=9, rk2=46/54)")

    # N57.A1b: Kloosterman F_4 L_1-norm blowup (|c_0|+|c_1|+|c_2| = 5/3 => (25/9)^k)
    c0, c1, c2 = -1.0 / 3.0, 2.0 / 3.0, 2.0 / 3.0
    l1_norm = abs(c0) + abs(c1) + abs(c2)
    assert abs(l1_norm - 5.0 / 3.0) < 1e-12
    blowup_k4 = (l1_norm ** 8) * (8.0 / math.sqrt(27.0))
    assert blowup_k4 > 90.0
    print(f"  [N57.A1b] F_4 Kloosterman: rk3={rk_kl}/27, Phi_2 rk2={rk2_kl}/54, 3-pt DFT L_1=5/3 => k=4 Weil blowup={blowup_k4:.2f}")

    # N57.A2: PG(2, 4) Hamada collapse (rk = 3^2 + 1 = 10), SL_2(F_3) & H_3(F_3) Cayley vs Legendre L_23
    f4_mul = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
    f4_inv = [0, 1, 3, 2]
    pts_pg4, seen = [], set()
    for v in product(range(4), repeat=3):
        if v == (0, 0, 0):
            continue
        first = next(c for c in v if c != 0)
        nv = tuple(f4_mul[x][f4_inv[first]] for x in v)
        if nv not in seen:
            seen.add(nv)
            pts_pg4.append(nv)
    M_pg4 = [[1 if (f4_mul[p[0]][l[0]] ^ f4_mul[p[1]][l[1]] ^ f4_mul[p[2]][l[2]]) == 0 else 0
              for l in pts_pg4] for p in pts_pg4]
    rk_pg4 = rank_mod_p(M_pg4, 2)
    nnz_pg4 = sum(sum(r) for r in M_pg4)
    assert len(M_pg4) == 21 and rk_pg4 == 10 and nnz_pg4 == 105

    SL23 = [(a, b, c, d) for a, b, c, d in product(range(3), repeat=4) if (a * d - b * c) % 3 == 1]
    assert len(SL23) == 24
    def sl2_mul(g, h):
        return ((g[0]*h[0]+g[1]*h[2])%3, (g[0]*h[1]+g[1]*h[3])%3,
                (g[2]*h[0]+g[3]*h[2])%3, (g[2]*h[1]+g[3]*h[3])%3)

    H3 = list(product(range(3), repeat=3))
    def h3_mul(g, h):
        return ((g[0]+h[0])%3, (g[1]+h[1])%3, (g[2]+h[2]+g[0]*h[1])%3)

    def max_k2_overlap(M):
        n = len(M)
        vecs = [[1 if (M[r][c1] ^ M[r][c2]) == 0 else -1 for r in range(n)] for c1, c2 in combinations(range(n), 2)]
        samp = random.Random(7).sample(range(len(vecs)), min(len(vecs), 150))
        return max(abs(sum(vecs[samp[i]][r] * vecs[samp[j]][r] for r in range(n))) / n
                   for i in range(len(samp)) for j in range(i + 1, len(samp)))

    rng2 = random.Random(123)
    S_sl2 = set(rng2.sample(SL23, 12))
    S_h3 = set(rng2.sample(H3, 13))
    M_sl2 = [[1 if sl2_mul(g, h) in S_sl2 else 0 for h in SL23] for g in SL23]
    M_h3 = [[1 if h3_mul(g, h) in S_h3 else 0 for h in H3] for g in H3]
    M_l23 = legendre_matrix(23)
    ov_sl2, ov_h3, ov_l23 = max_k2_overlap(M_sl2), max_k2_overlap(M_h3), max_k2_overlap(M_l23)
    assert ov_l23 < ov_h3 < ov_sl2 + 1e-9
    print(f"  [N57.A2] PG(2,4): N=21, Hamada rk={rk_pg4}=3^2+1, nnz={nnz_pg4}; "
          f"k=2 max_ov: L_23={ov_l23:.4f} < H_3(F_3)={ov_h3:.4f} < SL_2(F_3)={ov_sl2:.4f} (OK)")


# ============================================================================
# [B1] T57.B1 & N57.B3: NC^0_2 (N = m+1) & Dense QuadPrinter Peeling (N = C(m,2)+1)
# ============================================================================

def eval_nc02(G, x):
    y = 0
    for i, (a, b, tt) in enumerate(G):
        idx = ((x >> a) & 1) | (((x >> b) & 1) << 1)
        if (tt >> idx) & 1:
            y |= (1 << i)
    return y


def avoid_nc02(m, G):
    N = len(G)
    assert N >= m + 1
    fixed = {}
    y_out = [0] * N
    active = list(range(N))
    while True:
        nonlinear = None
        affine_eqs = []
        for i in active:
            a, b, tt = G[i]
            fa, fb = a in fixed, b in fixed
            if fa and fb:
                val = (tt >> (fixed[a] | (fixed[b] << 1))) & 1
                y_out[i] = val ^ 1
                return sum(bit << idx for idx, bit in enumerate(y_out))
            if fa:
                va = fixed[a]
                v0, v1 = (tt >> va) & 1, (tt >> (va | 2)) & 1
                if v0 == v1:
                    y_out[i] = v0 ^ 1
                    return sum(bit << idx for idx, bit in enumerate(y_out))
                affine_eqs.append((i, 1 << b, v0))
            elif fb:
                vb = fixed[b]
                v0, v1 = (tt >> (vb << 1)) & 1, (tt >> (1 | (vb << 1))) & 1
                if v0 == v1:
                    y_out[i] = v0 ^ 1
                    return sum(bit << idx for idx, bit in enumerate(y_out))
                affine_eqs.append((i, 1 << a, v0))
            elif a == b:
                v0, v1 = tt & 1, (tt >> 3) & 1
                if v0 == v1:
                    y_out[i] = v0 ^ 1
                    return sum(bit << idx for idx, bit in enumerate(y_out))
                affine_eqs.append((i, 1 << a, v0))
            else:
                c0 = tt & 1
                ca = ((tt >> 1) & 1) ^ c0
                cb = ((tt >> 2) & 1) ^ c0
                cab = ((tt >> 3) & 1) ^ ((tt >> 1) & 1) ^ ((tt >> 2) & 1) ^ c0
                if cab:
                    nonlinear = (i, a, b, tt)
                    break
                lmask = (ca << a) | (cb << b)
                if lmask == 0:
                    y_out[i] = c0 ^ 1
                    return sum(bit << idx for idx, bit in enumerate(y_out))
                affine_eqs.append((i, lmask, c0))
        if nonlinear is not None:
            i, a, b, tt = nonlinear
            ones = [s for s in range(4) if (tt >> s) & 1]
            if len(ones) == 1:
                y_out[i], s = 1, ones[0]
            else:
                zeros = [s for s in range(4) if not ((tt >> s) & 1)]
                assert len(zeros) == 1
                y_out[i], s = 0, zeros[0]
            fixed[a], fixed[b] = s & 1, (s >> 1) & 1
            active.remove(i)
        else:
            ker = f2_left_kernel_basis([eq[1] for eq in affine_eqs])
            assert ker
            cmask = ker[0]
            const_sum, piv_out = 0, None
            for j, (out_i, _, cc) in enumerate(affine_eqs):
                if (cmask >> j) & 1:
                    const_sum ^= cc
                    piv_out = out_i
            y_out[piv_out] = const_sum ^ 1
            return sum(bit << idx for idx, bit in enumerate(y_out))


def pair_index_table(m):
    pairs = [(i, j) for i in range(m) for j in range(i + 1, m)]
    return pairs, {p: k for k, p in enumerate(pairs)}


def eval_quad_printer(G, x, pairs):
    y = 0
    for idx, (qmask, lmask, c) in enumerate(G):
        val = c ^ (bin(lmask & x).count("1") & 1)
        qm = qmask
        while qm:
            lsb = (qm & -qm).bit_length() - 1
            i, j = pairs[lsb]
            if ((x >> i) & 1) and ((x >> j) & 1):
                val ^= 1
            qm &= qm - 1
        if val:
            y |= (1 << idx)
    return y


def subst_var_in_quad(poly, piv, expr_mask, pairs, pidx):
    qmask, lmask, c = poly
    new_q, new_l, new_c = 0, lmask, c
    if (new_l >> piv) & 1:
        new_l ^= (1 << piv) ^ expr_mask
    qm = qmask
    while qm:
        lsb = (qm & -qm).bit_length() - 1
        i, j = pairs[lsb]
        qm &= qm - 1
        if i != piv and j != piv:
            new_q ^= (1 << lsb)
        else:
            other = j if i == piv else i
            em = expr_mask
            while em:
                b = (em & -em).bit_length() - 1
                em &= em - 1
                if b == other:
                    new_l ^= (1 << other)
                else:
                    u, v = (other, b) if other < b else (b, other)
                    new_q ^= (1 << pidx[(u, v)])
    return (new_q, new_l, new_c)


def avoid_dense_quad_peeling(m, G):
    N = len(G)
    assert N >= m * (m - 1) // 2 + 1
    pairs, pidx = pair_index_table(m)
    active = [(1 << i, G[i]) for i in range(N)]
    y_constraints = []
    while True:
        ker = f2_left_kernel_basis([poly[0] for _, poly in active])
        assert ker
        cmask = ker[0]
        comb_y = comb_l = comb_c = 0
        piv_idx = None
        for idx, (ym, (_, lm, cc)) in enumerate(active):
            if (cmask >> idx) & 1:
                comb_y ^= ym
                comb_l ^= lm
                comb_c ^= cc
                if piv_idx is None:
                    piv_idx = idx
        if comb_l == 0:
            y_constraints.append((comb_y, comb_c ^ 1))
            break
        y_constraints.append((comb_y, comb_c))
        piv_var = (comb_l & -comb_l).bit_length() - 1
        expr_mask = comb_l ^ (1 << piv_var)
        active = [
            (ym, subst_var_in_quad(poly, piv_var, expr_mask, pairs, pidx))
            for idx, (ym, poly) in enumerate(active)
            if idx != piv_idx
        ]
    pivs = {}
    for ym, rhs in y_constraints:
        v, r = ym, rhs & 1
        while v:
            lsb = (v & -v).bit_length() - 1
            if lsb in pivs:
                pv, pr = pivs[lsb]
                v ^= pv
                r ^= pr
            else:
                pivs[lsb] = (v, r)
                break
        else:
            assert r == 0
    y_star = 0
    for col in sorted(pivs.keys(), reverse=True):
        pv, pr = pivs[col]
        if pr ^ (bin((pv & ~(1 << col)) & y_star).count("1") & 1):
            y_star |= (1 << col)
    return y_star


def check_B1_peeling_and_sharpness():
    print("\n[B1] T57.B1 & N57.B3: NC^0_2 (N=m+1) & Dense QuadPrinter (N=C(m,2)+1) Peeling")
    rng = random.Random(5702)
    # T57.B1a: NC^0_2 at N = m + 1
    tot_nc02 = 0
    for m_t in [4, 6, 8, 10, 12]:
        for _ in range(25):
            G = [(a, b, rng.choice([1, 2, 4, 8, 7, 11, 13, 14, rng.randrange(16)]))
                 for a, b in (rng.sample(range(m_t), 2) for _ in range(m_t + 1))]
            y_star = avoid_nc02(m_t, G)
            for x in range(1 << m_t):
                assert eval_nc02(G, x) != y_star
            tot_nc02 += 1
    print(f"  [T57.B1a] NC^0_2 Avoid (N = m + 1): {tot_nc02}/{tot_nc02} brute-force verified (m=4..12)")

    # T57.B1b: Dense QuadPrinter at N = C(m, 2) + 1
    tot_qp = 0
    for m_t in [4, 5, 6, 7, 8, 9, 10]:
        pairs, _ = pair_index_table(m_t)
        npairs = len(pairs)
        G_adv = [((1 << k), 0, 0) for k in range(npairs)] + [(0, 1, 0)]
        y_star = avoid_dense_quad_peeling(m_t, G_adv)
        for x in range(1 << m_t):
            assert eval_quad_printer(G_adv, x, pairs) != y_star
        tot_qp += 1
        for _ in range(5):
            G_r = [(rng.randrange(1 << npairs), rng.randrange(1 << m_t), rng.randrange(2))
                   for _ in range(npairs + 1)]
            y_star = avoid_dense_quad_peeling(m_t, G_r)
            for x in range(1 << m_t):
                assert eval_quad_printer(G_r, x, pairs) != y_star
            tot_qp += 1
    print(f"  [T57.B1b] Dense QuadPrinter Peeling (N = C(m,2) + 1): {tot_qp}/{tot_qp} brute-force verified (m=4..10)")

    # N57.B3: Exact N = C(m, 2) sharpness witness (m = 4, N = 6) with zero quad kernel & zero deg-1 annihilator
    pairs4, _ = pair_index_table(4)
    rng_s = random.Random(99)
    G_sharp = [(1 << k, rng_s.randrange(16), rng_s.randrange(2)) for k in range(6)]
    assert len(f2_left_kernel_basis([p[0] for p in G_sharp])) == 0
    img = sorted({eval_quad_printer(G_sharp, x, pairs4) for x in range(16)})
    # Degree-1 monomial evaluation columns on img (constant + 6 coordinates)
    cols_d1 = [(1 << len(img)) - 1]
    for bit in range(6):
        cols_d1.append(sum((1 << r) for r, y in enumerate(img) if (y >> bit) & 1))
    assert f2_rank_masks(cols_d1) == 7  # zero degree-1 annihilators!
    print(f"  [N57.B3] Exact N = C(4,2) = 6 sharpness witness: quad-kernel=0, deg-1 annihilators=0, |Range|={len(img)} (OK)")


# ============================================================================
# [B2] T57.B2, N57.B1, N57.B2: Exhaustive NC^0_3 Census & Sub-Quadratic Linearization-Union Avoid
# ============================================================================

def eval_single_and(G, x):
    y = 0
    for i, (a, b, lmask, c) in enumerate(G):
        if ((((x >> a) & 1) & ((x >> b) & 1)) ^ (bin(lmask & x).count("1") & 1) ^ c):
            y |= (1 << i)
    return y


def avoid_linearization_union(m, G, t):
    N = len(G)
    S = []
    covered = set()
    for _ in range(t):
        best_v, best_gain = None, -1
        for v in range(m):
            if v in S:
                continue
            gain = sum(1 for i in range(N) if i not in covered and (G[i][0] == v or G[i][1] == v))
            if gain > best_gain:
                best_gain, best_v = gain, v
        S.append(best_v)
        for i in range(N):
            if G[i][0] == best_v or G[i][1] == best_v:
                covered.add(i)
    I_S = sorted(covered)
    e = len(I_S)
    # Verify exact pure-Nat telescoping bound: e * m * (m - 1) >= N * t * (2 * m - t - 1)
    assert e * m * (m - 1) >= N * t * (2 * m - t - 1)

    free_vars = [v for v in range(m) if v not in S]
    v2pos = {v: pos for pos, v in enumerate(free_vars)}
    S2pos = {v: pos for pos, v in enumerate(S)}

    branches = []
    total_card = 0
    for alpha in range(1 << t):
        rows, consts = [], []
        for i in I_S:
            a, b, lmask, c = G[i]
            rmask, rconst = 0, c
            for v in range(m):
                if (lmask >> v) & 1:
                    if v in S2pos:
                        rconst ^= (alpha >> S2pos[v]) & 1
                    else:
                        rmask ^= (1 << v2pos[v])
            if a in S2pos and b in S2pos:
                rconst ^= ((alpha >> S2pos[a]) & 1) & ((alpha >> S2pos[b]) & 1)
            elif a in S2pos:
                if (alpha >> S2pos[a]) & 1:
                    rmask ^= (1 << v2pos[b])
            else:
                if (alpha >> S2pos[b]) & 1:
                    rmask ^= (1 << v2pos[a])
            rows.append(rmask)
            consts.append(rconst)
        full_rk = f2_rank_masks(rows)
        branches.append({"rows": rows, "consts": consts, "full_rk": full_rk, "pivs": {}, "alive": True})
        total_card += (1 << full_rk)

    assert total_card < (1 << e)

    def try_add_row(pivs, row_mask, rhs_bit):
        v, r = row_mask, rhs_bit & 1
        while v:
            lsb = (v & -v).bit_length() - 1
            if lsb in pivs:
                pv, pr = pivs[lsb]
                v ^= pv
                r ^= pr
            else:
                return True, (lsb, v, r)
        return (r == 0), None

    y_bits = [0] * N
    for j in range(e):
        phi0 = phi1 = 0
        upd0, upd1 = [], []
        for br in branches:
            if not br["alive"]:
                upd0.append((False, None))
                upd1.append((False, None))
                continue
            rm, rc, cur_rk = br["rows"][j], br["consts"][j], len(br["pivs"])
            ok0, piv0 = try_add_row(br["pivs"], rm, rc)
            ok1, piv1 = try_add_row(br["pivs"], rm, rc ^ 1)
            upd0.append((ok0, piv0))
            upd1.append((ok1, piv1))
            if ok0:
                phi0 += 1 << (br["full_rk"] - (cur_rk + (1 if piv0 is not None else 0)))
            if ok1:
                phi1 += 1 << (br["full_rk"] - (cur_rk + (1 if piv1 is not None else 0)))
        assert phi0 + phi1 < (1 << (e - j))
        chosen = 0 if phi0 < (1 << (e - j - 1)) else 1
        y_bits[I_S[j]] = chosen
        for br, (ok, piv) in zip(branches, upd0 if chosen == 0 else upd1):
            if not br["alive"]:
                continue
            if not ok:
                br["alive"] = False
            elif piv is not None:
                br["pivs"][piv[0]] = (piv[1], piv[2])

    assert all(not br["alive"] for br in branches)
    return sum(bit << i for i, bit in enumerate(y_bits)), e


def check_B2_subquad_avoid_and_nc03_census():
    print("\n[B2] T57.B2, N57.B1, & N57.B2: NC^0_3 Census & Sub-Quadratic Linearization-Union Avoid")
    # N57.B1: Exhaustive 256-gate NC^0_3 census
    cnt_aff = cnt_unb = cnt_unb_aff = cnt_1lin = cnt_maj = cnt_maj_2sat = 0
    for code in range(256):
        tt = [(code >> x) & 1 for x in range(8)]
        anf = list(tt)
        for bit in range(3):
            for mask in range(8):
                if mask & (1 << bit):
                    anf[mask] ^= anf[mask ^ (1 << bit)]
        deg = max((bin(m).count("1") for m in range(8) if anf[m]), default=0)
        wt = sum(tt)
        if deg <= 1:
            cnt_aff += 1
        elif wt != 4:
            cnt_unb += 1
            minor_y = 1 if wt < 4 else 0
            pts = [x for x in range(8) if tt[x] == minor_y]
            if any(len({bin(c & x).count("1") & 1 for x in pts}) == 1 for c in range(1, 8)):
                cnt_unb_aff += 1
        else:
            assert deg == 2
            qmasks = [m for m in (3, 5, 6) if anf[m]]
            if any(all((m & (1 << v)) != 0 for m in qmasks) for v in range(3)):
                cnt_1lin += 1
            else:
                cnt_maj += 1
                # Schaefer 2-SAT exactness: both fibers closed under coordinatewise MAJ_3
                ok_2sat = True
                for y in (0, 1):
                    Sset = {x for x in range(8) if tt[x] == y}
                    if any(((a & b) | (b & c) | (a & c)) not in Sset for a in Sset for b in Sset for c in Sset):
                        ok_2sat = False
                if ok_2sat:
                    cnt_maj_2sat += 1
    assert (cnt_aff, cnt_unb, cnt_unb_aff, cnt_1lin, cnt_maj, cnt_maj_2sat) == (16, 184, 184, 48, 8, 8)
    print("  [N57.B1] 256-gate NC^0_3 census: 16 affine + 184 unbalanced (184/184 affine fiber) + "
          "48 1-var-lin + 8 MAJ_3 (0 1-var-lin, 8/8 2-SAT-exact)")

    # T57.B2 + N57.B2: Sub-quadratic brute-force verified across Goldreich4, Bipartite NC^0_3, Dense-Lin+Single-AND
    rng = random.Random(5703)
    for kind in ["goldreich4", "nc03_bipartite", "dense_linear_single_and"]:
        passed = 0
        for m_t, t_t in [(10, 4), (12, 4), (14, 5)]:
            N_th = (m_t * m_t * (m_t - 1)) // (t_t * (2 * m_t - t_t - 1)) + 1
            assert N_th < m_t * (m_t - 1) // 2
            for _ in range(5):
                G = []
                for _ in range(N_th):
                    if kind == "goldreich4":
                        a, b, c, d = rng.sample(range(m_t), 4)
                        G.append((a, b, (1 << c) | (1 << d), rng.randrange(2)))
                    elif kind == "nc03_bipartite":
                        half = m_t // 2
                        a, b = rng.sample(range(half, m_t), 2)
                        G.append((a, b, 1 << rng.randrange(half), 0))
                    else:
                        a, b = rng.sample(range(m_t), 2)
                        G.append((a, b, rng.randrange(1 << m_t), rng.randrange(2)))
                if kind == "nc03_bipartite":
                    # N57.B2: verify BOTH 0^N and 1^N are in Range(G)!
                    assert eval_single_and(G, 0) == 0
                    x_adv = ((1 << (m_t - m_t // 2)) - 1) << (m_t // 2)
                    assert eval_single_and(G, x_adv) == (1 << N_th) - 1
                y_star, e = avoid_linearization_union(m_t, G, t_t)
                assert e >= m_t + 1
                for x in range(1 << m_t):
                    assert eval_single_and(G, x) != y_star
                passed += 1
        print(f"  [T57.B2] {kind:24s}: {passed}/15 brute-force verified (m=10,12,14; N < C(m,2))")

    # Large-m sub-quadratic demonstration at m = 40, 80, 100
    for m_big, t_big in [(40, 8), (80, 10), (100, 10)]:
        N_th = (m_big * m_big * (m_big - 1)) // (t_big * (2 * m_big - t_big - 1)) + 1
        N_c2 = m_big * (m_big - 1) // 2 + 1
        G = [(a, b, rng.randrange(1 << m_big), rng.randrange(2))
             for a, b in (rng.sample(range(m_big), 2) for _ in range(N_th))]
        _, e = avoid_linearization_union(m_big, G, t_big)
        assert e >= m_big + 1
        print(f"  [T57.B2 scale] m={m_big:3d}, t={t_big:2d}: N={N_th:4d} ({N_c2/N_th:.2f}x below C(m,2)+1={N_c2}), |I(S)|={e}")


# ============================================================================
# [B3] T57.B3 & T57.B4: Rigid Linear Subspaces (W_D, W_Code), White-Box A*(LR+S)+b, & Unification
# ============================================================================

def check_B3_mixed_rigidity_avoid():
    print("\n[B3] T57.B3 & T57.B4: Rigid Linear Subspaces W_D / W_Code & White-Box A*(LR+S)+b Avoid")
    # T57.B3a: Non-Wrap-Around Shifted-Weil Constant-Fraction Rigid Linear Subspace W_D
    for p_t, D_t in [(11, 3), (13, 3), (19, 4), (23, 4)]:
        cols = p_t - D_t
        qr = set((x * x) % p_t for x in range(1, p_t))
        basis_L = [
            [[1 if ((x + y + a) % p_t != 0 and (x + y + a) % p_t not in qr) else 0
              for y in range(cols)] for x in range(p_t)]
            for a in range(D_t)
        ]
        worst_ov = 0.0
        for cmask in range(1, 1 << D_t):
            C = [a for a in range(D_t) if (cmask >> a) & 1]
            MC = [[0] * cols for _ in range(p_t)]
            for a in C:
                for x in range(p_t):
                    for y in range(cols):
                        MC[x][y] ^= basis_L[a][x][y]
            subs = list(combinations(range(cols), 2))
            if len(subs) > 40:
                subs = random.Random(cmask).sample(subs, 40)
            pvecs = [[1 if (MC[x][S[0]] ^ MC[x][S[1]]) == 0 else -1 for x in range(p_t)] for S in subs]
            for i in range(len(subs)):
                for j in range(i + 1, len(subs)):
                    T = set(subs[i]) ^ set(subs[j])
                    a_max, y_max = max(C), max(T)
                    assert a_max + y_max < p_t
                    assert sum(1 for a in C for y in T if (a + y) % p_t == a_max + y_max) == 1
                    ov = abs(sum(pvecs[i][x] * pvecs[j][x] for x in range(p_t))) / p_t
                    worst_ov = max(worst_ov, ov)
                    assert ov <= (4.0 * D_t) / math.sqrt(p_t) + 1e-12
        print(f"  [T57.B3a] W_D (p={p_t:2d}, D={D_t}, cols={cols:2d}): all {2**D_t - 1:2d} nonzero matrices unique-root non-square, "
              f"worst k=2 ov={worst_ov:.4f}")

    # T57.B3b: Field-Action Code-Rigid Linear Subspace W_Code (GF(16) on [15, 4, 8]_2 Simplex)
    G_simp = [[(j >> r) & 1 for j in range(1, 16)] for r in range(4)]
    W_code = []
    for alpha in range(16):
        cols = [gf16_mul(alpha, 1 << c) for c in range(4)]
        A_a = [[(cols[c] >> r) & 1 for c in range(4)] for r in range(4)]
        M_a = [[sum(A_a[i][k] & G_simp[k][j] for k in range(4)) & 1 for j in range(15)] for i in range(4)]
        W_code.append(M_a)
        if alpha != 0:
            min_w = min(sum(sum(((x >> r) & 1) & M_a[r][c] for r in range(4)) & 1 for c in range(15))
                        for x in range(1, 16))
            assert min_w == 8
    for a in range(16):
        for b in range(16):
            for r in range(4):
                for c in range(15):
                    assert (W_code[a][r][c] ^ W_code[b][r][c]) == W_code[a ^ b][r][c]
    print("  [T57.B3b] W_Code = {alpha * G_simplex : alpha in GF(16)}: 4-dim subspace, 15/15 nonzero d_min = 8")

    # T57.B3c-d: Gabidulin MRD Difference-Cancellation Solver (A*(LR)+b) & Pullback Solver (A*(LR+S)+b)
    def gab4(c0, c1):
        cols = [gf16_mul(c0, 1 << j) ^ gf16_mul(c1, gf16_mul(1 << j, 1 << j)) for j in range(4)]
        mask = 0
        for r in range(4):
            for c in range(4):
                if (cols[c] >> r) & 1:
                    mask |= (1 << (4 * r + c))
        return mask

    def mat4_rk(mask):
        return f2_rank_masks([(mask >> (4 * r)) & 0xF for r in range(4)])

    W_gab = [gab4(c0, c1) for c0 in range(16) for c1 in range(16)]
    assert len(set(W_gab)) == 256 and all(mat4_rk(m4) >= 3 for m4 in W_gab if m4 != 0)
    rank_le_1 = {sum((v << (4 * r)) for r in range(4) if (u >> r) & 1) for u in range(16) for v in range(16)}
    assert len(rank_le_1) == 226
    R_4_1_1 = set(rank_le_1)
    for m4 in rank_le_1:
        for bit in range(16):
            R_4_1_1.add(m4 ^ (1 << bit))

    rng = random.Random(5704)
    # Test N57.B2 kernel-adversary & Gabidulin Difference-Cancellation Solver for d = 0..5
    tot_gab = 0
    for d_t in range(6):
        M_out = 16 - d_t
        for _ in range(10):
            if d_t > 0:
                # Adversarial kernel containing actual Gabidulin matrix W_gab[1]! (N57.B2 kill of fixed M*)
                K_b = [W_gab[1]]
                while len(K_b) < d_t:
                    cand = rng.randrange(1, 1 << 16)
                    if f2_rank_masks(K_b + [cand]) > len(K_b):
                        K_b.append(cand)
                A_rows = f2_right_kernel_basis(K_b, 16)
            else:
                A_rows = []
                while len(A_rows) < 16:
                    cand = rng.randrange(1, 1 << 16)
                    if f2_rank_masks(A_rows + [cand]) > len(A_rows):
                        A_rows.append(cand)
            b_vec = rng.randrange(1 << M_out)
            K_basis = f2_right_kernel_basis(A_rows, 16)
            K_all = [0]
            for kb in K_basis:
                K_all = K_all + [z ^ kb for z in K_all]
            # Difference-Cancellation guarantees winner inside first 2^d + 1 candidates!
            M_win = next(mc for mc in W_gab[: (1 << len(K_basis)) + 1] if all(mat4_rk(mc ^ z) > 1 for z in K_all))
            y_star = b_vec
            for i, row in enumerate(A_rows):
                if bin(row & M_win).count("1") & 1:
                    y_star ^= (1 << i)
            for lr in rank_le_1:
                y_lr = b_vec
                for i, row in enumerate(A_rows):
                    if bin(row & lr).count("1") & 1:
                        y_lr ^= (1 << i)
                assert y_lr != y_star
            tot_gab += 1
    print(f"  [T57.B3c] Gabidulin MRD Difference-Cancellation Solver (A*(LR)+b, d=0..5): {tot_gab}/{tot_gab} brute-force verified")

    # Pullback solver for A*(LR + S) + b at N=4, r=1, s=1 (invertible & rank-1 kernel)
    I4 = (1 << 0) | (1 << 5) | (1 << 10) | (1 << 15)
    assert I4 not in R_4_1_1
    tot_pb = 0
    for mode in ["invertible", "rank1_kernel"]:
        for _ in range(20):
            if mode == "invertible":
                A_rows = []
                while len(A_rows) < 16:
                    cand = rng.randrange(1, 1 << 16)
                    if f2_rank_masks(A_rows + [cand]) > len(A_rows):
                        A_rows.append(cand)
            else:
                u, v = rng.randrange(1, 16), rng.randrange(1, 16)
                Z = sum((v << (4 * r)) for r in range(4) if (u >> r) & 1)
                A_rows = f2_right_kernel_basis([Z], 16)
            b_vec = rng.randrange(1 << len(A_rows))
            y_star = b_vec
            for i, row in enumerate(A_rows):
                if bin(row & I4).count("1") & 1:
                    y_star ^= (1 << i)
            for mat in R_4_1_1:
                y_m = b_vec
                for i, row in enumerate(A_rows):
                    if bin(row & mat).count("1") & 1:
                        y_m ^= (1 << i)
                assert y_m != y_star
            tot_pb += 1
    print(f"  [T57.B3d] White-Box Pullback Solver on A*(LR+S)+b (N=4,r=1,s=1, |R|={len(R_4_1_1)}): {tot_pb}/{tot_pb} verified")

    # T57.B4: Exact equivalence QuadPrinter(m, N) == Projected Rank-1 A * vec(u u^T) + b
    m_u, N_u = 5, 8
    pairs_u, _ = pair_index_table(m_u)
    G_u = [(rng.randrange(1 << len(pairs_u)), rng.randrange(1 << m_u), rng.randrange(2)) for _ in range(N_u)]
    # Encode u = (x_0..x_{m-1}, 1) in F_2^{m+1}; build A_u in F_2^{N_u x (m+1)^2} and b_u
    d_mat = m_u + 1
    A_u = []
    b_u = 0
    for idx, (qm, lm, c) in enumerate(G_u):
        row = 0
        for p_i, (i, j) in enumerate(pairs_u):
            if (qm >> p_i) & 1:
                row |= (1 << (i * d_mat + j))
        for i in range(m_u):
            if (lm >> i) & 1:
                row |= (1 << (i * d_mat + m_u))
        A_u.append(row)
        if c:
            b_u |= (1 << idx)
    for x in range(1 << m_u):
        u = x | (1 << m_u)
        uuT = sum((u << (d_mat * r)) for r in range(d_mat) if (u >> r) & 1)
        y_proj = b_u
        for idx, row in enumerate(A_u):
            if bin(row & uuT).count("1") & 1:
                y_proj ^= (1 << idx)
        assert y_proj == eval_quad_printer(G_u, x, pairs_u)
    print(f"  [T57.B4] Exact QuadPrinter(m={m_u},N={N_u}) == A*vec(u u^T)+b verified on all {1 << m_u}/{1 << m_u} inputs (OK)")


def main():
    t0 = time.perf_counter()
    check_A1_arbitrary_distribution_ceiling()
    check_A2_nonlinear_kernel_ceiling()
    check_A3_poly_rank_weil_alman()
    check_NA_algebraic_falsifications()
    check_B1_peeling_and_sharpness()
    check_B2_subquad_avoid_and_nc03_census()
    check_B3_mixed_rigidity_avoid()
    dt = time.perf_counter() - t0
    print(f"\nALL TRACK 57 VERIFICATION & FALSIFICATION CHECKS PASSED (exit 0, {dt:.2f}s)!")


if __name__ == "__main__":
    main()
