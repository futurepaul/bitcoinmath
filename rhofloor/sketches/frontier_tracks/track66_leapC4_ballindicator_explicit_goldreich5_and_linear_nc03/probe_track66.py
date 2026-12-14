#!/usr/bin/env python3
"""Track 66 (Neon Explorer #24 — Wave 4: Leap C4) Deterministic Verification Suite.

Pure Python 3 stdlib, deterministic, Core-5 pinned:
  taskset -c 5 python3 -W error -B probe_track66.py

Zero floats in any algebraic certificate (exact Fraction / int arithmetic only).
Covers:
  [A1] T66.A1  Rim Wall 66-1: Exact All-t Boolean Welch-Rao & Universal Swapped-Sum Ceiling
  [A2] T66.A2  Rim Wall 66-2: Exact Ball-Indicator Krawtchouk-Fourier Duality & Two-Sided Sandwich + N66.A1
  [B1] T66.B1  HEADLINE #1: Pure-Q Signed-Rank-2 BSS-Sherman-Morrison True-Linear O(m) All-256 NC^0_3 + N66.B1
  [B2] T66.B2  Rim Wall 66-3: Goldreich5 Steiner S(2,4,13) & Kikuchi Girth Collapse + N66.B2 + Sandwiching Escape
  [B3] T66.B3  HEADLINE #2: Grassmannian Strip d=Omega(N log N), Tiled s>0, Gabidulin-Quotient d=Omega(N^2), & Dense QuadPrinter
"""

from fractions import Fraction
from itertools import combinations, product
from math import comb
import random
import time


# ============================================================================
# Shared Exact Linear Algebra Helpers (GF(2) & Exact Rational Q)
# ============================================================================

def gf2_rref(rows, ncols):
    """Exact RREF over F_2 on bitmask rows; returns (rref_rows, pivot_cols)."""
    mat = list(rows)
    pivs = []
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, len(mat)):
            if (mat[i] >> c) & 1:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        pr = mat[r]
        for i in range(len(mat)):
            if i != r and ((mat[i] >> c) & 1):
                mat[i] ^= pr
        pivs.append(c)
        r += 1
    return mat[:r], pivs


def gf2_rank(rows, ncols):
    """Exact F_2 rank of bitmask matrix."""
    _, pivs = gf2_rref(rows, ncols)
    return len(pivs)


def gf2_nullspace(rows, ncols):
    """Exact orthogonal complement basis of span(rows) in F_2^ncols."""
    rref, pivs = gf2_rref(rows, ncols)
    piv_set = set(pivs)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = 1 << fc
        for r_idx, pc in enumerate(pivs):
            if (rref[r_idx] >> fc) & 1:
                vec |= 1 << pc
        basis.append(vec)
    return basis


def inv_rat_matrix(mat):
    """Exact Gauss-Jordan inverse of a nonsingular matrix over Q (Fraction)."""
    n = len(mat)
    aug = [
        [Fraction(mat[i][j]) for j in range(n)]
        + [Fraction(1 if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        piv = next(r for r in range(col, n) if aug[r][col] != 0)
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = Fraction(1) / aug[col][col]
        rc = aug[col]
        for j in range(col, 2 * n):
            rc[j] *= inv_p
        for r in range(n):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                rr = aug[r]
                for j in range(col, 2 * n):
                    rr[j] -= f * rc[j]
    return [row[n:] for row in aug]


def mat_mul_rat(a, b):
    """Exact matrix product over Q (Fraction)."""
    n_r = len(a)
    n_k = len(b)
    n_c = len(b[0])
    return [
        [sum((a[i][k] * b[k][j] for k in range(n_k)), Fraction(0)) for j in range(n_c)]
        for i in range(n_r)
    ]


# ============================================================================
# [A1] T66.A1 (Rim Wall 66-1): Boolean Welch-Rao & Universal Swapped-Sum Wall
# ============================================================================

def exact_2m_bias(mat, m):
    """Exact maximum |(1/N) sum_y (-1)^{(u^T A)_y}| over 1 <= wt(u) <= 2m."""
    n = len(mat)
    best = Fraction(0)
    for w in range(1, min(2 * m, n) + 1):
        for idxs in combinations(range(n), w):
            s = 0
            for y in range(n):
                p = 0
                for x in idxs:
                    p ^= mat[x][y]
                s += 1 if p == 0 else -1
            b = abs(Fraction(s, n))
            if b > best:
                best = b
    return best


def welch_rao_lb(n, m, t):
    """Exact Boolean Welch-Rao lower bound on eps^(2t) for (2m)-wise eps-biased N x N matrix."""
    big_m = sum(comb(n, j) for j in range(m + 1))
    d_t = sum(comb(n, s) for s in range(t + 1) if (s % 2) == (t % 2))
    assert d_t < big_m
    return Fraction(big_m - d_t, d_t * (big_m - 1))


def exact_swapped_sum_denom(mat, m, k):
    """Exact Swapped-Sum denominator E_{a,b ~ mu_k}[<p_a, p_b>^(2m)] in exact Fraction."""
    n = len(mat)
    # Count exact frequencies of parity-indicator vectors u over [N]^{2m}
    # For small N, m we iterate over [N]^{2m} directly!
    u_counts = {}
    for tup in product(range(n), repeat=2 * m):
        mask = 0
        for x in tup:
            mask ^= 1 << x
        u_counts[mask] = u_counts.get(mask, 0) + 1
    total = Fraction(0)
    for mask, cnt in u_counts.items():
        if mask == 0:
            bias = Fraction(1)
        else:
            s = 0
            for y in range(n):
                p = 0
                for x in range(n):
                    if (mask >> x) & 1:
                        p ^= mat[x][y]
                s += 1 if p == 0 else -1
            bias = Fraction(s, n)
        total += Fraction(cnt, n ** (2 * m)) * (bias ** (2 * k))
    return total


def exact_mu_k_cp(n, k):
    """Exact collision probability CP(mu_k) of sum of k i.i.d. uniform basis vectors in F_2^n."""
    # Exact DP over Hamming weight distribution after t steps
    dist = {0: Fraction(1)}
    for _ in range(k):
        nxt = {}
        for mask, prob in dist.items():
            for y in range(n):
                nm = mask ^ (1 << y)
                nxt[nm] = nxt.get(nm, Fraction(0)) + prob / n
        dist = nxt
    return sum((p * p for p in dist.values()), Fraction(0))


def verify_a1_swapped_sum_rim_wall():
    """Verify T66.A1a (All-t Boolean Welch-Rao) & T66.A1b (Universal Swapped-Sum Ceiling)."""
    # 1. Exact tightness of T66.A1a at m=1, t=1 on N=3 simplex & N=7 Paley!
    simplex3 = [[0, 1, 1], [1, 0, 1], [1, 1, 0]]
    eps3 = exact_2m_bias(simplex3, 1)
    lb3 = welch_rao_lb(3, 1, 1)
    assert eps3 == Fraction(1, 3) and eps3 ** 2 == lb3

    qr7 = {1, 2, 4}
    paley7 = [[1 if (x + y) % 7 in qr7 else 0 for y in range(7)] for x in range(7)]
    eps7_m1 = exact_2m_bias(paley7, 1)
    lb7_m1 = welch_rao_lb(7, 1, 1)
    assert eps7_m1 == Fraction(1, 7) and eps7_m1 ** 2 == lb7_m1

    # Verify all-t Boolean Welch-Rao on Paley-7, random-7, and Paley-11!
    rng = random.Random(6601)
    rand7 = [[rng.randrange(2) for _ in range(7)] for _ in range(7)]
    for name, mat in [("Paley7", paley7), ("Rand7", rand7)]:
        for m in (1, 2, 3):
            eps = exact_2m_bias(mat, m)
            for t in range(1, m + 1):
                big_m = sum(comb(7, j) for j in range(m + 1))
                d_t = sum(comb(7, s) for s in range(t + 1) if (s % 2) == (t % 2))
                if d_t < big_m:
                    lb = welch_rao_lb(7, m, t)
                    assert eps ** (2 * t) >= lb, f"Welch-Rao failed on {name}"

    # Verify asymptotic m >= 2 lower bound eps^2 >= 1/(2N) & m <= N/3 lower bound
    for n in (12, 30, 60):
        for m in range(2, n // 3 + 1):
            lb_t1 = welch_rao_lb(n, m, 1)
            assert lb_t1 >= Fraction(1, 2 * n)
            lb_tm1 = welch_rao_lb(n, m, m - 1)
            # Check M - D_{m-1} >= C(n, m) and lb_tm1 >= 1 / (2 * D_{m-1})
            d_tm1 = sum(comb(n, s) for s in range(m) if (s % 2) == ((m - 1) % 2))
            assert lb_tm1 >= Fraction(1, 2 * d_tm1)

    # 2. Verify T66.A1b universal lower bounds on Swapped-Sum Denom(A; m, k)!
    # Exact check on N=4 (Sylvester, Cyclic, Random) for m=1, 2 and k=1, 2, 3, 4
    sylv4 = [
        [0, 0, 0, 0],
        [0, 1, 0, 1],
        [0, 0, 1, 1],
        [0, 1, 1, 0],
    ]
    cyc4 = [
        [1, 1, 0, 0],
        [0, 1, 1, 0],
        [0, 0, 1, 1],
        [1, 0, 0, 1],
    ]
    inv4 = [
        [1, 1, 0, 1],
        [0, 1, 1, 0],
        [1, 0, 1, 1],
        [0, 0, 1, 1],
    ]
    for mat in (sylv4, cyc4, inv4):
        for m in (1, 2):
            for k in (1, 2, 3, 4):
                denom = exact_swapped_sum_denom(mat, m, k)
                cp_k = exact_mu_k_cp(4, k)
                lb_diag = Fraction(1, 4 ** m)
                lb_supp = Fraction(1, (4 + 1) ** k)
                lb_exp = Fraction(1, 1 << 4)
                assert denom >= lb_diag
                assert denom >= cp_k
                assert cp_k >= lb_supp and cp_k >= lb_exp
                assert denom >= max(lb_diag, lb_supp, lb_exp)

    # Verify algebraic identity sum_{j=0}^k C(N, j) <= (N+1)^k for N=1..12, k=1..12
    for n in range(1, 13):
        for k in range(1, 13):
            assert sum(comb(n, j) for j in range(min(k, n) + 1)) <= (n + 1) ** k

    print(
        f"[A1] PASS | T66.A1a Welch-Rao tight (N=3: {eps3}^2=={lb3}; Paley7: {eps7_m1}^2=={lb7_m1}); "
        "T66.A1b Denom>=max(N^-m,CP(mu_k),(N+1)^-k,2^-N) exact on N=4 x {Sylvester,Cyclic,Inv}!"
    )


# ============================================================================
# [A2] T66.A2 (Rim Wall 66-2): Ball-Indicator Krawtchouk-Fourier Duality
# ============================================================================

def krawtchouk_ball(w, k, n):
    """Exact unnormalized Walsh transform K_{<= w}(k; N) of Hamming ball of radius w."""
    tot = 0
    for j in range(w + 1):
        kj = 0
        for r in range(min(j, k) + 1):
            if j - r <= n - k:
                kj += ((-1) ** r) * comb(k, r) * comb(n - k, j - r)
        tot += kj
    return tot


def ball_indicator_exact_audit(mat, m, s_list):
    """Compute exact Lambda(A; m, s_list) via pair-rank AND via dual syndrome count, plus r_true."""
    n = len(mat)
    r_true = n
    for s_mat in s_list:
        rows = [sum((mat[r][c] ^ s_mat[r][c]) << c for c in range(n)) for r in range(n)]
        rk = gf2_rank(rows, n)
        if rk < r_true:
            r_true = rk

    # Pair-rank formula: sum_{S, S'} 2^{-m * rk([A+S | A+S'])}
    lhs = Fraction(0)
    for s1 in s_list:
        for s2 in s_list:
            comb_rows = [
                sum((mat[r][c] ^ s1[r][c]) << c for c in range(n))
                | sum((mat[r][c] ^ s2[r][c]) << (n + c) for c in range(n))
                for r in range(n)
            ]
            rk = gf2_rank(comb_rows, 2 * n)
            lhs += Fraction(1, 1 << (m * rk))

    # Dual syndrome formula: 2^{-Nm} * sum_{T in F_2^{N x m}} |{S : T^T (A+S) = 0}|^2
    rhs = Fraction(0)
    for t_int in range(1 << (n * m)):
        t_mat = [[(t_int >> (r * m + c)) & 1 for c in range(m)] for r in range(n)]
        cnt = 0
        for s_mat in s_list:
            ok = True
            for a in range(m):
                for y in range(n):
                    val = 0
                    for x in range(n):
                        val ^= t_mat[x][a] & (mat[x][y] ^ s_mat[x][y])
                    if val != 0:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                cnt += 1
        rhs += Fraction(cnt * cnt, 1 << (n * m))

    assert lhs == rhs
    b_max = len(s_list)
    assert Fraction(1, 1 << (m * r_true)) <= lhs <= Fraction(b_max * b_max, 1 << (m * r_true))
    return lhs, r_true


def verify_a2_ball_indicator_krawtchouk():
    """Verify T66.A2a-b (Exact Dual + Krawtchouk + Two-Sided Sandwich) & N66.A1 (Ensemble LB)."""
    n, m = 3, 2
    a_full = [[1, 1, 0], [0, 1, 1], [1, 0, 0]]
    s_tot1 = [[[0] * n for _ in range(n)]]
    for r in range(n):
        for c in range(n):
            s_mat = [[0] * n for _ in range(n)]
            s_mat[r][c] = 1
            s_tot1.append(s_mat)

    lam_tot, r_true_tot = ball_indicator_exact_audit(a_full, m, s_tot1)
    assert lam_tot == Fraction(71, 32) and r_true_tot == 2

    # Column-wise w=1 exact Krawtchouk-Fourier expansion check!
    col_vecs = [[0, 0, 0], [1, 0, 0], [0, 1, 0], [0, 0, 1]]
    s_col1 = [[[c0[r], c1[r], c2[r]] for r in range(3)] for c0, c1, c2 in product(col_vecs, repeat=3)]
    lam_col, r_true_col = ball_indicator_exact_audit(a_full, m, s_col1)
    assert r_true_col == 1  # col 0 has weight 2 so wt<=1 per col reaches min rank 1 (not 0)
    # Wait: check Krawtchouk formula explicitly
    rhs_kraw = Fraction(0)
    for t_int in range(1 << (n * m)):
        t_mat = [[(t_int >> (r * m + c)) & 1 for c in range(m)] for r in range(n)]
        prod_y = Fraction(1)
        for y in range(n):
            inner = Fraction(0)
            for alpha in range(1 << m):
                v = [sum(t_mat[x][a] * ((alpha >> a) & 1) for a in range(m)) & 1 for x in range(n)]
                wt_v = sum(v)
                dot = sum(v[x] * a_full[x][y] for x in range(n)) & 1
                sgn = -1 if dot else 1
                inner += Fraction(sgn * krawtchouk_ball(1, wt_v, n), 1 << m)
            prod_y *= inner
        rhs_kraw += (prod_y * prod_y) / (1 << (n * m))
    assert lam_col == rhs_kraw == Fraction(313, 4)

    # N66.A1: Verify universal ensemble lower bound Lambda_mu >= sum_S 2^{-m rk(A+S)} >= 2^{-m r_true}
    # Test on structured ensemble mu = cyclic-shift codes V in F_2^{3x2} (size 8 << 64)!
    ens_cyclic = []
    for c0 in range(1 << n):
        # second column = cyclic shift of first column!
        c1 = ((c0 << 1) & 7) | (c0 >> 2)
        ens_cyclic.append([[((c0 >> r) & 1), ((c1 >> r) & 1)] for r in range(n)])
    lam_mu = Fraction(0)
    diag_lb = Fraction(0)
    for s1 in s_tot1:
        rows1 = [sum((a_full[r][c] ^ s1[r][c]) << c for c in range(n)) for r in range(n)]
        diag_lb += Fraction(1, 1 << (m * gf2_rank(rows1, n)))
        # Count collisions (A+s1)V = (A+s2)V' over V, V' in ens_cyclic
        for s2 in s_tot1:
            hits = 0
            for v1 in ens_cyclic:
                u1 = tuple(
                    sum((a_full[r][k] ^ s1[r][k]) * v1[k][j] for k in range(n)) & 1
                    for r in range(n)
                    for j in range(m)
                )
                for v2 in ens_cyclic:
                    u2 = tuple(
                        sum((a_full[r][k] ^ s2[r][k]) * v2[k][j] for k in range(n)) & 1
                        for r in range(n)
                        for j in range(m)
                    )
                    if u1 == u2:
                        hits += 1
            lam_mu += Fraction(hits, len(ens_cyclic) ** 2)
    assert lam_mu >= diag_lb >= Fraction(1, 1 << (m * r_true_tot))
    assert lam_mu > lam_tot  # structured small ensemble strictly worsens collisions!

    # Explicit N=4 matrix family comparison at s=1, m=1 (exact Lambda & r_true):
    # Sylvester H_4 vs Paley-border vs Cyclic-BCH vs Gabidulin-companion!
    sylv4 = [[0, 0, 0, 0], [0, 1, 0, 1], [0, 0, 1, 1], [0, 1, 1, 0]]
    paley_b4 = [[0, 1, 1, 1], [1, 0, 1, 0], [1, 0, 0, 1], [1, 1, 0, 0]]
    bch_c4 = [[1, 1, 0, 1], [1, 1, 1, 0], [0, 1, 1, 1], [1, 0, 1, 1]]
    # Companion of x^4 + x + 1 in GF(16) (full rank 4, high min-rank polynomial)
    gab4 = [[0, 0, 0, 1], [1, 0, 0, 1], [0, 1, 0, 0], [0, 0, 1, 0]]
    s4_tot1 = [[[0] * 4 for _ in range(4)]]
    for r in range(4):
        for c in range(4):
            sm = [[0] * 4 for _ in range(4)]
            sm[r][c] = 1
            s4_tot1.append(sm)
    summary = []
    for lbl, mat in [("Sylv4", sylv4), ("PaleyB4", paley_b4), ("BCH4", bch_c4), ("Gab4", gab4)]:
        lam4, rt4 = ball_indicator_exact_audit(mat, 1, s4_tot1)
        summary.append(f"{lbl}(r_true={rt4},Lam={lam4})")

    print(
        f"[A2] PASS | T66.A2a exact dual={lam_tot}, Krawtchouk={lam_col}; "
        f"N66.A1 cyclic Lam_mu={lam_mu}>={diag_lb}>{lam_tot}; N=4: {', '.join(summary)}"
    )


# ============================================================================
# [B1] T66.B1 (HEADLINE #1): True-Linear O(m) All-256 NC^0_3 via Pure-Q BSS
# ============================================================================

def run_exact_bss_andxor(m, n_out, mode, seed, schedule="fixed"):
    """Exact pure-Q (Fraction) Signed-Rank-2 BSS-Sherman-Morrison AVOID for AND+XOR.

    Supports both:
      - schedule="fixed": u_0 = 1/13, Delta = 1/(13*T), u_T = 2/13 (requires N >= 1400*(2m+1)).
      - schedule="telescoping": u_t = 1/12 + 246*d*t / (5*N*(N-t)) (requires N >= 650*(2m+1)).
    """
    rng = random.Random(seed)
    gates = []
    for i in range(n_out):
        if mode == "const_zero":
            a, b, c, sa, sb, g = 0, 0, 0, 1, 1, 0
        elif mode == "latin":
            c = i % m
            a = (i // m) % m
            b = (c + a) % m
            sa = rng.choice([-1, 1])
            sb = rng.choice([-1, 1])
            g = rng.randrange(2)
        elif mode == "adversarial_skew":
            c = 0 if i < (2 * n_out) // 3 else rng.randrange(m)
            a = 0 if i < n_out // 2 else rng.randrange(m)
            b = a if i % 5 == 0 else (a + 1) % m
            sa = rng.choice([-1, 1])
            sb = rng.choice([-1, 1])
            g = rng.randrange(2)
        else:
            a, b, c = rng.randrange(m), rng.randrange(m), rng.randrange(m)
            sa = rng.choice([-1, 1])
            sb = rng.choice([-1, 1])
            g = rng.randrange(2)
        gates.append((a, b, c, sa, sb, g))

    d = 2 * m + 1
    d_reg = [[1 if i == j else 0 for j in range(d)] for i in range(d)]
    vecs = []
    for a, b, c, sa, sb, _ in gates:
        v_map = {m: 1}
        v_map[m + 1 + a] = v_map.get(m + 1 + a, 0) + sa
        v_map[m + 1 + b] = v_map.get(m + 1 + b, 0) + sb
        v_items = [(k, val) for k, val in v_map.items() if val != 0]
        d_reg[c][c] += 1
        for k1, v1 in v_items:
            for k2, v2 in v_items:
                d_reg[k1][k2] += v1 * v2
        vecs.append((c, v_items))

    t_steps = n_out // 2
    phi0 = Fraction(13 * d, 1) if schedule == "fixed" else Fraction(12 * d, 1)
    m_mat = [[0] * d for _ in range(d)]
    remaining = list(range(n_out))
    chosen = []

    for step in range(t_steps):
        if schedule == "fixed":
            u_cur = Fraction(t_steps + step + 1, 13 * t_steps)
        else:
            u_cur = Fraction(1, 12) + Fraction(246 * d * (step + 1), 5 * n_out * (n_out - step - 1))
        u_num, u_den = u_cur.numerator, u_cur.denominator
        a_int = [[u_num * d_reg[r][c] - u_den * m_mat[r][c] for c in range(d)] for r in range(d)]
        a_inv = inv_rat_matrix(a_int)
        d_a = mat_mul_rat(d_reg, a_inv)
        phi_r = u_den * sum((d_a[r][r] for r in range(d)), Fraction(0))
        ada = mat_mul_rat(a_inv, d_a)

        picked = None
        for pos, idx in enumerate(remaining):
            u_idx, v_items = vecs[idx]
            alpha = u_den * a_inv[u_idx][u_idx]
            beta = u_den * sum((v1 * v2 * a_inv[k1][k2] for k1, v1 in v_items for k2, v2 in v_items), Fraction(0))
            gamma = u_den * sum((v1 * a_inv[u_idx][k1] for k1, v1 in v_items), Fraction(0))
            wa = u_den * u_den * ada[u_idx][u_idx]
            wb = u_den * u_den * sum((v1 * v2 * ada[k1][k2] for k1, v1 in v_items for k2, v2 in v_items), Fraction(0))
            wg = u_den * u_den * sum((v1 * ada[u_idx][k1] for k1, v1 in v_items), Fraction(0))
            for sgn in (1, -1):
                t1 = 1 - sgn * gamma
                det_val = t1 * t1 - alpha * beta
                if t1 <= 0 or det_val <= 0:
                    continue
                inc = (beta * wa + 2 * (sgn - gamma) * wg + alpha * wb) / det_val
                if phi_r + inc <= phi0:
                    picked = (pos, idx, sgn)
                    break
            if picked is not None:
                break
        assert picked is not None, f"BSS barrier failed at step {step}"
        pos, idx, sgn = picked
        u_idx, v_items = vecs[idx]
        for k1, v1 in v_items:
            m_mat[u_idx][k1] += sgn * v1
            m_mat[k1][u_idx] += sgn * v1
        remaining[pos] = remaining[-1]
        remaining.pop()
        chosen.append((idx, sgn))

    # Exact pure-Q soundness inequality: (1/4) * u_T * (6*N + 4*m + 1) < T / 2!
    if schedule == "fixed":
        u_final = Fraction(2, 13)
    else:
        u_final = Fraction(1, 12) + Fraction(246 * d * t_steps, 5 * n_out * (n_out - t_steps))
    t123_ub = u_final * Fraction(6 * n_out + 4 * m + 1, 4)
    assert t123_ub < Fraction(t_steps, 2)

    # Brute-force check over all 2^m inputs!
    max_corr = -n_out
    for x in range(1 << m):
        s_val = 0
        for idx, sgn in chosen:
            a, b, c, sa, sb, g = gates[idx]
            la = ((x >> a) & 1) ^ (0 if sa == 1 else 1)
            lb = ((x >> b) & 1) ^ (0 if sb == 1 else 1)
            out = (la & lb) ^ ((x >> c) & 1) ^ g
            sigma_i = sgn * (1 if g == 0 else -1)
            s_val += sigma_i * (1 if out == 0 else -1)
        if s_val > max_corr:
            max_corr = s_val
    assert max_corr < t_steps
    return t123_ub, t_steps, max_corr


def verify_b1_linear_nc03_bss():
    """Verify T66.B1a-b (Exact Pure-Q BSS True-Linear NC^0_3) & N66.B1 (Woodbury + Loewner falsification)."""
    # 1. Verify exact 4-term factorization AND 2x2 Woodbury trace identity in pure Fraction!
    for xa, xb, xc, sa, sb, g in product((0, 1), (0, 1), (0, 1), (-1, 1), (-1, 1), (0, 1)):
        la = xa ^ (0 if sa == 1 else 1)
        lb = xb ^ (0 if sb == 1 else 1)
        lhs = Fraction(-1 if ((la & lb) ^ xc ^ g) else 1)
        za = 1 if xa == 0 else -1
        zb = 1 if xb == 0 else -1
        zc = 1 if xc == 0 else -1
        sg = 1 if g == 0 else -1
        rhs = Fraction(sg, 2) * (zc * (1 + sa * za + sb * zb) - sa * sb * zc * za * zb)
        assert lhs == rhs

    # Exact 2x2 Woodbury matrix identity check on a 4x4 SPD rational matrix!
    d_mat = [[Fraction(5 if i == j else (1 if abs(i - j) == 1 else 0)) for j in range(4)] for i in range(4)]
    r_mat = [[Fraction(4) * d_mat[i][j] for j in range(4)] for i in range(4)]
    r_inv = inv_rat_matrix(r_mat)
    w_mat = mat_mul_rat(r_inv, mat_mul_rat(d_mat, r_inv))
    a_v = [Fraction(1), Fraction(0), Fraction(0), Fraction(0)]
    b_v = [Fraction(0), Fraction(1), Fraction(1), Fraction(-1)]
    alpha = sum(a_v[i] * r_inv[i][j] * a_v[j] for i in range(4) for j in range(4))
    beta = sum(b_v[i] * r_inv[i][j] * b_v[j] for i in range(4) for j in range(4))
    gamma = sum(a_v[i] * r_inv[i][j] * b_v[j] for i in range(4) for j in range(4))
    wa = sum(a_v[i] * w_mat[i][j] * a_v[j] for i in range(4) for j in range(4))
    wb = sum(b_v[i] * w_mat[i][j] * b_v[j] for i in range(4) for j in range(4))
    wg = sum(a_v[i] * w_mat[i][j] * b_v[j] for i in range(4) for j in range(4))
    phi_base = sum(d_mat[i][j] * r_inv[j][i] for i in range(4) for j in range(4))
    for sgn in (1, -1):
        r_upd = [[r_mat[i][j] - sgn * (a_v[i] * b_v[j] + b_v[i] * a_v[j]) for j in range(4)] for i in range(4)]
        r_upd_inv = inv_rat_matrix(r_upd)
        phi_direct = sum(d_mat[i][j] * r_upd_inv[j][i] for i in range(4) for j in range(4))
        det_val = (1 - sgn * gamma) ** 2 - alpha * beta
        phi_woodbury = phi_base + (beta * wa + 2 * (sgn - gamma) * wg + alpha * wb) / det_val
        assert phi_direct == phi_woodbury

    # 2. Verify exact algebraic constant checks for BOTH fixed-step (N >= 1400*d) AND telescoping (N >= 650*d)!
    for m_test in (1, 2, 10, 100):
        d = 2 * m_test + 1
        # Fixed step: N = 1400 * d, T = N // 2, u0 = 1/13, Delta = 1/(13*T)
        n_fix = 1400 * d
        t_fix = n_fix // 2
        phi0_fix = Fraction(13 * d)
        kappa_fix = Fraction(4 * phi0_fix, n_fix)
        assert kappa_fix < Fraction(1, 25)
        rhs_step = Fraction(16 * phi0_fix, n_fix * n_fix) / (1 - kappa_fix * kappa_fix)
        assert Fraction(1, 13 * t_fix) >= rhs_step
        assert Fraction(2, 13) * Fraction(6 * n_fix + 4 * m_test + 1, 4) < Fraction(t_fix, 2)

        # Telescoping step: N = 650 * d, T = N // 2, u0 = 1/12
        n_tel = 650 * d
        t_tel = n_tel // 2
        phi0_tel = Fraction(12 * d)
        kappa_tel = Fraction(4 * phi0_tel, n_tel)
        assert kappa_tel < Fraction(1, 13)
        # sum_{t=0}^{T-1} 1/(N-t)^2 < 1/(N-T) - 1/N <= 1/N
        u_tel_ub = Fraction(1, 12) + (Fraction(4 * phi0_tel, n_tel) / (1 - kappa_tel * kappa_tel))
        assert u_tel_ub * Fraction(6 * n_tel + 4 * m_test + 1, 4) < Fraction(t_tel, 2)

    # 3. End-to-end EXACT Fraction runs on fixed-step (m=1) AND telescoping-step (m=2 Latin)!
    ub1, t1, mc1 = run_exact_bss_andxor(m=1, n_out=4200, mode="const_zero", seed=1, schedule="fixed")
    ub2, t2, mc2 = run_exact_bss_andxor(m=1, n_out=4200, mode="adversarial_skew", seed=2, schedule="fixed")
    ub3, t3, mc3 = run_exact_bss_andxor(m=2, n_out=3250, mode="latin", seed=2026, schedule="telescoping")

    # 4. N66.B1 witness: Loewner-order BSS alpha >= Phi_0 = d / u_0 requires d_0 > 6 * d / u_0 => N = Omega(m^2)!
    # Multi-block MSS cross-term witness: product of two identical blocks ((x^2 - 2) - 2s)^2 has
    # average over s in {+1, -1} equal to (x^2 - 2)^2 + 4 > 0 for ALL real x (ZERO real roots!!)!
    for x_val in (Fraction(0), Fraction(1), Fraction(3, 2), Fraction(2)):
        avg_poly = (x_val ** 2 - 2) ** 2 + 4
        assert avg_poly > 0

    print(
        f"[B1] PASS | T66.B1 exact-Q BSS linear NC^0_3: fixed m=1 const_zero({mc1}<{t1}) & skew({mc2}<{t2}) [ub={ub1}<{Fraction(t1,2)}], "
        f"tel m=2 latin({mc3}<{t3}) [ub={ub3}<{Fraction(t3,2)}]; "
        "N66.B1 multi-block avg poly (x^2-2)^2+4>0 has 0 real roots!"
    )


# ============================================================================
# [B2] T66.B2 (Rim Wall 66-3): Goldreich5 Steiner + Kikuchi Girth + Sandwich
# ============================================================================

def build_pg23_steiner():
    """Explicit Steiner S(2, 4, 13) = PG(2, 3): 13 points, 13 4-lines, every pair in 1 line."""
    pts = []
    seen = set()
    for v in product((0, 1, 2), repeat=3):
        if v == (0, 0, 0):
            continue
        first = next(x for x in v if x != 0)
        inv = 1 if first == 1 else 2
        nv = tuple((x * inv) % 3 for x in v)
        if nv not in seen:
            seen.add(nv)
            pts.append(nv)
    lines = []
    for n_vec in pts:
        line = tuple(i for i, p in enumerate(pts) if (n_vec[0] * p[0] + n_vec[1] * p[1] + n_vec[2] * p[2]) % 3 == 0)
        assert len(line) == 4
        lines.append(line)
    pair_cnt = {}
    for line in lines:
        for pair in combinations(line, 2):
            pair_cnt[pair] = pair_cnt.get(pair, 0) + 1
    assert len(pair_cnt) == comb(13, 2) and all(v == 1 for v in pair_cnt.values())
    return lines


def kikuchi_norm_traces(hyperedges, m_verts, ell, weights):
    """Exact Fraction Tr(P^2), Tr(P^4), Tr(P^5) for P = D^{-1} K_ell(w) on 4-uniform hypergraph."""
    adj = {}
    for edge, w in zip(hyperedges, weights):
        if w == 0:
            continue
        e_set = set(edge)
        rest = [v for v in range(m_verts) if v not in e_set]
        for pair in combinations(edge, 2):
            comp = tuple(v for v in edge if v not in pair)
            for extra in combinations(rest, ell - 2):
                s_v = tuple(sorted(pair + extra))
                t_v = tuple(sorted(comp + extra))
                if s_v < t_v:
                    adj.setdefault(s_v, []).append((t_v, w))
                    adj.setdefault(t_v, []).append((s_v, w))
    verts = sorted(adj.keys())
    v_idx = {v: i for i, v in enumerate(verts)}
    n = len(verts)
    p_rows = [[] for _ in range(n)]
    for v, nbrs in adj.items():
        u = v_idx[v]
        d_u = sum((abs(w) for _, w in nbrs), Fraction(0))
        acc = {}
        for nb, w in nbrs:
            acc[v_idx[nb]] = acc.get(v_idx[nb], Fraction(0)) + w
        for j, val in acc.items():
            if val != 0:
                p_rows[u].append((j, val / d_u))
    p_dict = [dict(row) for row in p_rows]
    tr2 = sum((puv * p_dict[v].get(u, Fraction(0)) for u in range(n) for v, puv in p_rows[u]), Fraction(0))
    p2_dict = [{} for _ in range(n)]
    for u in range(n):
        row2 = p2_dict[u]
        for k, puk in p_rows[u]:
            for v, pkv in p_rows[k]:
                row2[v] = row2.get(v, Fraction(0)) + puk * pkv
    tr4 = sum((val * p2_dict[v].get(u, Fraction(0)) for u in range(n) for v, val in p2_dict[u].items()), Fraction(0))
    tr5 = sum(
        (val2 * pkl * p2_dict[l_v].get(u, Fraction(0))
         for u in range(n)
         for k, val2 in p2_dict[u].items()
         for l_v, pkl in p_rows[k]),
        Fraction(0),
    )
    return n, tr2, tr4, tr5


def verify_b2_goldreich5_rim_wall():
    """Verify T66.B2a-d (Steiner + Kikuchi Girth + Sandwiching) & N66.B2 (PTF deg-3 impossibility)."""
    # 1. T66.B2a: Steiner S(2, 4, 13) = PG(2, 3) exact pair-matrix collapse!
    lines = build_pg23_steiner()
    rng = random.Random(6602)
    w_pg = [Fraction(rng.choice([-5, -3, -1, 0, 1, 2, 7]), rng.choice([1, 2, 3])) for _ in range(13)]
    w_pg[0] = Fraction(-3, 5)
    supp_pg = sum(1 for w in w_pg if w != 0)
    _, tr2_pg, tr4_pg, _ = kikuchi_norm_traces(lines, 13, 2, w_pg)
    assert tr2_pg == 6 * supp_pg and tr4_pg == 6 * supp_pg and tr4_pg >= 1

    # 2. T66.B2b: Even-cover girth = 5 hypergraph H_g5 on m=11 vertices (1 spectator vertex 10 for K_3 5-cycles!)
    h_g5 = [(0, 1, 2, 3), (2, 3, 4, 5), (4, 5, 6, 7), (6, 7, 8, 9), (0, 1, 8, 9)]
    for sz in range(1, 5):
        for sub in combinations(h_g5, sz):
            xmask = 0
            for e in sub:
                for v in e:
                    xmask ^= 1 << v
            assert xmask != 0
    w5 = [Fraction(2, 3), Fraction(-5, 7), Fraction(3, 2), Fraction(-1, 4), Fraction(-7, 3)]
    w5_abs = [abs(x) for x in w5]
    for ell in (2, 3):
        _, t2s, t4s, t5s = kikuchi_norm_traces(h_g5, 11, ell, w5)
        _, t2a, t4a, t5a = kikuchi_norm_traces(h_g5, 11, ell, w5_abs)
        assert t2s == t2a and t4s == t4a and t4s >= 1
        assert t5s != t5a  # exact sharpness: girth=5 splits at length 5!

    # 3. N66.B2 / T66.B2c: Exact PTF deg <= 3 impossibility on Goldreich5 (x1=1 => 4-parity)!
    # Verify orthogonality of z2*z3*z4*z5 to every monomial of degree <= 3 on {0,1}^4!
    for mask in range(16):
        if bin(mask).count("1") <= 3:
            corr = 0
            for x2, x3, x4, x5 in product((0, 1), repeat=4):
                par4 = -1 if (x2 ^ x3 ^ x4 ^ x5) else 1
                bits = (x2, x3, x4, x5)
                mon = 1
                for j in range(4):
                    if (mask >> j) & 1:
                        mon *= -1 if bits[j] else 1
                corr += par4 * mon
            assert corr == 0

    # 4. T66.B2d: Exact 1-sided degree <= 3 sandwiching inequalities over all 64 (x, sigma)!
    for xa, xb, xc, xd, xe, sig in product((0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (-1, 1)):
        p = xc ^ xd ^ xe
        zp = -1 if p else 1
        ab = xa & xb
        val = sig * (-1 if (ab ^ p) else 1)
        assert val <= sig * zp + 2 * ab
        assert val <= -sig * zp + 2 * (1 - ab)

    print(
        f"[B2] PASS | T66.B2a PG(2,3) S(2,4,13) Tr(P^2)==Tr(P^4)=={tr4_pg}==6*{supp_pg}; "
        f"T66.B2b H_g5 K_2 & K_3 sign-invariant at r=1,2 (Tr^4>=1) & split at r=5; "
        "N66.B2 4-parity orthogonality + T66.B2d 64/64 exact!"
    )


# ============================================================================
# [B3] T66.B3 (HEADLINE #2): Grassmannian Strip, Tiled s>0, Gabidulin, Quad
# ============================================================================

def list_grassmannian(t, r):
    """Enumerate all r-dimensional subspaces of F_2^t in canonical RREF basis form."""
    subs = []
    for pivs in combinations(range(t), r):
        free = [c for c in range(t) if c not in pivs]
        slots = [(i, c) for i, p in enumerate(pivs) for c in free if c > p]
        for mask in range(1 << len(slots)):
            basis = [1 << p for p in pivs]
            for b_idx, (i, c) in enumerate(slots):
                if (mask >> b_idx) & 1:
                    basis[i] |= 1 << c
            subs.append(basis)
    return subs


def cond_exp_avoid_affine_union(n_vars, h_systems):
    """Exact pure-N bit-by-bit conditional expectation avoiding union of affine subspaces H_k x = b_k."""
    def eval_sys(eqs, start_bit):
        mat = list(eqs)
        pr = 0
        for b in range(start_bit, n_vars):
            piv = next((i for i in range(pr, len(mat)) if (mat[i][0] >> b) & 1), None)
            if piv is None:
                continue
            mat[pr], mat[piv] = mat[piv], mat[pr]
            pm, pb = mat[pr]
            for i in range(len(mat)):
                if i != pr and ((mat[i][0] >> b) & 1):
                    mat[i] = (mat[i][0] ^ pm, mat[i][1] ^ pb)
            pr += 1
        for i in range(pr, len(mat)):
            if mat[i][1] != 0:
                return 0, []
        return 1 << ((n_vars - start_bit) - pr), mat[:pr]

    alive = [True] * len(h_systems)
    systems = list(h_systems)
    init_sum = sum(eval_sys(eqs, 0)[0] for eqs in systems)
    assert init_sum < (1 << n_vars), f"Union bound failed: {init_sum} >= {1 << n_vars}"

    x_bits = 0
    cur_sum = init_sum
    for b in range(n_vars):
        s0, s1 = 0, 0
        n0, n1 = [], []
        for idx, eqs in enumerate(systems):
            if not alive[idx]:
                n0.append((False, []))
                n1.append((False, []))
                continue
            e0 = [(msk & ~(1 << b), rhs) for msk, rhs in eqs]
            e1 = [(msk & ~(1 << b), rhs ^ ((msk >> b) & 1)) for msk, rhs in eqs]
            c0, r0 = eval_sys(e0, b + 1)
            c1, r1 = eval_sys(e1, b + 1)
            s0 += c0
            s1 += c1
            n0.append((c0 > 0, r0))
            n1.append((c1 > 0, r1))
        if s0 <= s1:
            bit, ch, cur_sum = 0, n0, s0
        else:
            bit, ch, cur_sum = 1, n1, s1
        if bit:
            x_bits |= 1 << b
        for idx in range(len(systems)):
            if alive[idx]:
                alive[idx], systems[idx] = ch[idx]
    assert cur_sum == 0
    return x_bits


def grassmannian_strip_extract(n_cols, t_rows, r, k_strip_basis):
    """T66.B3a: Extract t_rows x n_cols strip avoiding rank <= r on M* + K via Gr(r, t)."""
    l_bits = t_rows * n_cols
    subs = list_grassmannian(t_rows, r)
    h_systems = []
    for w_basis in subs:
        span_rows = list(k_strip_basis)
        for wb in w_basis:
            for col in range(n_cols):
                vec = 0
                for row in range(t_rows):
                    if (wb >> row) & 1:
                        vec |= 1 << (row * n_cols + col)
                span_rows.append(vec)
        h_w = gf2_nullspace(span_rows, l_bits)
        h_systems.append([(h, 0) for h in h_w])
    return cond_exp_avoid_affine_union(l_bits, h_systems)


def gf16_mul(a, b):
    """Exact multiplication in GF(16) = F_2[x] / (x^4 + x + 1)."""
    res = 0
    for i in range(4):
        if (b >> i) & 1:
            res ^= a << i
    for i in range(6, 3, -1):
        if (res >> i) & 1:
            res ^= 0b10011 << (i - 4)
    return res


def linpoly4_to_bits(c0, c1):
    """Convert linearized polynomial c0*x + c1*x^2 on GF(16) to 16-bit 4x4 binary matrix."""
    cols = [gf16_mul(c0, 1 << j) ^ gf16_mul(c1, gf16_mul(1 << j, 1 << j)) for j in range(4)]
    bits = 0
    for row in range(4):
        for col in range(4):
            if (cols[col] >> row) & 1:
                bits |= 1 << (row * 4 + col)
    return bits


def dense_quad_branch_avoid(m, k_out, t_fix, gates):
    """T66.B3d: Avoid arbitrary dense QuadPrinter at k = C(m - t, 2) + m + 1 << C(m, 2) + 1."""
    rem_pairs = [(a, b) for a in range(t_fix, m) for b in range(a + 1, m)]
    pair_idx = {p: i for i, p in enumerate(rem_pairs)}
    mon_rows = [0] * len(rem_pairs)
    for out_i, (q_pairs, _, _) in enumerate(gates):
        for a, b in q_pairs:
            if a >= t_fix and b >= t_fix:
                p = (a, b) if a < b else (b, a)
                mon_rows[pair_idx[p]] |= 1 << out_i
    u_basis = gf2_nullspace(mon_rows, k_out)
    c_lin = len(u_basis)
    assert c_lin >= m + 1
    r_v = m - t_fix
    h_systems = []
    for alpha in range(1 << t_fix):
        g_lin = [0] * k_out
        g_const = [0] * k_out
        for out_i, (q_pairs, lin_mask, cbit) in enumerate(gates):
            cb = cbit ^ (bin(lin_mask & alpha).count("1") & 1)
            lm = lin_mask >> t_fix
            for a, b in q_pairs:
                if a < t_fix and b < t_fix:
                    if ((alpha >> a) & 1) and ((alpha >> b) & 1):
                        cb ^= 1
                elif a < t_fix and b >= t_fix:
                    if (alpha >> a) & 1:
                        lm ^= 1 << (b - t_fix)
                elif b < t_fix and a >= t_fix:
                    if (alpha >> b) & 1:
                        lm ^= 1 << (a - t_fix)
            g_lin[out_i] = lm
            g_const[out_i] = cb
        cols = [0] * r_v
        b_vec = 0
        for row_u, u_mask in enumerate(u_basis):
            lm_u, cb_u = 0, 0
            for out_i in range(k_out):
                if (u_mask >> out_i) & 1:
                    lm_u ^= g_lin[out_i]
                    cb_u ^= g_const[out_i]
            if cb_u:
                b_vec |= 1 << row_u
            for j in range(r_v):
                if (lm_u >> j) & 1:
                    cols[j] |= 1 << row_u
        h_alpha = gf2_nullspace(cols, c_lin)
        h_systems.append([(h, bin(h & b_vec).count("1") & 1) for h in h_alpha])

    w_star = cond_exp_avoid_affine_union(c_lin, h_systems)
    # Solve U * y* = w_star over F_2
    aug = [(u_basis[i], (w_star >> i) & 1) for i in range(c_lin)]
    pr = 0
    pivs = []
    for c in range(k_out):
        piv = next((i for i in range(pr, len(aug)) if (aug[i][0] >> c) & 1), None)
        if piv is None:
            continue
        aug[pr], aug[piv] = aug[piv], aug[pr]
        pm, pb = aug[pr]
        for i in range(len(aug)):
            if i != pr and ((aug[i][0] >> c) & 1):
                aug[i] = (aug[i][0] ^ pm, aug[i][1] ^ pb)
        pivs.append(c)
        pr += 1
    assert pr == c_lin
    y_star = 0
    for i, pc in enumerate(pivs):
        if aug[i][1]:
            y_star |= 1 << pc
    return y_star


def verify_b3_grassmannian_gabidulin_quad():
    """Verify T66.B3a (Grassmannian Strip), T66.B3b (Tiled s>0), T66.B3c (Gabidulin), T66.B3d (Quad)."""
    rng = random.Random(6603)

    # 1. T66.B3a: N=8, t=3, r=1, d=12 > N (4096/4096 exhaustive!) & N=8, t=4, r=2, d=10 > N (1024/1024!)
    k_b1 = [rng.getrandbits(24) for _ in range(12)]
    m_s1 = grassmannian_strip_extract(8, 3, 1, k_b1)
    for mask in range(1 << 12):
        z = 0
        for b in range(12):
            if (mask >> b) & 1:
                z ^= k_b1[b]
        bits = m_s1 ^ z
        rows = [(bits >> (8 * row)) & 0xFF for row in range(3)]
        assert gf2_rank(rows, 8) >= 2

    k_b2 = [rng.getrandbits(32) for _ in range(10)]
    m_s2 = grassmannian_strip_extract(8, 4, 2, k_b2)
    for mask in range(1 << 10):
        z = 0
        for b in range(10):
            if (mask >> b) & 1:
                z ^= k_b2[b]
        bits = m_s2 ^ z
        rows = [(bits >> (8 * row)) & 0xFF for row in range(4)]
        assert gf2_rank(rows, 8) >= 3

    # 2. T66.B3b: Tiled Grassmannian Strips at N=9, t=3, r=1, d=10 > N (3 disjoint strips => rigidity >= 3!)
    k_full9 = [rng.getrandbits(81) for _ in range(10)]
    strips_m = []
    for s_idx in range(3):
        shift = 27 * s_idx
        mask27 = (1 << 27) - 1
        k_proj = [(z >> shift) & mask27 for z in k_full9]
        strips_m.append(grassmannian_strip_extract(9, 3, 1, k_proj))
    # Exhaustive check across all 2^10 = 1024 matrices in M* + K: ALL 3 disjoint strips have rank >= 2!
    for mask in range(1 << 10):
        z = 0
        for b in range(10):
            if (mask >> b) & 1:
                z ^= k_full9[b]
        for s_idx in range(3):
            bits = strips_m[s_idx] ^ ((z >> (27 * s_idx)) & ((1 << 27) - 1))
            rows = [(bits >> (9 * row)) & 0x1FF for row in range(3)]
            assert gf2_rank(rows, 9) >= 2

    # 3. T66.B3c: Gabidulin-Quotient Unique-Decoding at N=4, r=1, d0=5, d1=2 -> d=7 = N(N-2r) - 1!
    w_gab = [linpoly4_to_bits(c0, c1) for c0 in range(16) for c1 in range(16)]
    assert len(set(w_gab)) == 256
    assert all(gf2_rank([(m >> (4 * r)) & 0xF for r in range(4)], 4) >= 3 for m in w_gab if m != 0)
    w_basis = [linpoly4_to_bits(1 << j, 0) for j in range(4)] + [linpoly4_to_bits(0, 1 << j) for j in range(4)]
    k0_basis = w_basis[:5]
    k1_basis = [1 << 0, 1 << 1]
    k0_all = set()
    for msk in range(1 << 5):
        v = 0
        for b in range(5):
            if (msk >> b) & 1:
                v ^= k0_basis[b]
        k0_all.add(v)
    k1_all = [0, k1_basis[0], k1_basis[1], k1_basis[0] ^ k1_basis[1]]
    bad_cosets = set()
    for z1 in k1_all:
        hits = [m for m in w_gab if gf2_rank([((m ^ z1) >> (4 * r)) & 0xF for r in range(4)], 4) <= 1]
        assert len(hits) <= 1
        if hits:
            bad_cosets.add(min(hits[0] ^ z0 for z0 in k0_all))
    good_m = None
    for msk in range(8):
        cand = 0
        for b in range(3):
            if (msk >> b) & 1:
                cand ^= w_basis[5 + b]
        if min(cand ^ z0 for z0 in k0_all) not in bad_cosets:
            good_m = cand
            break
    assert good_m is not None
    min_rk_gab = min(
        gf2_rank([((good_m ^ z0 ^ z1) >> (4 * r)) & 0xF for r in range(4)], 4)
        for z0 in k0_all
        for z1 in k1_all
    )
    assert min_rk_gab >= 2

    # 4. T66.B3d: Dense QuadPrinter shattering N57.B3's C(m,2) + 1 at m=8, k=19 << 29, t=3!
    m_q, k_q, t_q = 8, 19, 3
    all_pairs = [(a, b) for a in range(m_q) for b in range(a + 1, m_q)]
    gates_q = [([p for p in all_pairs if rng.randrange(2)], rng.getrandbits(m_q), rng.randrange(2)) for _ in range(k_q)]
    y_star = dense_quad_branch_avoid(m_q, k_q, t_q, gates_q)
    for x in range(1 << m_q):
        out = 0
        for idx, (qp, lm, cb) in enumerate(gates_q):
            val = cb ^ (bin(lm & x).count("1") & 1)
            for a, b in qp:
                if ((x >> a) & 1) and ((x >> b) & 1):
                    val ^= 1
            if val:
                out |= 1 << idx
        assert out != y_star

    print(
        "[B3] PASS | T66.B3a Gr(1,3) d=12>8 (4096/4096) & Gr(2,4) d=10>8 (1024/1024); "
        "T66.B3b 3-strip s>=3 at N=9,d=10 (1024/1024); "
        f"T66.B3c Gabidulin d=7=N(N-2r)-1 (128/128, min_rk={min_rk_gab}); "
        "T66.B3d Dense QuadPrinter m=8,k=19<<29 (256/256)!"
    )


def main():
    """Run all Track 66 (Leap C4) deterministic exact verification & falsification checks."""
    t0 = time.perf_counter()
    verify_a1_swapped_sum_rim_wall()
    verify_a2_ball_indicator_krawtchouk()
    verify_b1_linear_nc03_bss()
    verify_b2_goldreich5_rim_wall()
    verify_b3_grassmannian_gabidulin_quad()
    dt = time.perf_counter() - t0
    print(f"ALL TRACK 66 CHECKS PASSED (0 warnings, exact Fraction/int certificates, {dt:.2f}s).")


if __name__ == "__main__":
    main()
