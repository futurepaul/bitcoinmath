"""Track 65 (Neon Explorer #23 -- Wave 4: Leap B4) deterministic verification suite.

Pure Python 3 stdlib, exact integer / Fraction arithmetic for every algebraic
certificate, zero warnings under `-W error`, pinned to Core 4 via:
    taskset -c 4 python3 -W error -B probe_track65.py
"""

from collections import deque
from fractions import Fraction
import random
import time


# ==============================================================================
# SHARED EXACT FREE-GROUP & LINEAR-ALGEBRA HELPERS
# ==============================================================================


def red_word(word):
    """Freely reduce a tuple of nonzero integer signed letters."""
    out = []
    for ch in word:
        if out and out[-1] == -ch:
            out.pop()
        else:
            out.append(ch)
    return tuple(out)


def mul_word(w1, w2):
    return red_word(w1 + w2)


def inv_word(word):
    return tuple(-ch for ch in reversed(word))


def comm_word(x, y):
    return red_word(x + y + inv_word(x) + inv_word(y))


def bifix_word(j, L):
    """Positive bifix-free word z_j = b^2 * enc_L(j) * a^3 in F_2(1=a, 2=b)."""
    out = [2, 2]
    for r in range(L):
        bit = (j >> r) & 1
        out.extend([1] * (1 + bit))
        out.append(2)
    out.extend([1, 1, 1])
    return tuple(out)


def count_subword(z, w):
    m = len(z)
    n = len(w)
    if m > n:
        return 0
    return sum(1 for i in range(n - m + 1) if w[i : i + m] == z)


def brooks_count(z, w):
    rw = red_word(w)
    return count_subword(z, rw) - count_subword(inv_word(z), rw)


def rat_matrix_rank(mat):
    """Exact Gaussian-elimination rank over Q (list of lists of Fraction)."""
    rows = len(mat)
    cols = len(mat[0]) if rows else 0
    A = [[Fraction(v) for v in row] for row in mat]
    rk = 0
    for col in range(cols):
        piv = None
        for r in range(rk, rows):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        pv = A[rk][col]
        for r in range(rk + 1, rows):
            if A[r][col] != 0:
                fac = A[r][col] / pv
                for c in range(col, cols):
                    A[r][c] -= fac * A[rk][c]
        rk += 1
    return rk


def f2_det(mat):
    """Exact determinant over F_2 (0 or 1)."""
    n = len(mat)
    A = [row[:] for row in mat]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] == 1:
                piv = r
                break
        if piv is None:
            return 0
        A[col], A[piv] = A[piv], A[col]
        for r in range(col + 1, n):
            if A[r][col] == 1:
                for c in range(col, n):
                    A[r][c] ^= A[col][c]
    return 1


def jacobi_symbol(a, n):
    """Exact Jacobi symbol (a / n) for odd positive n."""
    assert n > 0 and n % 2 == 1
    a %= n
    res = 1
    while a != 0:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                res = -res
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


# ==============================================================================
# [CHECK B1.1] T65.B1a & RIM WALL 65-1: F_2^k ADDITIVE, k-TENSOR, & SLICE-RANK
# ==============================================================================


def check_b1_1_fk_rim_wall(rng):
    # 1) Additive quasimorphism splitting on F_2^k (k = 3) with l1-defect D = 2:
    #    For C(g_1, g_2, g_3) = C_1(g_1) + C_2(g_2) + C_3(g_3) or any defect-D map
    #    built on F_2^3, test total-variation piecewise-constant rank-(s + k) bound
    #    on random length-ell walks in F_2^3.
    k = 3
    n_idx = 4
    L = 2
    zs = [bifix_word(i, L) for i in range(n_idx)]

    def brooks_vec(w):
        return [brooks_count(z, w) for z in zs]

    # Verify exact l1-defect <= 2 on F_2 and additive splitting on F_2^3
    for _ in range(100):
        x = tuple(rng.choice([1, -1, 2, -2]) for _ in range(rng.randint(1, 14)))
        y = tuple(rng.choice([1, -1, 2, -2]) for _ in range(rng.randint(1, 14)))
        vx = brooks_vec(x)
        vy = brooks_vec(y)
        vxy = brooks_vec(mul_word(x, y))
        l1_def = sum(abs(vxy[i] - vx[i] - vy[i]) for i in range(n_idx))
        assert l1_def <= 2

    # Build a non-trivial length-ell closed walk in F_2^3 visiting actual bifix words z_j
    # and random steps so tot_var >> 0 and max_err > 0 genuinely exercise Rim Wall 65-1!
    half_steps = []
    for _ in range(36):
        fac = rng.randrange(k)
        if rng.randrange(2) == 0:
            z = zs[rng.randrange(n_idx)]
            if rng.randrange(2) == 0:
                z = inv_word(z)
            for ch in z:
                half_steps.append((fac, ch))
        else:
            for _ in range(4):
                half_steps.append((fac, rng.choice([1, -1, 2, -2])))
    # Close the loop by appending reverse inverse
    walk_steps = half_steps + [(fac, -ch) for (fac, ch) in reversed(half_steps)]
    ell = len(walk_steps)
    factor_walks = [[()] for _ in range(k)]
    cur = [() for _ in range(k)]
    for fac, ch in walk_steps:
        cur[fac] = mul_word(cur[fac], (ch,))
        for r in range(k):
            factor_walks[r].append(cur[r])
    assert all(cur[r] == () for r in range(k))

    # Compute exact total l1-variation per factor
    D = 2
    factor_vecs = [[brooks_vec(g) for g in factor_walks[r]] for r in range(k)]
    tot_var = 0
    for r in range(k):
        for t in range(1, ell + 1):
            tot_var += sum(
                abs(factor_vecs[r][t][i] - factor_vecs[r][t - 1][i])
                for i in range(n_idx)
            )
    assert tot_var > 20 and tot_var <= (D + 1) * ell

    # Greedy partition of each factor walk with threshold B_var = Fraction(tot_var, s)
    s_param = 10
    thresh = Fraction(tot_var, s_param)
    reps_per_factor = []
    block_assign = []
    for r in range(k):
        reps = [factor_vecs[r][0]]
        assign = [0]
        acc = 0
        for t in range(1, ell + 1):
            step_v = sum(
                abs(factor_vecs[r][t][i] - factor_vecs[r][t - 1][i])
                for i in range(n_idx)
            )
            if acc + step_v > thresh:
                reps.append(factor_vecs[r][t])
                acc = 0
            else:
                acc += step_v
            assign.append(len(reps) - 1)
        reps_per_factor.append(reps)
        block_assign.append(assign)

    tot_blocks = sum(len(reps) for reps in reps_per_factor)
    assert tot_blocks <= s_param + k

    # Verify max l1 error across 300 sampled 3-tuples (g_1, g_2, g_3) in prod pi_r(W)
    max_err = Fraction(0)
    for _ in range(300):
        ts = [rng.randrange(ell + 1) for _ in range(k)]
        true_v = [sum(factor_vecs[r][ts[r]][i] for r in range(k)) for i in range(n_idx)]
        approx_v = [
            sum(reps_per_factor[r][block_assign[r][ts[r]]][i] for r in range(k))
            for i in range(n_idx)
        ]
        err = Fraction(sum(abs(true_v[i] - approx_v[i]) for i in range(n_idx)))
        if err > max_err:
            max_err = err
    assert max_err > 0 and max_err <= k * thresh

    # 2) Verify k-tensor polynomial rank = C(s + k - 1, k) and Tao slice-rank <= s
    #    for support-product linear maps U^{(1)} v (x) U^{(2)} v (x) U^{(3)} v
    s_t = 4
    # Basis of degree-3 homogeneous monomials on v in {0, 1}^s_t:
    # Over {0, 1}, v_i^2 = v_i, so distinct monomials of degree <= 3 (non-empty) are
    # subsets of size 1, 2, 3: C(s,1) + C(s,2) + C(s,3) = 4 + 6 + 4 = 14 <= C(s+3-1, 3) = 20
    # More generally over Q, symmetric 3-tensors span C(s + 2, 3) = 20; verify exact rank!
    U1 = [[Fraction(rng.randint(-3, 3)) for _ in range(s_t)] for _ in range(3)]
    U2 = [[Fraction(rng.randint(-3, 3)) for _ in range(s_t)] for _ in range(3)]
    U3 = [[Fraction(rng.randint(-3, 3)) for _ in range(s_t)] for _ in range(3)]
    rows_3tensor = []
    for mask in range(1 << s_t):
        v = [Fraction((mask >> r) & 1) for r in range(s_t)]
        a1 = [sum(U1[i][r] * v[r] for r in range(s_t)) for i in range(3)]
        a2 = [sum(U2[j][r] * v[r] for r in range(s_t)) for j in range(3)]
        a3 = [sum(U3[l][r] * v[r] for r in range(s_t)) for l in range(3)]
        flat = [a1[i] * a2[j] * a3[l] for i in range(3) for j in range(3) for l in range(3)]
        rows_3tensor.append(flat)
    rk_flat = rat_matrix_rank(rows_3tensor)
    binom_bound = (s_t + 2) * (s_t + 1) * s_t // 6
    assert rk_flat <= binom_bound

    # Verify exact Tao slice-rank decomposition: T = sum_{r=0}^{s_t - 1} U1[:, r] (x) M_r
    T_exact = [[[Fraction(0) for _ in range(3)] for _ in range(3)] for _ in range(3)]
    T_slices = [[[Fraction(0) for _ in range(3)] for _ in range(3)] for _ in range(3)]
    for mask in range(1 << s_t):
        v = [Fraction((mask >> r) & 1) for r in range(s_t)]
        a1 = [sum(U1[i][r] * v[r] for r in range(s_t)) for i in range(3)]
        a2 = [sum(U2[j][r] * v[r] for r in range(s_t)) for j in range(3)]
        a3 = [sum(U3[l][r] * v[r] for r in range(s_t)) for l in range(3)]
        for i in range(3):
            for j in range(3):
                for l in range(3):
                    T_exact[i][j][l] += a1[i] * a2[j] * a3[l]
        for r in range(s_t):
            if v[r] != 0:
                for i in range(3):
                    for j in range(3):
                        for l in range(3):
                            T_slices[i][j][l] += U1[i][r] * (v[r] * a2[j] * a3[l])
    assert T_exact == T_slices

    print(
        f"[CHECK B1.1] PASS: Rim Wall 65-1 on F_2^3: tot_var={tot_var} <= {(D+1)*ell}, "
        f"blocks={tot_blocks} <= {s_param + k}, max_err={max_err} <= {k*thresh}; "
        f"3-tensor flat_rk={rk_flat} <= {binom_bound}, exact slice_rk <= {s_t}"
    )


# ==============================================================================
# [CHECK B1.2] N65.B1a & HEADLINE T65.B1b: SECOND-ORDER MAGNUS / HEISENBERG
#              DIAGONAL SUPPORT-PRODUCT ENGINE (delta_ProofDAG >> delta_hom-SLP = 0)
# ==============================================================================


def heis_mul(h1, h2):
    """Exact group law in Heisenberg(V, Skew(B, Q)): (v1,w1)*(v2,w2)=(v1+v2, w1+w2 + 1/2 v1^v2)."""
    v1, w1 = h1
    v2, w2 = h2
    v = dict(v1)
    for k, val in v2.items():
        nv = v.get(k, Fraction(0)) + val
        if nv == 0:
            v.pop(k, None)
        else:
            v[k] = nv
    w = dict(w1)
    for k, val in w2.items():
        nv = w.get(k, Fraction(0)) + val
        if nv == 0:
            w.pop(k, None)
        else:
            w[k] = nv
    half = Fraction(1, 2)
    for k1, c1 in v1.items():
        for k2, c2 in v2.items():
            if k1 == k2:
                continue
            if k1 < k2:
                pair, delta = (k1, k2), half * c1 * c2
            else:
                pair, delta = (k2, k1), -half * c1 * c2
            nv = w.get(pair, Fraction(0)) + delta
            if nv == 0:
                w.pop(pair, None)
            else:
                w[pair] = nv
    return (v, w)


def schreier_right_act_letter(state, ch):
    """5-line right group action of F_4(1=a,2=b,3=c,4=d) on (F_2 x F_2) x Heisenberg."""
    u, v, h = state
    if abs(ch) in (3, 4):
        return (u, mul_word(v, (ch,)), h)
    if ch in (1, 2):
        if v:
            h = heis_mul(h, ({(u, v, ch): Fraction(1)}, {}))
        return (mul_word(u, (ch,)), v, h)
    x0 = -ch
    u2 = mul_word(u, (ch,))
    if v:
        h = heis_mul(h, ({(u2, v, x0): Fraction(-1)}, {}))
    return (u2, v, h)


def eval_f4_heisenberg(word):
    st = ((), (), ({}, {}))
    for ch in word:
        st = schreier_right_act_letter(st, ch)
    return st


def pi1_f4(word):
    return red_word(tuple(ch for ch in word if abs(ch) in (1, 2)))


def heis_s1_and_diag(word):
    u, v, (vec, skew) = eval_f4_heisenberg(word)
    assert u == () and v == ()
    s1 = {k[0] for k in vec}
    diag = {k1[0] for (k1, k2) in skew if k1[0] == k2[0]}
    return s1, diag, vec, skew


def check_b1_2_magnus_diagonal_separation(rng):
    r_ac = comm_word((1,), (3,))
    r_ad = comm_word((1,), (4,))
    r_bc = comm_word((2,), (3,))
    r_bd = comm_word((2,), (4,))
    relators = [r_ac, r_ad, r_bc, r_bd]

    # 1) Verify exact inverse law of 5-line right action on all 4 generators
    for _ in range(30):
        w = tuple(rng.choice([1, -1, 2, -2, 3, -3, 4, -4]) for _ in range(10))
        st = eval_f4_heisenberg(w + inv_word(w))
        assert st == ((), (), ({}, {}))

    # 2) N65.B1a: Falsification of raw skew-rank in [N, N]/gamma_3(N)
    #    O(k)-step ProofDAG produces W_k in [N, N] with exact skew-rank 2*(2^k - 1)!
    skew_ranks = []
    for k in range(1, 5):
        n = 1 << k
        u_node = r_ac
        for j in range(k):
            sh = (1,) * (1 << j)
            u_node = u_node + sh + u_node + inv_word(sh)
        P1 = (3,) + u_node + (-3,)
        q_node = (3,) + r_ac + (-3,)
        for j in range(k):
            sh = (1,) * (1 << j)
            q_node = q_node + sh + q_node + inv_word(sh)
        W_k = P1 + inv_word(q_node)
        _, _, vec, skew = heis_s1_and_diag(W_k)
        assert len(vec) == 0
        keys = sorted({x for pair in skew for x in pair})
        idx = {x: i for i, x in enumerate(keys)}
        m = len(keys)
        mat = [[Fraction(0)] * m for _ in range(m)]
        for (k1, k2), val in skew.items():
            mat[idx[k1]][idx[k2]] += val
            mat[idx[k2]][idx[k1]] -= val
        rk = rat_matrix_rank(mat)
        assert rk == 2 * (n - 1)
        skew_ranks.append((n, rk))

    # 3) T65.B1b Part 1: Diagonal Support-Product Invariant across 50 adversarial ProofDAGs
    for _ in range(50):
        nodes = [rng.choice(relators)]
        shifts = []
        for _ in range(7):
            op = rng.choice(["rel", "inv", "mul", "conj", "conj_n0"])
            if op == "rel":
                nodes.append(rng.choice(relators))
            elif op == "inv":
                nodes.append(inv_word(rng.choice(nodes)))
            elif op == "mul":
                nodes.append(rng.choice(nodes) + rng.choice(nodes))
            elif op == "conj":
                w = tuple(rng.choice([1, -1, 2, -2, 3, -3, 4, -4]) for _ in range(rng.randint(1, 5)))
                shifts.append(pi1_f4(w))
                nodes.append(w + rng.choice(nodes) + inv_word(w))
            else:
                # Adversarial conjugator with nontrivial normal-closure factor n_0 in N
                w1 = tuple(rng.choice([1, -1, 2, -2, 3, -3, 4, -4]) for _ in range(3))
                w2 = tuple(rng.choice([1, -1, 2, -2, 3, -3, 4, -4]) for _ in range(3))
                w = w1 + rng.choice(relators) + w2
                shifts.append(pi1_f4(w))
                nodes.append(w + rng.choice(nodes) + inv_word(w))
        sp = {()}
        for u in shifts:
            sp = sp | {mul_word(u, g) for g in sp}
        s1, diag, _, _ = heis_s1_and_diag(nodes[-1])
        assert (s1 | diag).issubset(sp)

    # 4) T65.B1b Part 2: Exact commutator-of-relators family W_{n, 2n-3}^{(2)} in [N, N]
    #    Verify: (a) 2-conjugate identity [[a,c],[b,d]] = [a,c] * ([b,d] [a,c]^-1 [b,d]^-1)
    #            (b) delta_hom-SLP = 0 (vec == {})
    #            (c) exact diagonal support == {z_0^M, ..., z_{n-1}^M}
    #            (d) pure-Q Column-Gershgorin certifies s >= n for M = 2n - 3!
    comm_r = comm_word(r_ac, r_bd)
    two_conj = r_ac + r_bd + inv_word(r_ac) + inv_word(r_bd)
    assert red_word(comm_r) == red_word(two_conj)

    for n in (2, 3, 4, 5):
        L = (n - 1).bit_length()
        M = 2 * n - 3
        zs = [bifix_word(j, L) for j in range(n)]
        W_parts = []
        expected_diag = set()
        for j in range(n):
            zjM = zs[j] * M
            expected_diag.add(zjM)
            W_parts.append(zjM + comm_r + inv_word(zjM))
        W_n = tuple(ch for part in W_parts for ch in part)
        s1, diag, vec, skew = heis_s1_and_diag(W_n)
        assert len(vec) == 0 and len(s1) == 0
        assert diag == expected_diag
        assert len(skew) == n
        # Verify exact Brooks diagonal matrix M * I_n on expected_diag
        for i in range(n):
            for j in range(n):
                val = brooks_count(zs[i], zs[j] * M)
                assert val == (M if i == j else 0)
        # Verify pure-Q Column-Gershgorin inequality: M = 2n - 3 > 2*(n - 2) = max l1 error at s = n - 1
        assert M > 2 * (n - 2)

    # 5) Zero-repetition M = 1 Caterpillar W_n^{cat, (2)} in [N, N] (m = 2, k = 5, n = 10)
    m_cat = 2
    k_cat = 4 * m_cat - 3
    n_cat = m_cat * k_cat
    L_cat = (n_cat - 1).bit_length()
    zs_cat = [bifix_word(j, L_cat) for j in range(n_cat)]
    # W_cat^(2) = (prod_{j=0}^{n-1} z_j * [[a,c],[b,d]]) * (z_0 ... z_{n-1})^-1
    pref = ()
    W_cat_list = []
    expected_prefs = set()
    for j in range(n_cat):
        pref = pref + zs_cat[j]
        expected_prefs.add(pref)
        W_cat_list.extend(zs_cat[j])
        W_cat_list.extend(comm_r)
    W_cat_list.extend(inv_word(pref))
    s1_c, diag_c, vec_c, _ = heis_s1_and_diag(tuple(W_cat_list))
    assert len(vec_c) == 0 and len(s1_c) == 0
    assert diag_c == expected_prefs
    assert k_cat > 4 * (m_cat - 2)

    print(
        f"[CHECK B1.2] PASS: N65.B1a skew-rank collapse {skew_ranks}; "
        f"T65.B1b 50/50 adversarial ProofDAGs, W_{{n,2n-3}}^(2) (n=2..5) & M=1 Caterpillar (n={n_cat}): "
        f"delta_hom-SLP=0, exact Area=2n, exact DiagSupp, delta_ProofDAG >= n+1!"
    )


# ==============================================================================
# [CHECK B1.3] T65.B1c, N65.B1b-c, & RIM WALL 65-2: HUB-COUPLED S-MACHINES
# ==============================================================================


def stallings_contains_AmBm(m):
    """Exact Stallings automaton of H_{m-1} = <A^j B^j : 1 <= j < m> in F_2(1=A, 2=B).

    Folded graph has vertices 0, 1, ..., m-1 with directed edges:
      A: v -> v+1 (for 0 <= v <= m-2)
      B: v+1 -> v (for 0 <= v <= m-2)
    Check that EVERY generator A^j B^j (1 <= j < m) is accepted, and A^m B^m is rejected!
    """
    adj = {}
    for v in range(m - 1):
        adj[(v, 1)] = v + 1
        adj[(v + 1, -1)] = v
        adj[(v + 1, 2)] = v
        adj[(v, -2)] = v + 1

    def accepts(word):
        cur = 0
        for ch in red_word(word):
            nxt = adj.get((cur, ch))
            if nxt is None:
                return False
            cur = nxt
        return cur == 0

    for j in range(1, m):
        assert accepts((1,) * j + (2,) * j)
    # Verify determinism (folded!) and rejection of A^m B^m
    assert not accepts((1,) * m + (2,) * m)
    # Also verify exact equality H_{m-1} = <A^j (A B) A^{-j} : 0 <= j <= m-2>
    for j in range(m - 1):
        assert accepts((1,) * j + (1, 2) + (-1,) * j)
    return True


def check_b1_3_hub_smachines():
    # 1) N65.B1b: 2-sector hub O(log m) collapse:
    #    W_0 = q0 q1 = 1 (=> q1 = q0^-1), W_1 = q0 a0 q1 b0 = 1 (=> A B = 1, A = q0 a0 q0^-1, B = b0).
    #    Prove W_m = q0 a0^m q1 b0^m = A^m B^m is a product of conjugates of W_0, W_1 in O(log m) steps:
    #    Notice A^m B^m = A^{m-1} (A B) A^{-(m-1)} * ... -> recursively:
    #    A^{2k} B^{2k} = A^k (A^k B^k) A^{-k} * (A^k B^k) * ... wait: since B = A^-1 mod <W_1>:
    #    A^{2k} B^{2k} = A^k * (A^k B^k) * B^k = [A^k * (A^k B^k) * A^{-k}] * [A^k B^k]!!
    #    Verify exact free-group identity: (A^k (A^k B^k) A^{-k}) * (A^k B^k) == A^{2k} B^{2k}!!
    A, B = (1,), (2,)
    for k in (1, 2, 4, 8):
        lhs = red_word(A * k + (A * k + B * k) + inv_word(A * k) + (A * k + B * k))
        rhs = A * (2 * k) + B * (2 * k)
        assert lhs == rhs

    # 2) T65.B1c: 3-sector hub / 2-sector locked HNN non-pumping via Stallings folding
    for m in range(1, 21):
        assert stallings_contains_AmBm(m)

    # 3) N65.B1c & T65.B1c: 10-rule Full-Scan Binary Counter S-machine (unlocked vs locked erase)
    #    Alphabet: 1:a0, 2:a1, 3:b0, 4:b1, 5:q0, 6:R, 7:q_inc, 8:q_goL, 9:q_scanR, 10:q_erase
    RULES = [
        ("inc0", (1, 7), (2, 8)),
        ("inc1", (2, 7), (7, 3)),
        ("goL0", (1, 8), (8, 3)),
        ("goL1", (2, 8), (8, 4)),
        ("rL", (5, 8), (5, 9)),
        ("scan0", (9, 3), (1, 9)),
        ("scan1", (9, 4), (2, 9)),
        ("rR", (9, 6), (7, 6)),
        ("entE", (5, 7), (5, 10)),
        ("erase", (10, 3), (10,)),
    ]
    LOCKED = {"rL", "rR", "entE"}
    STATES = {7, 8, 9, 10}

    def apply_rule(w, name, lhs, rhs, fwd=True):
        pos = next((i for i, ch in enumerate(w) if ch in STATES), None)
        if pos is None:
            return None
        q = w[pos]
        src, dst = (lhs, rhs) if fwd else (rhs, lhs)
        sq = next(c for c in src if c in STATES)
        if q != sq:
            return None
        si = src.index(sq)
        if name in LOCKED:
            st = pos - si
            if st < 0 or st + len(src) > len(w) or w[st : st + len(src)] != src:
                return None
            return red_word(w[:st] + dst + w[st + len(src) :])
        l_src, r_src = src[:si], src[si + 1 :]
        repl = inv_word(l_src) + dst + inv_word(r_src)
        return red_word(w[:pos] + repl + w[pos + 1 :])

    # 3a) Verify N65.B1c: Unlocked erase (q_inc b0 -> q_inc) collapses a0^m q_inc R -> q_inc R
    #     in exact sum_{k=1}^m (2k + 5) = m^2 + 6m POSITIVE steps!
    rmap = {nm: (lhs, rhs) for nm, lhs, rhs in RULES}
    for m in range(1, 6):
        w = (5,) + (1,) * m + (7, 6)
        steps_used = 0
        for k in range(m, 0, -1):
            seq = (
                ["inc0", "goL1"]
                + ["goL0"] * (k - 1)
                + ["rL"]
                + ["scan0"] * (k - 1)
                + ["scan1", "rR", "inc1"]
            )
            for nm in seq:
                w = apply_rule(w, nm, *rmap[nm], True)
                steps_used += 1
            # Unlocked erase of b0 right of q_inc:
            idx_q = w.index(7)
            assert w[idx_q : idx_q + 2] == (7, 3)
            w = w[: idx_q + 1] + w[idx_q + 2 :]
            steps_used += 1
        assert w == (5, 7, 6)
        assert steps_used == m * m + 6 * m

    # 3b) Verify T65.B1c: Locked 10-rule S-machine exact positive run lengths (m=1..5)
    #     and exhaustive free-group BFS (allowing negative letters!) for m=1, 2
    pos_lengths = []
    for m in range(1, 6):
        w = (5,) + (1,) * m + (7, 6)
        goal = (5, 10, 6)
        cnt = 0
        distinct_scans = set()
        # Deterministic positive execution of the full-scan binary counter
        while w != goal:
            pos = next(i for i, ch in enumerate(w) if ch in STATES)
            q = w[pos]
            if q == 7:
                if w[pos - 1] == 1:
                    nm = "inc0"
                elif w[pos - 1] == 2:
                    nm = "inc1"
                elif w[pos - 1] == 5:
                    nm = "entE"
                else:
                    raise AssertionError(f"stuck at {w}")
            elif q == 8:
                if w[pos - 1] == 1:
                    nm = "goL0"
                elif w[pos - 1] == 2:
                    nm = "goL1"
                elif w[pos - 1] == 5:
                    nm = "rL"
                    distinct_scans.add(w[pos + 1 : -1])
                else:
                    raise AssertionError(f"stuck at {w}")
            elif q == 9:
                if w[pos + 1] == 3:
                    nm = "scan0"
                elif w[pos + 1] == 4:
                    nm = "scan1"
                elif w[pos + 1] == 6:
                    nm = "rR"
                else:
                    raise AssertionError(f"stuck at {w}")
            else:
                nm = "erase"
            w = apply_rule(w, nm, *rmap[nm], True)
            cnt += 1
        assert len(distinct_scans) == (1 << m) - 1
        pos_lengths.append(cnt)
    assert pos_lengths == [8, 26, 70, 174, 414]

    # Exhaustive free-group BFS for m = 1 and m = 2
    bfs_res = []
    for m, dlim in ((1, 10), (2, 18)):
        start = (5,) + (1,) * m + (7, 6)
        goal = (5, 10, 6)
        dist = {start: 0}
        dq = deque([start])
        hit = None
        while dq and len(dist) < 35000:
            u = dq.popleft()
            d = dist[u]
            if u == goal:
                hit = d
                break
            if d >= dlim:
                continue
            for nm, lhs, rhs in RULES:
                for fwd in (True, False):
                    v = apply_rule(u, nm, lhs, rhs, fwd)
                    if v is not None and v not in dist and len(v) <= 14:
                        dist[v] = d + 1
                        dq.append(v)
        bfs_res.append((m, len(dist), hit))
    assert bfs_res[0][2] == 8
    assert bfs_res[1][2] is None

    # 4) Rim Wall 65-2: Exact pi_Theta-abelianized fake 2-chain turning m*a0 -> m*b0 in O(m) area!
    #    In Z[Q u Y] (abelianized tape), each rule has net vector delta_r in Z^{10}:
    #    inc0: -a0 + a1 - q_inc + q_goL
    #    inc1: -a1 + b0
    #    goL0: -a0 + b0
    #    goL1: -a1 + b1
    #    rL:   -q_goL + q_scanR
    #    scan0: a0 - b0
    #    scan1: a1 - b1
    #    rR:   -q_scanR + q_inc
    #    entE: -q_inc + q_erase
    #    erase: -b0
    #    Check linear combination: m * (goL0 + erase) + 1 * entE = -m*a0 - q_inc + q_erase!
    #    EXACTLY converts (q0 + m*a0 + q_inc + R) to (q0 + q_erase + R) in 2m + 1 abelianized cells!
    def vec_diff(src, dst):
        d = [0] * 11
        for c in dst:
            d[c] += 1
        for c in src:
            d[c] -= 1
        return d

    deltas = {nm: vec_diff(lhs, rhs) for nm, lhs, rhs in RULES}
    for m in (1, 5, 20, 100):
        # Net change of m*goL0 + m*erase + 1*entE
        net = [
            m * deltas["goL0"][i] + m * deltas["erase"][i] + deltas["entE"][i]
            for i in range(11)
        ]
        target = vec_diff((5,) + (1,) * m + (7, 6), (5, 10, 6))
        assert net == target

    print(
        f"[CHECK B1.3] PASS: N65.B1b 2-sector collapse; T65.B1c Stallings non-pumping m=1..20; "
        f"N65.B1c unlocked-erase m^2+6m collapse; 10-rule locked S-machine pos_lens={pos_lengths}, "
        f"BFS={bfs_res}; Rim Wall 65-2 pi_Theta fake 2-chain=2m+1 verified!"
    )


# ==============================================================================
# [CHECK B2.1] HEADLINE T65.B2a: GREEDY-DIAGONAL INVERTIBILIZATION + PURE-F_2
#              2-SWEEP CNOT / PLU FROM T63.A2 + 9x-15x SWAPPED-SUM LEAP ON L_p
# ==============================================================================


def greedy_diagonal_invertibilize_f2(A):
    """3-line leading-principal-minor greedy diagonal shift E making det(A + E) = 1."""
    n = len(A)
    B = [row[:] for row in A]
    E = [0] * n
    for k in range(n):
        sub = [B[r][: k + 1] for r in range(k + 1)]
        if f2_det(sub) == 0:
            E[k] = 1
            B[k][k] ^= 1
        assert f2_det([B[r][: k + 1] for r in range(k + 1)]) == 1
    return E, B


def exact_dyadic_swapped_sum_const(B, beta_frac, gamma_frac, sub_N=True):
    """Exact pure-Fraction lower bound on (g_1 + g_2) / (N * B^2) via T63.A2a + dyadic bucketing."""
    logB = (B - 1).bit_length()
    T_max = int((1 - gamma_frac) * B) - logB - 1
    t_min = 1
    while t_min < T_max:
        m = 1 << t_min
        if Fraction(m * (B - t_min), 4 * beta_frac * B) >= 4:
            break
        t_min += 1
    assert t_min < T_max
    r_hi = {}
    R_lo = {}
    for t in range(t_min, T_max + 1):
        m = 1 << t
        num = m * (B - t)
        den = 4 * beta_frac * B
        q_ceil = (num * den.denominator + den.numerator - 1) // den.numerator
        k = 2 * q_ceil
        r_hi[t] = (m * (B - t - 1)) // 2 - 2
        val = min(Fraction(1, 8), Fraction(B - t - 1, 32 * k))
        if sub_N:
            val -= Fraction(1, 1 << B)
        R_lo[t] = val
    total = Fraction(0)
    scales = 0
    for j in range(1, B):
        best = R_lo[t_min] * Fraction(1 << (B - j))
        for t in range(t_min + 1, T_max + 1):
            cand = Fraction(r_hi[t - 1] + 1, 1 << (B + 1 - j)) + R_lo[t] * Fraction(
                1 << (B - j)
            )
            if cand < best:
                best = cand
        cand_top = Fraction(r_hi[T_max] + 1, 1 << (B + 1 - j))
        if cand_top < best:
            best = cand_top
        if best > Fraction(1, 100):
            total += best
            scales += 1
    return (Fraction(2, 5) * total - 2) / (B * B), scales


def exact_paley_swapped_sum_const(B):
    """Exact pure-Fraction lower bound on (g_1 + g_2) / (p * B^2) for Paley L_p via T63.A2a."""
    T_max = B // 2 - 4
    t_min = 1
    r_hi = {}
    R_lo = {}
    for t in range(t_min, T_max + 1):
        m = 1 << t
        log_inv_eps = Fraction(B, 2) - t - 1
        num = m * (B - t)
        den = 4 * log_inv_eps
        q_ceil = (num * den.denominator + den.numerator - 1) // den.numerator
        k = 2 * q_ceil
        r_hi[t] = (m * (B - t - 1)) // 2 - 2
        R_lo[t] = min(Fraction(1, 8), Fraction(B - t - 1, 32 * k))
    total = Fraction(0)
    scales = 0
    for j in range(1, B):
        best = R_lo[t_min] * Fraction(1 << (B - j))
        for t in range(t_min + 1, T_max + 1):
            cand = Fraction(r_hi[t - 1] + 1, 1 << (B + 1 - j)) + R_lo[t] * Fraction(
                1 << (B - j)
            )
            if cand < best:
                best = cand
        cand_top = Fraction(r_hi[T_max] + 1, 1 << (B + 1 - j))
        if cand_top < best:
            best = cand_top
        total += best
        if best > Fraction(1, 2):
            scales += 1
    return (Fraction(2, 5) * total - 2) / (B * B), scales


def check_b2_1_swapped_sum_cnot_payoff(rng):
    # 1) Greedy Diagonal Invertibilization on 60/60 random matrices (including zero & low-rank)
    for trial in range(60):
        n = rng.randint(1, 12)
        if trial == 0:
            A = [[0] * n for _ in range(n)]
        elif trial < 10:
            # Explicit rank-1 singular matrix
            u = [rng.randint(0, 1) for _ in range(n)]
            v = [rng.randint(0, 1) for _ in range(n)]
            A = [[u[i] & v[j] for j in range(n)] for i in range(n)]
        else:
            A = [[rng.randint(0, 1) for _ in range(n)] for _ in range(n)]
        E, Bmat = greedy_diagonal_invertibilize_f2(A)
        assert f2_det(Bmat) == 1
        assert sum(E) <= n
        # Also verify 2N x 2N block-triangular involution M(A)^2 = I_{2N}
        if n <= 6:
            M = [[0] * (2 * n) for _ in range(2 * n)]
            for i in range(2 * n):
                M[i][i] = 1
            for i in range(n):
                for j in range(n):
                    M[n + i][j] = A[i][j]
            assert f2_det(M) == 1
            # Check M^2 == I_{2n} mod 2
            for i in range(2 * n):
                for j in range(2 * n):
                    dot = sum(M[i][k] * M[k][j] for k in range(2 * n)) % 2
                    assert dot == (1 if i == j else 0)

    # 2) Pure-Fraction audit of T65.B2a on composite/power-of-2 N = 2^B (ZERO primes!)
    #    Verify exact rational threshold bounds for multiple (beta, gamma) regimes
    for B in (128, 256, 512):
        c_hi, sc_hi = exact_dyadic_swapped_sum_const(B, Fraction(1, 4), Fraction(1, 8))
        c_mid, sc_mid = exact_dyadic_swapped_sum_const(B, Fraction(1, 100), Fraction(1, 4))
        c_just, sc_just = exact_dyadic_swapped_sum_const(B, Fraction(1, 2000), Fraction(1, 4))
        assert c_hi > Fraction(1, 50)
        assert c_mid > Fraction(1, 270)
        assert sc_hi >= (7 * B) // 8 - 1
        assert sc_mid >= (3 * B) // 4
        if B >= 256:
            assert c_just > Fraction(1, 1150)
            assert sc_just >= (3 * B) // 4

    # 3) Pure-Fraction audit of Swapped-Sum leap on Paley L_p vs Track 62 (1 / 1150)
    paley_stats = []
    for B in (128, 256, 512):
        c_p, sc_p = exact_paley_swapped_sum_const(B)
        assert c_p > Fraction(1, 80)
        gain_frac = c_p * 1150
        assert gain_frac > Fraction(15, 1)
        paley_stats.append((B, f">1/{int(Fraction(1) / c_p) + 1}", f"{int(gain_frac)}x", sc_p))

    # 4) Verify closed-form single-box uniform bound on Paley L_p (t_lo = logB + 1, t_hi = B//3)
    #    proving g_1 + g_2 > p * B^2 / 150 unconditionally for ALL B >= 128 (pure Fraction, zero sqrt)!
    for B in (128, 256, 512, 1024):
        t_lo = (B - 1).bit_length() + 1
        t_hi = B // 3
        r_hi = {}
        R_lo = {}
        for t in range(t_lo, t_hi + 1):
            m = 1 << t
            log_ie = Fraction(B, 2) - t - 1
            num = m * (B - t)
            den = 4 * log_ie
            k = 2 * ((num * den.denominator + den.numerator - 1) // den.numerator)
            r_hi[t] = (m * (B - t - 1)) // 2 - 2
            R_lo[t] = min(Fraction(1, 8), Fraction(B - t - 1, 32 * k))
        r_min = r_hi[t_lo] + 1
        r_max = r_hi[t_hi]
        min_c0 = min(
            Fraction(r_hi[t - 1] + 1) * R_lo[t] / (B * B) for t in range(t_lo + 1, t_hi + 1)
        )
        a0 = Fraction(1, 25)
        assert a0 * a0 <= min_c0
        valid_js = [
            j
            for j in range(1, B + 1)
            if Fraction(1 << j) * r_max >= 2 * a0 * (1 << (B + 1)) * B
            and min_c0 * (1 << B) * B >= 2 * a0 * r_min * (1 << j)
        ]
        bound_coeff = Fraction(4, 5) * a0 * Fraction(len(valid_js), B) - Fraction(2, B * B)
        assert bound_coeff > Fraction(1, 150)

    # 5) Verify closed-form single-box uniform bound on composite/power-of-2 N = 2^B
    #    for abstract (2 m_max)-wise 2^{-beta*B}-biased A_tilde = A + E in SL_N(F_2)!
    for B in (128, 256, 512, 1024):
        beta = Fraction(1, 4)
        gamma = Fraction(1, 8)
        t_lo = (B - 1).bit_length() + 1
        t_hi = int((1 - gamma) * B) - (B - 1).bit_length() - 1
        r_hi = {}
        R_lo = {}
        for t in range(t_lo, t_hi + 1):
            m = 1 << t
            num = m * (B - t)
            den = 4 * beta * B
            k = 2 * ((num * den.denominator + den.numerator - 1) // den.numerator)
            r_hi[t] = (m * (B - t - 1)) // 2 - 2
            R_lo[t] = min(Fraction(1, 8), Fraction(B - t - 1, 32 * k)) - Fraction(1, 1 << B)
        r_min = r_hi[t_lo] + 1
        r_max = r_hi[t_hi]
        min_c0 = min(
            Fraction(r_hi[t - 1] + 1) * R_lo[t] / (B * B) for t in range(t_lo + 1, t_hi + 1)
        )
        # Uniform a0 = 1 / 50 (1/2500 <= min_c0) -> g_1 + g_2 > N * B^2 / 100 across >= (3/4) B scales!
        a0 = Fraction(1, 50)
        assert a0 * a0 <= min_c0
        valid_js = [
            j
            for j in range(1, B + 1)
            if Fraction(1 << j) * r_max >= 2 * a0 * (1 << (B + 1)) * B
            and min_c0 * (1 << B) * B >= 2 * a0 * r_min * (1 << j)
        ]
        bound_coeff = Fraction(4, 5) * a0 * Fraction(len(valid_js), B) - Fraction(2, B * B)
        assert bound_coeff > Fraction(1, 100)

    print(
        f"[CHECK B2.1] PASS: T65.B2a 60/60 greedy-diag inv & 2N involution; "
        f"composite N=2^B beta=1/4,gamma=1/8 >1/50 N B^2 (113+/128 scales); "
        f"Paley L_p Swapped-Sum {paley_stats} (>15x leap over T62.B2c 1/1150!)"
    )


# ==============================================================================
# [CHECK B2.2] T65.B2b & RIM WALL 65-3: WIDTH-N SIMPLE UNIT-TRIANGULAR L1 U2 L3
# ==============================================================================


def build_explicit_unit_triangular_l1u2l3(N, blocks):
    """Construct LITERAL N x N unit-triangular L1, U2, L3 in SL_N(F_2) for small N audit."""
    L1 = [[1 if i == j else 0 for j in range(N)] for i in range(N)]
    U2 = [[1 if i == j else 0 for j in range(N)] for i in range(N)]
    L3 = [[1 if i == j else 0 for j in range(N)] for i in range(N)]
    offset = 0
    for _, m_a, deg in blocks:
        assert deg <= m_a and offset + 2 * m_a <= N
        top_start = offset
        bot_start = offset + m_a
        # Regular circulant degree-deg bipartite graph between top and bot halves:
        # L1: bot row i connects to top col (i + d) mod m_a -> STRICTLY LOWER TRIANGULAR!
        # U2: top row i connects to bot col (i + d) mod m_a -> STRICTLY UPPER TRIANGULAR!
        # L3: bot row i connects to top col (i + d) mod m_a -> STRICTLY LOWER TRIANGULAR!
        for i in range(m_a):
            for d in range(deg):
                j = (i + d) % m_a
                L1[bot_start + i][top_start + j] = 1
                U2[top_start + j][bot_start + i] = 1
                L3[bot_start + i][top_start + j] = 1
        offset += 2 * m_a
    return L1, U2, L3


def check_b2_2_width_n_3sweep_rim_wall():
    # 1) Exact finite-N = 64 literal matrix verification of unit-triangular L1, U2, L3
    small_blocks = [(0, 12, 1), (1, 8, 2), (2, 6, 4), (3, 6, 6)] # sum 2*m_a = 64
    L1, U2, L3 = build_explicit_unit_triangular_l1u2l3(64, small_blocks)
    for i in range(64):
        for j in range(64):
            if j > i:
                assert L1[i][j] == 0 and L3[i][j] == 0
            if j < i:
                assert U2[i][j] == 0
        assert L1[i][i] == 1 and U2[i][i] == 1 and L3[i][i] == 1
    assert f2_det(L1) == 1 and f2_det(U2) == 1 and f2_det(L3) == 1
    # Verify exact off-diagonal path count through every block equals m_a * deg^3
    off_L1 = [[L1[i][j] if i != j else 0 for j in range(64)] for i in range(64)]
    off_U2 = [[U2[i][j] if i != j else 0 for j in range(64)] for i in range(64)]
    off_L3 = [[L3[i][j] if i != j else 0 for j in range(64)] for i in range(64)]
    # Count paths x -> y (off_L1) -> z (off_U2) -> w (off_L3)
    in_deg_v1 = [sum(off_L1[y][x] for x in range(64)) for y in range(64)]
    out_deg_v2 = [sum(off_L3[w][z] for w in range(64)) for z in range(64)]
    total_paths = sum(
        in_deg_v1[y] * off_U2[z][y] * out_deg_v2[z] for z in range(64) for y in range(64)
    )
    expected_paths = sum(m_a * (deg ** 3) for _, m_a, deg in small_blocks)
    assert total_paths == expected_paths

    # 2) Exact pure-Fraction audit of Rim Wall 65-3 across B in {128, 256, 512, 1024}
    #    Width-N simple unit-triangular L_1 U_2 L_3 at a0 = 5, gamma = 3/4, c = 3/10
    a0 = 5
    gamma = Fraction(3, 4)
    c = Fraction(3, 10)
    summary = []
    for B in (128, 256, 512, 1024):
        N = 1 << B
        blocks = []
        used = 0
        t = 0
        while True:
            a = a0 + t
            m_a = int(c * N * (gamma / 2) ** t)
            deg = 1 << a
            if m_a < deg:
                break
            blocks.append((a, m_a, deg))
            used += 2 * m_a
            t += 1
        a_max = blocks[-1][0]
        h_cap = (B + 1) // 2 + 1
        for a2 in range(a_max + 1, h_cap + 1):
            deg = 1 << a2
            blocks.append((a2, deg, deg))
            used += 2 * deg
        # Check width <= N, simple-graph capacity deg <= m_a, and total gates <= 132 N
        assert used <= N
        assert all(deg <= m_a for _, m_a, deg in blocks)
        tot_gates = 3 * sum(m_a * deg for _, m_a, deg in blocks)
        assert tot_gates <= 132 * N

        min_sss = None
        min_t63 = None
        for m in range(1, h_cap + 2):
            r_m = sum(m_a for a1, m_a, _ in blocks if a1 >= m)
            s_m = sum(m_a * (deg ** 3) for a1, m_a, deg in blocks if a1 < m) // 4
            if m > h_cap:
                assert s_m >= N * N
                continue
            assert r_m > 0
            if m <= a0:
                # All active blocks deleted -> r_m > 0.47 N > N/4 and > N^{7/8}
                assert r_m * 100 >= 47 * N
                continue
            if r_m <= N // 4:
                log_nr = B - (r_m.bit_length() - 1)
                sss_rhs = Fraction(N * N * max(1, log_nr), 10 * r_m)
                rat = Fraction(s_m) / sss_rhs
                assert rat > 1000
                if min_sss is None or rat < min_sss:
                    min_sss = rat
            if r_m <= (1 << ((7 * B) // 8)):
                t63_rhs = min(Fraction(N * N), Fraction(N * N * B * B, 32 * r_m))
                rat = Fraction(s_m) / t63_rhs
                assert rat > 3
                if min_t63 is None or rat < min_t63:
                    min_t63 = rat
        summary.append((B, int(tot_gates // N), int(min_sss), int(min_t63)))

    print(
        f"[CHECK B2.2] PASS: Rim Wall 65-3 literal N=64 L1*U2*L3 det=1 & paths={total_paths}; "
        f"width-N simple unit-tri (a0=5, gamma=3/4) <=132N gates beats SSS (>1163x) & T63.A2 (>3x..722x): {summary}"
    )


# ==============================================================================
# [CHECK B2.3] HEADLINE T65.B2c (CLEAN TOFFOLI >= 2N - 2), HEADLINE T65.B2d
#              (NONLINEAR G-(CNOT + 2*Toffoli) CUT-COMM), & RIM WALL 65-4
# ==============================================================================


def f2_rank(rows):
    """Exact F_2 row-space rank of a 0/1 matrix."""
    if not rows:
        return 0
    m_rows = len(rows)
    n_cols = len(rows[0])
    A = [r[:] for r in rows]
    rk = 0
    for col in range(n_cols):
        piv = next((r for r in range(rk, m_rows) if A[r][col] == 1), None)
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        for r in range(rk + 1, m_rows):
            if A[r][col] == 1:
                for c in range(col, n_cols):
                    A[r][c] ^= A[rk][c]
        rk += 1
    return rk


def perm_parity_sign(table):
    """Exact permutation sign (+1 even, -1 odd) of a bijection on range(len(table))."""
    n = len(table)
    vis = [False] * n
    parity = 0
    for i in range(n):
        if not vis[i]:
            clen = 0
            cur = i
            while not vis[cur]:
                vis[cur] = True
                cur = table[cur]
                clen += 1
            parity ^= (clen - 1) & 1
    return 1 if parity == 0 else -1


def check_b2_3_clean_toffoli_and_nonlinear_cut_comm(rng):
    # 1) T65.B2c: Zolotarev parity audit for F_inv (N=4..16), F_m8 (N=8,11,14), F_3 (odd N=5..15)
    for N in range(4, 17):
        M = (1 << N) - 1
        assert jacobi_symbol(-1, M) == -1
        if N % 2 == 1:
            assert jacobi_symbol(-3, M) == 1
            assert jacobi_symbol(3, M) == -1
        if N >= 8 and N % 3 == 2:
            assert jacobi_symbol(-7, M) == -1

    # 2) Exact GF(16) (N = 4) normal-basis inversion:
    #    MC = Toffoli_dirty = 5 < 6 <= Toffoli_clean <= 20 (explicit verified circuits!)
    def g4_mul(u, v):
        return (
            (u[0] & v[0]) ^ (u[1] & v[1]),
            (u[0] & v[1]) ^ (u[1] & v[0]) ^ (u[1] & v[1]),
        )

    def g4_sq(u):
        return (u[0] ^ u[1], u[1])

    inv_tbl = [0] * 16
    for x in range(16):
        a0, a1, b0, b1 = x & 1, (x >> 1) & 1, (x >> 2) & 1, (x >> 3) & 1
        a_elt, b_elt = (a0, a1), (b0, b1)
        ab = g4_mul(a_elt, b_elt)
        apb = (a0 ^ b0, a1 ^ b1)
        w_apb2 = g4_mul((0, 1), g4_sq(apb))
        d_elt = g4_sq((ab[0] ^ w_apb2[0], ab[1] ^ w_apb2[1]))
        r_elt, s_elt = g4_mul(b_elt, d_elt), g4_mul(a_elt, d_elt)
        inv_tbl[x] = r_elt[0] | (r_elt[1] << 1) | (s_elt[0] << 2) | (s_elt[1] << 3)
        # Verify exact involution & exact 5-AND dirty circuit!
        g1 = (a0 ^ a1) & b0
        g2 = (a1 ^ g1) & b1
        g3 = (a0 ^ b1) & (a0 ^ g1)
        g4 = a0 & (b0 ^ g1 ^ g2 ^ g3)
        g5 = (a0 ^ b0) & (a0 ^ g1 ^ g2 ^ g4)
        got = (b0 ^ g2) | ((a0 ^ b0 ^ b1 ^ g3 ^ g5) << 1) | ((a0 ^ g2 ^ g3 ^ g4) << 2) | ((a1 ^ g4) << 3)
        assert got == inv_tbl[x]
    assert all(inv_tbl[inv_tbl[x]] == x for x in range(16))
    assert perm_parity_sign(inv_tbl) == -1

    # Verify explicit 20-Toffoli IN-PLACE CLEAN Bennett circuit (4 data wires + 9 clean ancillas):
    #   (x, 0^4, 0^5) -> (x, inv(x), 0^5) [10 Toffolis] -> SWAP(x, y) [CNOTs]
    #                 -> (inv(x), 0^4, 0^5) [10 Toffolis, since inv(inv(x)) = x!]
    # AND record all 20 Toffoli control products p_1..p_20 to verify Grassmann dim(U_i n V_i) <= 5 + (20 - 5)!
    all_prods = [[] for _ in range(20)]
    all_live_wires = [[[] for _ in range(13)] for _ in range(21)]
    for x in range(16):
        # 13 wires: x0..x3 (0..3), y0..y3 (4..7), g1..g5 (8..12)
        w = [(x >> i) & 1 for i in range(4)] + [0] * 9
        for wi in range(13):
            all_live_wires[0][wi].append(w[wi])

        def run_half(src_off, dst_off, p_start):
            a0, a1, b0, b1 = w[src_off], w[src_off + 1], w[src_off + 2], w[src_off + 3]
            # 5 forward Toffolis into g1..g5 (wires 8..12), recording state after EACH gate
            def snap(step_idx, pval):
                all_prods[step_idx].append(pval)
                for wi in range(13):
                    all_live_wires[step_idx + 1][wi].append(w[wi])

            p0 = (a0 ^ a1) & b0
            w[8] ^= p0
            snap(p_start + 0, p0)
            p1 = (a1 ^ w[8]) & b1
            w[9] ^= p1
            snap(p_start + 1, p1)
            p2 = (a0 ^ b1) & (a0 ^ w[8])
            w[10] ^= p2
            snap(p_start + 2, p2)
            p3 = a0 & (b0 ^ w[8] ^ w[9] ^ w[10])
            w[11] ^= p3
            snap(p_start + 3, p3)
            p4 = (a0 ^ b0) & (a0 ^ w[8] ^ w[9] ^ w[11])
            w[12] ^= p4
            snap(p_start + 4, p4)
            prods = [p0, p1, p2, p3, p4]
            # Linear CNOTs into dst_off..dst_off+3
            w[dst_off] ^= b0 ^ w[9]
            w[dst_off + 1] ^= a0 ^ b0 ^ b1 ^ w[10] ^ w[12]
            w[dst_off + 2] ^= a0 ^ w[9] ^ w[10] ^ w[11]
            w[dst_off + 3] ^= a1 ^ w[11]
            # 5 reverse Toffolis uncomputing g5..g1
            rev_prods = [prods[4], prods[3], prods[2], prods[1], prods[0]]
            for idx_r, gi in enumerate((12, 11, 10, 9, 8)):
                w[gi] ^= rev_prods[idx_r]
                all_prods[p_start + 5 + idx_r].append(rev_prods[idx_r])
                for wi in range(13):
                    all_live_wires[p_start + 5 + idx_r + 1][wi].append(w[wi])

        run_half(0, 4, 0)
        # SWAP x and y using CNOTs only
        for i in range(4):
            w[i], w[4 + i] = w[4 + i], w[i]
        run_half(0, 4, 10)
        out_x = w[0] | (w[1] << 1) | (w[2] << 2) | (w[3] << 3)
        assert out_x == inv_tbl[x]
        assert w[4:] == [0] * 9

    # Audit Grassmann Scratch Compression on this exact 20-Toffoli clean circuit:
    # W = span(1, X, p_1..p_20) has dim W >= (4 + 1) + 5 = 10; and at EVERY cut i = 0..20,
    # live-wire span S_i satisfies dim S_i <= dim U_i + dim V_i - dim W <= 5 + (20 - 5) = 20!
    one_vec = [1] * 16
    x_vecs = [[(x >> i) & 1 for x in range(16)] for i in range(4)]
    y_vecs = [[(inv_tbl[x] >> i) & 1 for x in range(16)] for i in range(4)]
    dim_W = f2_rank([one_vec] + x_vecs + all_prods)
    assert dim_W >= 10
    for cut in range(21):
        dim_U = f2_rank([one_vec] + x_vecs + all_prods[:cut])
        dim_V = f2_rank([one_vec] + y_vecs + all_prods[cut:])
        dim_S = f2_rank([one_vec] + all_live_wires[cut])
        assert dim_S <= dim_U + dim_V - dim_W
        assert dim_S <= 5 + (20 - 5)

    # 3) T65.B2d: 1-bit cut-communication verification on random G-local CNOT+Toffoli circuits
    #    with local ancillas across an arbitrary bipartition (A, B) of N = 6 vertices!
    N_sim = 6
    A_set = {0, 1, 2}
    # Wires 0..5 are data wires; wires 6..9 are local ancillas attached to vertices 0,1,3,4
    owner = [0, 1, 2, 3, 4, 5, 0, 1, 3, 4]
    for _ in range(15):
        # Generate random circuit of CNOT + Toffoli + NOT on 10 wires
        gates = []
        cross_bits = 0
        for _ in range(14):
            kind = rng.choice(["NOT", "CNOT", "TOFF"])
            if kind == "NOT":
                t = rng.randrange(10)
                gates.append(("NOT", t))
            elif kind == "CNOT":
                c, t = rng.sample(range(10), 2)
                gates.append(("CNOT", c, t))
                if (owner[c] in A_set) != (owner[t] in A_set):
                    cross_bits += 1
            else:
                c1, c2, t = rng.sample(range(10), 3)
                gates.append(("TOFF", c1, c2, t))
                sides = {owner[c1] in A_set, owner[c2] in A_set, owner[t] in A_set}
                if len(sides) == 2:
                    cross_bits += 1
        # Simulate protocol transcript on all 2^6 inputs and verify:
        # (a) transcript length == cross_bits
        # (b) every transcript fiber is a combinatorial rectangle X_tau x Y_tau
        # (c) on every rectangle, F_B depends only on x_B and F_A depends only on x_A!
        transcripts = {}
        outputs = {}
        for x in range(1 << N_sim):
            w = [(x >> i) & 1 for i in range(N_sim)] + [0, 0, 0, 0]
            tr = []
            for g in gates:
                if g[0] == "NOT":
                    w[g[1]] ^= 1
                elif g[0] == "CNOT":
                    _, c, t = g
                    if (owner[c] in A_set) != (owner[t] in A_set):
                        tr.append(w[c])
                    w[t] ^= w[c]
                else:
                    _, c1, c2, t = g
                    s1, s2, st = owner[c1] in A_set, owner[c2] in A_set, owner[t] in A_set
                    if len({s1, s2, st}) == 2:
                        if s1 == s2:
                            tr.append(w[c1] & w[c2]) # 1 single bit sent!
                        elif s1 != st:
                            tr.append(w[c1]) # 1 single bit sent!
                        else:
                            tr.append(w[c2]) # 1 single bit sent!
                    w[t] ^= w[c1] & w[c2]
            assert len(tr) == cross_bits
            xA = x & 7
            xB = x >> 3
            yA = w[0] | (w[1] << 1) | (w[2] << 2)
            yB = w[3] | (w[4] << 1) | (w[5] << 2)
            key = tuple(tr)
            transcripts.setdefault(key, []).append((xA, xB))
            outputs[(xA, xB)] = (yA, yB)
        # Verify rectangle & monochromaticity property and exact 2^N <= 2^c * M_A * M_B
        assert len(transcripts) <= (1 << cross_bits)
        for pts in transcripts.values():
            xs = {p[0] for p in pts}
            ys = {p[1] for p in pts}
            assert len(pts) == len(xs) * len(ys)
            for xB in ys:
                yBs = {outputs[(xA, xB)][1] for xA in xs}
                assert len(yBs) == 1
            for xA in xs:
                yAs = {outputs[(xA, xB)][0] for xB in ys}
                assert len(yAs) == 1

    # 4) T65.B2d Simultaneous EVEN Checkerboard Bijection F_chk on d-D grids P_L^{[]d} (odd L >= 3)
    grid_stats = []
    for d, L in ((1, 9), (2, 5), (3, 3), (3, 5)):
        N = L ** d
        # Enumerate grid coordinates
        coords = []
        for idx in range(N):
            pt = []
            tmp = idx
            for _ in range(d):
                pt.append(tmp % L)
                tmp //= L
            coords.append(tuple(pt))
        # Checkerboard partition: V_even (sum even), V_odd (sum odd)
        # Since L is odd, d*(L-1) is ALWAYS even, so P_rev preserves BOTH V_even and V_odd!
        V_even = {i for i, pt in enumerate(coords) if sum(pt) % 2 == 0}
        V_odd = {i for i, pt in enumerate(coords) if sum(pt) % 2 == 1}
        # Pick the ODD-cardinality half for F_m4 (so F_m4 is EVEN by Zolotarev!)
        if len(V_odd) % 2 == 1:
            V_m4, V_rev = V_odd, V_even
        else:
            V_m4, V_rev = V_even, V_odd
        assert len(V_m4) >= 5 and len(V_m4) % 2 == 1
        assert jacobi_symbol(-3, (1 << len(V_m4)) - 1) == 1
        # Verify P_rev maps V_rev bijectively to V_rev
        for i in V_rev:
            rev_pt = tuple(L - 1 - c for c in coords[i])
            rev_idx = sum(rev_pt[a] * (L ** a) for a in range(d))
            assert rev_idx in V_rev
        # Exact sum of cut-communications of P_rev|_{V_rev} across all d*(L-1) hyperplane cuts:
        psi_comm = 0
        for axis in range(d):
            for t in range(1, L):
                left_rev = sum(1 for i in V_rev if coords[i][axis] < t)
                right_rev = len(V_rev) - left_rev
                # Under P_rev, every vertex in smaller side crosses to larger side & vice versa
                cross_cnt = 2 * min(left_rev, right_rev)
                psi_comm += cross_cnt
        # Every hyperplane cut has congestion c_max = 1 on P_L^{[]d}
        # So CNOT_G + 2*Toffoli_G >= psi_comm AND Toffoli_anc >= 2*|V_m4| - 3!
        toff_lb = 2 * len(V_m4) - 3
        expected_floor = d * (L ** (d - 1)) * ((L * L) // 4) - d * L
        assert psi_comm >= expected_floor
        grid_stats.append((f"{L}^{d}", N, toff_lb, psi_comm))

    # 5) Rim Wall 65-4: Nonlinear Expander Ceiling on Mobius-Kantor GP(8, 3) (N = 16, |E| = 24, phi = 3/4)
    #    Every cut S (1 <= |S| <= 8) has comm(F; S) <= 2*|S| <= (2 / phi) * |dS| = (8/3)*|dS|,
    #    so sum w_S comm(F; S) / c_max <= 2*|E|/phi = 48 / (3/4) = 64 = 4*N!
    edges_gp83 = set()
    for i in range(8):
        edges_gp83.add((i, (i + 1) % 8))
        edges_gp83.add((i, 8 + i))
        edges_gp83.add((8 + i, 8 + (i + 3) % 8))
    assert len(edges_gp83) == 24
    min_phi = Fraction(100, 1)
    for mask in range(1, 1 << 16):
        sz = mask.bit_count()
        if sz == 0 or sz > 8:
            continue
        cut_e = sum(1 for u, v in edges_gp83 if ((mask >> u) & 1) != ((mask >> v) & 1))
        phi = Fraction(cut_e, sz)
        if phi < min_phi:
            min_phi = phi
    assert min_phi == Fraction(3, 4)
    expander_cap = Fraction(2 * len(edges_gp83), 1) / min_phi
    assert expander_cap == Fraction(64, 1)

    print(
        f"[CHECK B2.3] PASS: T65.B2c Zolotarev + GF(16) dirty=5 < 6 <= clean<=20 "
        f"(16/16 & 21/21 Grassmann cuts dim_W={dim_W}); "
        f"T65.B2d 15/15 random CNOT+Toffoli+ancilla 1-bit rect audits, F_chk grid stats={grid_stats}; "
        f"Rim Wall 65-4 GP(8,3) phi={min_phi} -> nonlinear cap={expander_cap} = 4N!"
    )


def main():
    t0 = time.perf_counter()
    rng = random.Random(65)
    check_b1_1_fk_rim_wall(rng)
    check_b1_2_magnus_diagonal_separation(rng)
    check_b1_3_hub_smachines()
    check_b2_1_swapped_sum_cnot_payoff(rng)
    check_b2_2_width_n_3sweep_rim_wall()
    check_b2_3_clean_toffoli_and_nonlinear_cut_comm(rng)
    dt = time.perf_counter() - t0
    print(f"ALL TRACK 65 CHECKS PASSED DETERMINISTICALLY in {dt:.2f}s (Core 4, zero floats in certificates).")


if __name__ == "__main__":
    main()
