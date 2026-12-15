#!/usr/bin/env python3
"""Alien Hunter #13A — Door 2 Stretch-Compression Raid Verification Probe.

Pure Python stdlib (ZERO external dependencies), exact rational/integer/F_2
arithmetic (`fractions.Fraction`, exact `Q-LDL^T`, exact SOS polynomials,
exact continuum-certified pure-Q Karamata bounds). Pinned to CPU Core 2:
    taskset -c 2 python3 -W error -B probe_alien13a.py
"""
import math
import random
import time
from fractions import Fraction


# ============================================================================
# Shared Exact Linear-Algebra & Polynomial Primitives (Pure Stdlib + Fraction)
# ============================================================================
def det_f2(mat):
    k = len(mat)
    A = [row[:] for row in mat]
    for col in range(k):
        piv = None
        for r in range(col, k):
            if A[r][col]:
                piv = r
                break
        if piv is None:
            return 0
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        for r in range(col + 1, k):
            if A[r][col]:
                for c in range(col, k):
                    A[r][c] ^= A[col][c]
    return 1


def matmul_f2(A, B):
    k = len(A)
    return [
        [sum(A[i][p] & B[p][j] for p in range(k)) & 1 for j in range(k)]
        for i in range(k)
    ]


def q_ldlt_posdef(M):
    """Exact rational LDL^T check: returns (True, diag) iff M is strictly PD."""
    n = len(M)
    L = [[Fraction(0)] * n for _ in range(n)]
    D = [Fraction(0)] * n
    for j in range(n):
        s = M[j][j] - sum(L[j][k] * L[j][k] * D[k] for k in range(j))
        if s <= 0:
            return False, D
        D[j] = s
        L[j][j] = Fraction(1)
        for i in range(j + 1, n):
            L[i][j] = (
                M[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))
            ) / s
    return True, D


def mat_inv_generic(M, one, zero):
    """Gauss-Jordan matrix inverse working over Fraction or float."""
    n = len(M)
    aug = [
        M[i][:] + [one if i == j else zero for j in range(n)] for i in range(n)
    ]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(aug[r][col]))
        assert aug[piv][col] != zero, "Singular matrix in mat_inv_generic"
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = one / aug[col][col]
        row_c = [x * inv_p for x in aug[col]]
        aug[col] = row_c
        for r in range(n):
            if r != col:
                fac = aug[r][col]
                if fac != zero:
                    row_r = aug[r]
                    aug[r] = [row_r[c] - fac * row_c[c] for c in range(2 * n)]
    return [row[n:] for row in aug]


def rank2_woodbury_inv_f(Q, u, v, alpha, c_val, sgn):
    """Exact rank-2 Sherman-Morrison-Woodbury update of Q = S^{-1} for:
        S_new = S + c B - sgn * E
    where E = (u v^T + v u^T)/2, B = (alpha u u^T + (1/alpha) v v^T)/2.
    Write S_new = S + [u, v] * C_mat * [u, v]^T with
        C_mat = [[c*alpha/2, -sgn/2], [-sgn/2, c/(2*alpha)]].
    Returns (Q_new, det_check_ok)."""
    d = len(Q)
    Qu = [sum(Q[r][k] * u[k] for k in range(d)) for r in range(d)]
    Qv = [sum(Q[r][k] * v[k] for k in range(d)) for r in range(d)]
    uQu = sum(u[r] * Qu[r] for r in range(d))
    vQv = sum(v[r] * Qv[r] for r in range(d))
    uQv = sum(u[r] * Qv[r] for r in range(d))
    # C_mat = [[c11, c12], [c12, c22]], det(C_mat) = (c^2 - 1) / 4 < 0
    c11 = 0.5 * c_val * alpha
    c22 = 0.5 * c_val / alpha
    c12 = -0.5 * sgn
    # Solve (I + C_mat * G)^{-1} * C_mat where G = [[uQu, uQv], [uQv, vQv]]
    # Actually K = C_mat^{-1} + G:
    det_c = c11 * c22 - c12 * c12  # = (c^2 - 1) / 4
    k11 = c22 / det_c + uQu
    k22 = c11 / det_c + vQv
    k12 = -c12 / det_c + uQv
    det_k = k11 * k22 - k12 * k12
    # Wait: S_new is PD iff det(I + C_mat G) = det_c * det_k > 0!
    if det_c * det_k <= 0.0:
        return None, False
    # K^{-1} = [[k22, -k12], [-k12, k11]] / det_k
    m11 = k22 / det_k
    m22 = k11 / det_k
    m12 = -k12 / det_k
    Q_new = [row[:] for row in Q]
    for r in range(d):
        qur = Qu[r]
        qvr = Qv[r]
        w1 = m11 * qur + m12 * qvr
        w2 = m12 * qur + m22 * qvr
        row_r = Q_new[r]
        for s in range(d):
            row_r[s] -= w1 * Qu[s] + w2 * Qv[s]
    return Q_new, True


def trace_quad_f(Q, u, v, alpha):
    """Compute tr(Q B) for B = (alpha u u^T + (1/alpha) v v^T)/2."""
    d = len(Q)
    uQu = 0.0
    vQv = 0.0
    for r in range(d):
        ur = u[r]
        vr = v[r]
        if ur == 0.0 and vr == 0.0:
            continue
        row = Q[r]
        if ur != 0.0:
            uQu += ur * sum(row[s] * u[s] for s in range(d) if u[s] != 0.0)
        if vr != 0.0:
            vQv += vr * sum(row[s] * v[s] for s in range(d) if v[s] != 0.0)
    return 0.5 * alpha * uQu + (0.5 / alpha) * vQv


def poly_mul_q(A, B):
    res = [Fraction(0)] * (len(A) + len(B) - 1)
    for i, a in enumerate(A):
        for j, b in enumerate(B):
            res[i + j] += a * b
    return res


def poly_add_q(A, B):
    L = max(len(A), len(B))
    return [
        (A[i] if i < len(A) else Fraction(0))
        + (B[i] if i < len(B) else Fraction(0))
        for i in range(L)
    ]


# ============================================================================
# PROBE 1A: Exact AIK06 (IK02) Bijection, Closed-Form R_AIK06(k), & Rigidity
# ============================================================================
def run_probe_1a():
    print("=== [1A] EXACT AIK06 RANDOMIZED-ENCODING BIJECTION & STRETCH FORMULA ===")
    rng = random.Random(1301)
    for k in (2, 3, 4):
        r1_pairs = [(i, j) for i in range(k) for j in range(i + 1, k)]
        n_r1 = len(r1_pairs)
        n_rand = n_r1 + (k - 1)
        assert n_rand == k * (k + 1) // 2 - 1
        for _ in range(4):
            L = [[0] * k for _ in range(k)]
            for i in range(k):
                if i > 0:
                    L[i][i - 1] = 1
                for j in range(i, k):
                    L[i][j] = rng.randint(0, 1)
            dL = det_f2(L)
            seen = set()
            for mask in range(1 << n_rand):
                R1 = [[1 if i == j else 0 for j in range(k)] for i in range(k)]
                for idx, (i, j) in enumerate(r1_pairs):
                    R1[i][j] = (mask >> idx) & 1
                R2 = [[1 if i == j else 0 for j in range(k)] for i in range(k)]
                for q in range(k - 1):
                    R2[q][k - 1] = (mask >> (n_r1 + q)) & 1
                M = matmul_f2(matmul_f2(R1, L), R2)
                for i in range(k):
                    for j in range(k):
                        if i > j + 1:
                            assert M[i][j] == 0
                        elif i == j + 1:
                            assert M[i][j] == 1
                assert det_f2(M) == dL
                seen.add(tuple(M[i][j] for i in range(k) for j in range(i, k)))
            assert len(seen) == (1 << n_rand)
        print(
            f"  IK02 bijection k={k}: R_mat={n_rand}, O_mat={n_rand + 1}, "
            f"exact 2^{n_rand} fiber bijection VERIFIED"
        )

    # Symbolic expansion of R1 * L(x) * R2 and exact locality-4 {0x01fe, 0x03fc, 0x3cc3} split
    def mul_sym(P, Q):
        res = set()
        for m1 in P:
            for m2 in Q:
                m = m1 | m2
                if m in res:
                    res.remove(m)
                else:
                    res.add(m)
        return res

    for k in (2, 3, 4, 5, 6, 8, 10):
        R1 = [[set() for _ in range(k)] for _ in range(k)]
        L = [[set() for _ in range(k)] for _ in range(k)]
        R2 = [[set() for _ in range(k)] for _ in range(k)]
        for i in range(k):
            R1[i][i] = {frozenset()}
            R2[i][i] = {frozenset()}
            if i > 0:
                L[i][i - 1] = {frozenset()}
            for j in range(i + 1, k):
                R1[i][j] = {frozenset([f"r_{i}_{j}"])}
            for j in range(i, k):
                L[i][j] = {frozenset([f"x_{i}_{j}"])}
        for q in range(k - 1):
            R2[q][k - 1] = {frozenset([f"t_{q}"])}

        RL = [[set() for _ in range(k)] for _ in range(k)]
        for i in range(k):
            for j in range(k):
                acc = set()
                for p in range(k):
                    if R1[i][p] and L[p][j]:
                        acc ^= mul_sym(R1[i][p], L[p][j])
                RL[i][j] = acc
        M = [[set() for _ in range(k)] for _ in range(k)]
        for i in range(k):
            for j in range(k):
                acc = set()
                for q in range(k):
                    if RL[i][q] and R2[q][j]:
                        acc ^= mul_sym(RL[i][q], R2[q][j])
                M[i][j] = acc

        deg3 = deg2 = total_r_split = 0
        g_01fe = g_03fc = g_3cc3 = g_lin = 0
        for i in range(k):
            for j in range(i, k):
                terms = M[i][j]
                d3 = sum(1 for t in terms if len(t) == 3)
                d2 = sum(1 for t in terms if len(t) == 2)
                d1 = sum(1 for t in terms if len(t) <= 1)
                assert d3 + d2 + d1 == len(terms)
                deg3 += d3
                deg2 += d2
                nonlin = d3 + d2
                if nonlin == 0:
                    if d1 <= 3:
                        r_e = 0
                        if d1 == 3:
                            g_3cc3 += 1
                        else:
                            g_lin += 1
                    else:
                        r_e = d1 - 3
                        g_3cc3 += d1 - 2
                elif nonlin == 1 and d1 <= 1:
                    r_e = 0
                    g_01fe += d3
                    g_03fc += d2
                else:
                    x_gates = max(0, nonlin + d1 - 2)
                    r_e = nonlin + x_gates - 1
                    g_01fe += d3
                    g_03fc += d2
                    g_3cc3 += x_gates
                total_r_split += r_e
        r_mat = k * (k + 1) // 2 - 1
        r_tot = r_mat + total_r_split
        o_tot = g_01fe + g_03fc + g_3cc3 + g_lin
        # Exact closed-form formulas!
        c_k3 = k * (k - 1) * (k - 2) // 6
        c_k2 = k * (k - 1) // 2
        assert deg3 == c_k3
        assert deg2 == c_k3 + 3 * c_k2
        assert r_tot == 4 * c_k3 + 6 * c_k2 + k - 2
        assert o_tot == r_tot + 1
        print(
            f"  AIK06 k={k:2d}: deg3={deg3:3d}, deg2={deg2:3d}, "
            f"R_tot={r_tot:3d}, O_tot={o_tot:3d} "
            f"(01fe={g_01fe:3d}, 03fc={g_03fc:3d}, 3cc3={g_3cc3:3d}, lin={g_lin:2d}), "
            f"N/m < 1 + 1/{r_tot} = {1 + 1 / r_tot:.6f}"
        )

    # Valiant matrix rigidity UV -> strictly NC^0_3 {0x03fc, 0x3cc3} (ZERO 0x01fe!)
    for n in (16, 64, 256, 1024):
        r = n // 4
        s = 2 * n * r
        L = n * n
        r_entry = 2 * r - 3
        m_tot = s + L * r_entry
        N_tot = L * (r_entry + 1)
        assert N_tot - m_tot == L - s
        assert m_tot == n * n * (n - 5) // 2
        exp_val = math.log(N_tot - m_tot) / math.log(m_tot)
        print(
            f"  Valiant UV->NC0_3 n={n:4d} (r={r:3d}): m={m_tot:10d}, "
            f"N={N_tot:10d}, N-m={N_tot - m_tot:7d} = m^{exp_val:.4f}"
        )


# ============================================================================
# PROBE 1B: Goldreich P_5 Linear-Stretch Cryptographic Wall & Forest+Tag Floor
# ============================================================================
def find_biased_subset_forest_tag(m, gates):
    """O(m) BFS on XOR_2 forest + pin tags finding S != empty with exact bias >= 1/4."""
    adj = [[] for _ in range(m)]
    tags = [[] for _ in range(m)]
    for idx, g in enumerate(gates):
        if g[0] == "03fc":
            _, a, b, c, sa, sb, sc, _ = g
            if a == b:
                if sa != sb:
                    tags[c].append(idx)
                elif a == c:
                    return [idx], "CONST"
                else:
                    adj[a].append((c, idx))
                    adj[c].append((a, idx))
            elif a == c or b == c:
                return [idx], "AND_2_rep"
            else:
                tags[c].append(idx)
        else:
            _, a, b, c, dd, sa, sb, sc, _, _ = g
            seen = {}
            zero = False
            for var, pol in ((a, sa), (b, sb), (c, sc)):
                if var in seen:
                    if seen[var] != pol:
                        zero = True
                else:
                    seen[var] = pol
            if zero:
                tags[dd].append(idx)
            elif len(seen) == 1:
                v0 = next(iter(seen))
                if v0 == dd:
                    return [idx], "CONST"
                adj[v0].append((dd, idx))
                adj[dd].append((v0, idx))
            elif dd in seen:
                return [idx], "AND_k_rep"
            else:
                tags[dd].append(idx)

    visited = [False] * m
    parent = [None] * m
    parent_edge = [None] * m
    depth = [0] * m
    for start in range(m):
        if visited[start]:
            continue
        comp_tags = []
        queue = [start]
        visited[start] = True
        while queue:
            u = queue.pop(0)
            for gidx in tags[u]:
                comp_tags.append((u, gidx))
            for v, gidx in adj[u]:
                if not visited[v]:
                    visited[v] = True
                    parent[v] = u
                    parent_edge[v] = gidx
                    depth[v] = depth[u] + 1
                    queue.append(v)
                elif gidx != parent_edge[u]:
                    S = [gidx]
                    x, y = u, v
                    while depth[x] > depth[y]:
                        S.append(parent_edge[x])
                        x = parent[x]
                    while depth[y] > depth[x]:
                        S.append(parent_edge[y])
                        y = parent[y]
                    while x != y:
                        S.append(parent_edge[x])
                        x = parent[x]
                        S.append(parent_edge[y])
                        y = parent[y]
                    return S, "XOR_2_cycle"
        if len(comp_tags) >= 2:
            (u1, g1), (u2, g2) = comp_tags[0], comp_tags[1]
            S = [g1, g2]
            x, y = u1, u2
            while depth[x] > depth[y]:
                S.append(parent_edge[x])
                x = parent[x]
            while depth[y] > depth[x]:
                S.append(parent_edge[y])
                y = parent[y]
            while x != y:
                S.append(parent_edge[x])
                x = parent[x]
                S.append(parent_edge[y])
                y = parent[y]
            return S, "Forest_Tag_pair"
    raise AssertionError("Pigeonhole failed!")


def exact_subset_bias(m, gates, S):
    tot = 0
    for x in range(1 << m):
        par = 0
        for idx in S:
            g = gates[idx]
            if g[0] == "03fc":
                _, a, b, c, sa, sb, sc, so = g
                val = ((((x >> a) & 1) ^ sa) & (((x >> b) & 1) ^ sb)) ^ (
                    ((x >> c) & 1) ^ sc
                ) ^ so
            else:
                _, a, b, c, dd, sa, sb, sc, sd, so = g
                val = (
                    (((x >> a) & 1) ^ sa)
                    & (((x >> b) & 1) ^ sb)
                    & (((x >> c) & 1) ^ sc)
                ) ^ (((x >> dd) & 1) ^ sd) ^ so
            par ^= val
        tot += 1 if par == 0 else -1
    return abs(Fraction(tot, 1 << m))


def run_probe_1b():
    print("\n=== [1B] GOLDREICH P_5 CRYPTOGRAPHIC WALLS (1.5m & 2m) & FOREST+TAG PRG IMPOSSIBILITY ===")
    rng = random.Random(99)
    n, M = 5, 6
    p5_tuples = [tuple(rng.sample(range(n), 5)) for _ in range(M)]

    def eval_p5(x, tuples):
        out = 0
        for i, (a, b, c, d, e) in enumerate(tuples):
            bit = (
                ((x >> a) & 1)
                ^ ((x >> b) & 1)
                ^ ((x >> c) & 1)
                ^ (((x >> d) & 1) & ((x >> e) & 1))
            )
            out |= bit << i
        return out

    # Encoding 1: {0x03fc, 0x6996} -> N = 2M, m = n + M -> N/m -> 2
    half_03fc, half_6996, full_1, p5_img = set(), set(), set(), set()
    for x in range(1 << n):
        gx = eval_p5(x, p5_tuples)
        p5_img.add(gx)
        fiber = set()
        for r in range(1 << M):
            y1 = y2 = 0
            for i, (a, b, c, d, e) in enumerate(p5_tuples):
                ri = (r >> i) & 1
                b1 = (((x >> d) & 1) & ((x >> e) & 1)) ^ ri
                b2 = ((x >> a) & 1) ^ ((x >> b) & 1) ^ ((x >> c) & 1) ^ ri
                y1 |= b1 << i
                y2 |= b2 << i
            assert (y1 ^ y2) == gx
            fiber.add((y1, y2))
            half_03fc.add(y1)
            half_6996.add(y2)
            full_1.add((y1, y2))
        assert len(fiber) == (1 << M)
    assert len(half_03fc) == (1 << M) and len(half_6996) == (1 << M)
    assert len(full_1) == len(p5_img) * (1 << M)
    print(
        f"  ENC 1 {{0x03fc, 0x6996}} (NC0_4, N->2m): n={n}, M={M}, m={n+M}, N={2*M} | "
        f"exact 2^{M}-fiber bijection, BOTH halves 100% surjective ({1<<M}/{1<<M})!"
    )

    # Encoding 2: {0x03fc, 0x3cc3} -> N = 3M, m = n + 2M -> N/m -> 1.5 (strictly NC^0_3!)
    M2 = 4
    p5_t2 = p5_tuples[:M2]
    h_03fc, h_3cc3, full_2, p5_img2 = set(), set(), set(), set()
    for x in range(1 << n):
        gx = eval_p5(x, p5_t2)
        p5_img2.add(gx)
        fiber = set()
        for rs in range(1 << (2 * M2)):
            r = rs & ((1 << M2) - 1)
            s = rs >> M2
            y1 = y2 = y3 = 0
            for i, (a, b, c, d, e) in enumerate(p5_t2):
                ri = (r >> i) & 1
                si = (s >> i) & 1
                b1 = (((x >> d) & 1) & ((x >> e) & 1)) ^ ri
                b2 = ((x >> a) & 1) ^ ri ^ si
                b3 = ((x >> b) & 1) ^ ((x >> c) & 1) ^ si
                y1 |= b1 << i
                y2 |= b2 << i
                y3 |= b3 << i
            assert (y1 ^ y2 ^ y3) == gx
            fiber.add((y1, y2, y3))
            h_03fc.add(y1)
            h_3cc3.add((y2, y3))
            full_2.add((y1, y2, y3))
        assert len(fiber) == (1 << (2 * M2))
    assert len(h_03fc) == (1 << M2) and len(h_3cc3) == (1 << (2 * M2))
    assert len(full_2) == len(p5_img2) * (1 << (2 * M2))
    print(
        f"  ENC 2 {{0x03fc, 0x3cc3}} (NC0_3, N->1.5m): n={n}, M={M2}, m={n+2*M2}, N={3*M2} | "
        f"exact 2^{2*M2}-fiber bijection, BOTH parts 100% surjective!"
    )

    # Forest + Tag PRG impossibility at N = m + 1 (unsigned 0x03fc + arbitrary signed 0x01fe)
    # AND exact 3-gate signed 0x03fc uniform gadget vs N >= 3m + 1 signed theorem!
    rng2 = random.Random(2026)
    min_bias_unsign = Fraction(1)
    min_bias_01fe_signed = Fraction(1)
    for trial in range(12):
        m_ft = 10
        N_ft = m_ft + 1
        gates = []
        for i in range(N_ft):
            if trial < 6:
                # Unsigned 0x03fc (with XOR_2 wire reps) + arbitrary signed 0x01fe!
                if i < 4:
                    a, c = rng2.sample(range(m_ft), 2)
                    gates.append(("03fc", a, a, c, 0, 0, rng2.randint(0, 1), rng2.randint(0, 1)))
                elif i % 2 == 0:
                    a, b, c = rng2.sample(range(m_ft), 3)
                    gates.append(("03fc", a, b, c, 0, 0, rng2.randint(0, 1), rng2.randint(0, 1)))
                else:
                    a, b, c, dd = rng2.sample(range(m_ft), 4)
                    gates.append(("01fe", a, b, c, dd, rng2.randint(0, 1), rng2.randint(0, 1), rng2.randint(0, 1), rng2.randint(0, 1), rng2.randint(0, 1)))
            else:
                # Pure arbitrarily signed 0x01fe (distinct wires) -> universal bias >= 1/2!
                a, b, c, dd = rng2.sample(range(m_ft), 4)
                gates.append(("01fe", a, b, c, dd, rng2.randint(0, 1), rng2.randint(0, 1), rng2.randint(0, 1), rng2.randint(0, 1), rng2.randint(0, 1)))
        S, _ = find_biased_subset_forest_tag(m_ft, gates)
        bias = exact_subset_bias(m_ft, gates, S)
        if trial < 6:
            assert bias >= Fraction(1, 4), f"Unsigned mix bias < 1/4: {bias}"
            min_bias_unsign = min(min_bias_unsign, bias)
        else:
            assert bias >= Fraction(1, 2), f"Signed 0x01fe bias < 1/2: {bias}"
            min_bias_01fe_signed = min(min_bias_01fe_signed, bias)

    # Verify the 3-gate signed 0x03fc uniform gadget (x1 x2 ^ x0, ~x1 x3 ^ x0, ~x1 ~x3 ^ x0) is 100% uniform on {0,1}^3!
    gadget_counts = [0] * 8
    for x in range(1 << 4):
        x0, x1, x2, x3 = x & 1, (x >> 1) & 1, (x >> 2) & 1, (x >> 3) & 1
        y1 = (x1 & x2) ^ x0
        y2 = ((1 ^ x1) & x3) ^ x0
        y3 = ((1 ^ x1) & (1 ^ x3)) ^ x0
        gadget_counts[y1 | (y2 << 1) | (y3 << 2)] += 1
    assert all(cnt == 2 for cnt in gadget_counts), f"3-gate gadget not uniform: {gadget_counts}"

    # Verify N >= 3m + 1 signed 0x03fc theorem: 4 gates on same pin ALWAYS yield 2-bit bias >= 1/4 or 4-bit bias = 1!
    for trial in range(10):
        m_s = 6
        N_s = 3 * m_s + 1
        gates_s = [
            ("03fc", *rng2.sample(range(m_s), 3), rng2.randint(0, 1), rng2.randint(0, 1), rng2.randint(0, 1), rng2.randint(0, 1))
            for _ in range(N_s)
        ]
        # Find a pin with >= 4 gates
        by_pin = [[] for _ in range(m_s)]
        for idx, g in enumerate(gates_s):
            by_pin[g[3]].append(idx)
        quad = next(lst[:4] for lst in by_pin if len(lst) >= 4)
        best_b = Fraction(0)
        for i in range(4):
            for j in range(i + 1, 4):
                best_b = max(best_b, exact_subset_bias(m_s, gates_s, [quad[i], quad[j]]))
        best_b = max(best_b, exact_subset_bias(m_s, gates_s, quad))
        assert best_b >= Fraction(1, 4)

    print(
        f"  PRG Impossibility Trichotomy VERIFIED:\n"
        f"    - Pure signed 0x01fe at N=m+1: min exact 2-bit bias = {min_bias_01fe_signed} (>= 1/2)\n"
        f"    - Unsigned 0x03fc + signed 0x01fe (+reps) at N=m+1: min Forest+Tag bias = {min_bias_unsign} (>= 1/4)\n"
        f"    - Signed 0x03fc 3-gate uniform gadget: counts={gadget_counts} (100% uniform, 0 bias on all 7 subsets!)\n"
        f"    - Arbitrary signed 0x03fc at N=3m+1 (10 trials): 4-pin Pigeonhole bias >= 1/4 (or 4-bit = 1)!"
    )


# ============================================================================
# PROBE 2A: Exact Pure-Q SOS Certificates (Arbitrary-Order 1-Pass: 19, 33, 54)
# ============================================================================
def build_arb_poly_q(k, alpha_q, u0_q, lam_q):
    tmax = 2 * k - 3
    B1 = alpha_q / 2 + Fraction(1, 2) / alpha_q
    B2 = alpha_q / 2 + Fraction(tmax * tmax, 2) / alpha_q
    rho = max(B1, B2 / tmax)
    margin = Fraction(1) - u0_q * rho
    assert margin > 0
    C_exact = lam_q / (u0_q * margin)
    D1 = [Fraction(1), Fraction(1), Fraction(1)]
    D2 = [Fraction(1), Fraction(2), Fraction(3), Fraction(2)]
    qD1_sq = [Fraction(0)] + poly_mul_q(D1, D1)
    Nc = [Fraction(0), Fraction(1), Fraction(1)]
    polys = {}
    for tv, Bt in ((1, B1), (tmax, B2)):
        const_part = u0_q * Bt - Fraction(tv) + margin
        assert const_part <= 0
        inner = poly_add_q([const_part * x for x in D1], [Bt * x for x in Nc])
        rhs = poly_mul_q(inner, D2)
        polys[tv] = poly_add_q([lam_q * x for x in qD1_sq], [-x for x in rhs])
    return C_exact, margin, polys


def verify_sos_deg5_exact(P, mode, cert):
    """Explicitly expand and check exact polynomial equality P(q) == RHS(q) >= 0 on q >= 0."""
    a0, a1, a2, a3, a4, a5 = P
    assert a0 >= 0 and a1 >= 0 and a2 >= 0 and a3 >= 0 and a5 > 0
    if mode == "q3_quad_sos":
        A, shift, rem = cert
        assert A > 0 and rem >= 0
        # Check A*(q + shift)^2 + rem == a5*q^2 + a4*q + a3
        assert A == a5
        assert 2 * A * shift == a4
        assert A * shift * shift + rem == a3
    elif mode == "cubic_amgm_plus_q3_sos":
        c2, t, A, shift, rem = cert
        assert c2 > 0 and t > 0 and A > 0 and rem >= 0
        # Expand c2 * q^2 * (q - t)^2 * (2 q + t) = c2 * (t^3 q^2 - 3 t q^4 + 2 q^5)
        assert a2 - c2 * (t ** 3) >= 0
        a4_rem = a4 + 3 * c2 * t
        a5_rem = a5 - 2 * c2
        assert A == a5_rem
        assert 2 * A * shift == a4_rem
        assert A * shift * shift + rem == a3
    else:
        raise AssertionError("Unknown SOS mode")


def run_probe_2a():
    print("\n=== [2A] PURE-Q ARBITRARY-ORDER 1-PASS SOS CERTIFICATES (ZERO GATE SEARCH!) ===")
    # Verify exact 1-line rational formula c(q) = (q+q^2)/(1+q+q^2) identity symbolically:
    # c(q)/(1 - c(q)^2) - q = q^4 / (1 + 2q + 2q^2) >= 0 for all q >= 0!
    D1 = [Fraction(1), Fraction(1), Fraction(1)]
    Nc = [Fraction(0), Fraction(1), Fraction(1)]
    # Numerator of c/(1-c^2) - q = Nc*D1 - q*(D1^2 - Nc^2)
    denom_1mc2 = poly_add_q(poly_mul_q(D1, D1), [-x for x in poly_mul_q(Nc, Nc)])
    assert denom_1mc2 == [Fraction(1), Fraction(2), Fraction(2), Fraction(0), Fraction(0)]
    diff_num = poly_add_q(poly_mul_q(Nc, D1), [-x for x in ([Fraction(0)] + denom_1mc2[:3])])
    assert diff_num == [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1)]
    print("  Verified exact identity: c(q)/(1 - c(q)^2) - q == q^4 / (1 + 2q + 2q^2) >= 0!")

    cases = [
        (
            3, "0x03fc (N>=19(m+1))", Fraction(5, 2), Fraction(7, 25), Fraction(31, 10),
            {
                1: ("q3_quad_sos", (Fraction(1, 5), Fraction(-21, 8), Fraction(43, 64))),
                3: ("q3_quad_sos", (Fraction(13, 125), Fraction(-645, 104), Fraction(95031, 104000))),
            },
        ),
        (
            4, "0x01fe (N>=33(m+1))", Fraction(7, 2), Fraction(1, 5), Fraction(41, 10),
            {
                1: ("q3_quad_sos", (Fraction(11, 35), Fraction(-177, 88), Fraction(38543, 24640))),
                5: (
                    "cubic_amgm_plus_q3_sos",
                    (
                        Fraction(32243, 2800000),
                        Fraction(10, 1),
                        Fraction(87757, 1400000),
                        Fraction(-2086355, 175514),
                        Fraction(249, 28) - Fraction(87757, 1400000) * (Fraction(-2086355, 175514) ** 2),
                    ),
                ),
            },
        ),
        (
            5, "AND_4^x5 (N>=54(m+1))", Fraction(9, 2), Fraction(4, 25), Fraction(53, 10),
            {
                1: ("q3_quad_sos", (Fraction(26, 45), Fraction(-217, 208), Fraction(86501, 24960))),
                7: ("q3_quad_sos", (Fraction(46, 225), Fraction(-1925, 368), Fraction(578511, 73600))),
            },
        ),
    ]
    for k, name, aq, u0q, lq, certs in cases:
        C_ex, _, polys = build_arb_poly_q(k, aq, u0q, lq)
        for tv, (mode, cert) in certs.items():
            verify_sos_deg5_exact(polys[tv], mode, cert)
        t73 = 54 * (2 * k - 3) ** 2
        print(
            f"  {name:22s}: a={aq}, u0={u0q}, lam={lq} => C = {C_ex} = {float(C_ex):.4f} "
            f"(< {math.ceil(C_ex)}, {t73 / math.ceil(C_ex):.2f}x vs Track 73!) — SOS EXACT!"
        )

    # Exact heterogeneous mixture dominance F_3(c) <= F_4(c) on ALL c in [0, 1]
    for label, a3, a4, u0 in (
        ("Arb-Order 33(m+1)", Fraction(5, 2), Fraction(7, 2), Fraction(1, 5)),
        ("1-Block   20(m+1)", Fraction(2, 1), Fraction(14, 5), Fraction(13, 50)),
        ("2-Block   17(m+1)", Fraction(9, 5), Fraction(11, 4), Fraction(27, 100)),
        ("3-Block   16(m+1)", Fraction(9, 5), Fraction(11, 4), Fraction(27, 100)),
    ):
        B1_3, B2_3 = a3 / 2 + Fraction(1, 2) / a3, a3 / 2 + Fraction(9, 2) / a3
        B1_4, B2_4 = a4 / 2 + Fraction(1, 2) / a4, a4 / 2 + Fraction(25, 2) / a4
        ck3 = Fraction(2) / (B2_3 - B1_3) - u0
        ck4 = Fraction(4) / (B2_4 - B1_4) - u0
        pts = [Fraction(0), Fraction(1)] + [x for x in (ck3, ck4) if 0 <= x <= 1]
        for c in pts:
            assert max((u0 + c) * B1_3 - 1, (u0 + c) * B2_3 - 3) <= max(
                (u0 + c) * B1_4 - 1, (u0 + c) * B2_4 - 5
            )
        print(f"  Heterogeneous dominance F_3(c) <= F_4(c) on [0,1] ({label}): EXACT!")


# ============================================================================
# PROBE 2B: Pure-Q All-d>=1 Continuous-Domination Certificates (1-, 2-, 3-Block!)
# ============================================================================
def rat_c_upper(q_frac):
    """Exact pure-Q certified rational c in (0, 1) with c/(1-c^2) >= q_frac."""
    if q_frac <= 0:
        return Fraction(0)
    qf = float(q_frac)
    cf = (-1.0 + math.sqrt(1.0 + 4.0 * qf * qf)) / (2.0 * qf)
    M = 100000
    num = min(M - 1, max(1, math.ceil(cf * M)))
    c = Fraction(num, M)
    while c / (1 - c * c) < q_frac:
        num += 1
        c = Fraction(num, M)
    assert c / (1 - c * c) >= q_frac
    return c


def pure_q_block_ub(x_lo, x_hi, cap_p, budget_p, B1, B2, u0, tmax, n_bins):
    w = (x_hi - x_lo) / n_bins
    f0 = max(u0 * B1 - 1, u0 * B2 - tmax)
    if cap_p <= 0 or budget_p <= 0:
        return (x_hi - x_lo) * f0
    rem = budget_p
    tot = Fraction(0)
    for j in range(n_bins):
        a_j = x_lo + j * w
        if rem <= 0:
            tot += (n_bins - j) * w * f0
            break
        if a_j == 0:
            y_cap = Fraction(1, 2)
        else:
            c_hi = rat_c_upper(cap_p / a_j)
            y_cap = c_hi / (1 + c_hi)
        max_take = y_cap * w
        if rem >= max_take:
            rem -= max_take
            c_val = y_cap / (1 - y_cap)
            tot += w * max((u0 + c_val) * B1 - 1, (u0 + c_val) * B2 - tmax)
        else:
            w_fill = rem / y_cap
            c_val = y_cap / (1 - y_cap)
            tot += w_fill * max((u0 + c_val) * B1 - 1, (u0 + c_val) * B2 - tmax) + (
                w - w_fill
            ) * f0
            rem = Fraction(0)
    return tot


def certify_3block_pure_q(k, C_int, s1, s2, aq, u0q, nbins, Mb):
    tmax = 2 * k - 3
    B1 = aq / 2 + Fraction(1, 2) / aq
    B2 = aq / 2 + Fraction(tmax * tmax, 2) / aq
    B = Fraction(1) / u0q
    h = B / Mb
    K3 = [
        pure_q_block_ub(Fraction(s2), Fraction(C_int), B, min(B, (r3 + 1) * h), B1, B2, u0q, tmax, nbins)
        for r3 in range(Mb + 1)
    ]
    K1 = [
        pure_q_block_ub(Fraction(0), Fraction(s1), rem * h, rem * h, B1, B2, u0q, tmax, nbins)
        for rem in range(Mb + 1)
    ]
    K2_cache = {}
    worst = Fraction(-10**9)
    for r3 in range(Mb + 1):
        for r2 in range(Mb + 1 - r3):
            if r3 + r2 == Mb:
                v3 = pure_q_block_ub(Fraction(s2), Fraction(C_int), B, r3 * h, B1, B2, u0q, tmax, nbins)
                key2 = (Mb - r3, r2)
                if key2 not in K2_cache:
                    K2_cache[key2] = pure_q_block_ub(
                        Fraction(s1), Fraction(s2), (Mb - r3) * h, r2 * h, B1, B2, u0q, tmax, nbins
                    )
                ub = v3 + K2_cache[key2] + K1[0]
            else:
                cap2 = Mb - r3
                bud2 = min(cap2, r2 + 1)
                key2 = (cap2, bud2)
                if key2 not in K2_cache:
                    K2_cache[key2] = pure_q_block_ub(
                        Fraction(s1), Fraction(s2), cap2 * h, bud2 * h, B1, B2, u0q, tmax, nbins
                    )
                ub = K3[r3] + K2_cache[key2] + K1[Mb - r3 - r2]
            if ub > worst:
                worst = ub
    return worst


def run_probe_2b():
    print("\n=== [2B] PURE-Q ALL-d>=1 KARAMATA CERTIFICATES (1-BLOCK, 2-BLOCK, & SINGLE-DIGIT 3-BLOCK!) ===")
    # 1-Block Karamata (ALL d >= 1!)
    for k, name, C_int, aq, u0q, nbins in (
        (3, "1-Block 0x03fc  12(m+1)", 12, Fraction(2, 1), Fraction(1, 3), 240),
        (4, "1-Block 0x01fe  20(m+1)", 20, Fraction(14, 5), Fraction(13, 50), 1000),
        (5, "1-Block AND4^x5 32(m+1)", 32, Fraction(7, 2), Fraction(11, 50), 640),
    ):
        tmax = 2 * k - 3
        B1 = aq / 2 + Fraction(1, 2) / aq
        B2 = aq / 2 + Fraction(tmax * tmax, 2) / aq
        val = pure_q_block_ub(
            Fraction(0), Fraction(C_int), Fraction(1) / u0q, Fraction(1) / u0q, B1, B2, u0q, tmax, nbins
        )
        assert val < 0
        print(f"  {name}: PURE-Q upper/d = {float(val):+.6f} < 0 CERTIFIED FOR ALL m >= 0!")

    # 2-Block Karamata (ALL d >= 1!)
    for k, name, C_int, s_int, aq, u0q, nbins, Mb in (
        (3, "2-Block 0x03fc  10(m+1)", 10, 2, Fraction(9, 5), Fraction(9, 25), 160, 80),
        (4, "2-Block 0x01fe  17(m+1)", 17, 3, Fraction(11, 4), Fraction(27, 100), 170, 80),
    ):
        tmax = 2 * k - 3
        B1 = aq / 2 + Fraction(1, 2) / aq
        B2 = aq / 2 + Fraction(tmax * tmax, 2) / aq
        B_tot = Fraction(1) / u0q
        K_hi = [
            pure_q_block_ub(Fraction(s_int), Fraction(C_int), B_tot, B_tot * Fraction(r, Mb), B1, B2, u0q, tmax, nbins)
            for r in range(Mb + 1)
        ]
        K_lo = [
            pure_q_block_ub(Fraction(0), Fraction(s_int), B_tot * Fraction(Mb - r, Mb), B_tot * Fraction(Mb - r, Mb), B1, B2, u0q, tmax, nbins)
            for r in range(Mb + 1)
        ]
        worst = max(K_hi[r + 1] + K_lo[r] for r in range(Mb))
        assert worst < 0
        print(f"  {name} (split s={s_int}d): PURE-Q max/d = {float(worst):+.6f} < 0 CERTIFIED FOR ALL m >= 0!")

    # 3-Block Karamata -> SINGLE-DIGIT 9(m+1) on 0x03fc (54.0x vs Track 73!) & 16(m+1) on 0x01fe (84.4x!)
    for k, name, C_int, s1, s2, aq, u0q, nbins, Mb in (
        (3, "3-Block 0x03fc   9(m+1)", 9, 1, 3, Fraction(9, 5), Fraction(9, 25), 140, 80),
        (4, "3-Block 0x01fe  16(m+1)", 16, 2, 5, Fraction(11, 4), Fraction(27, 100), 80, 48),
    ):
        worst = certify_3block_pure_q(k, C_int, s1, s2, aq, u0q, nbins, Mb)
        assert worst < 0, f"3-block failed for {name}: {float(worst)}"
        t73 = 54 * (2 * k - 3) ** 2
        print(
            f"  {name} (splits s=({s1}d,{s2}d), a={aq}, u0={u0q}): PURE-Q max/d = {float(worst):+.6f} < 0 "
            f"CERTIFIED FOR ALL m >= 0 ({t73 / C_int:.2f}x vs Track 73!)!"
        )

    # Non-constructive MSS baseline formula check: ceil(2 / (sqrt(1 + 1/rho*) - 1)^2)
    mss_str = []
    for k in (3, 4, 5, 6):
        rho_star = (k - 1) / math.sqrt(2 * k - 3)
        c_star = 1.0 / rho_star
        C_mss = math.ceil(2.0 / ((math.sqrt(1.0 + c_star) - 1.0) ** 2))
        mss_str.append(f"k={k}:{C_mss}")
    print(f"  Non-constructive MSS O(k*m) comparison: {', '.join(mss_str)} (Pure-Q beats MSS at k=3,4!)")


# ============================================================================
# PROBE 2C: Live Exact Rational Q-LDL^T + Exhaustive 0 / 2^m Runs!
# ============================================================================
def run_live_exact_bss(m, gates, k_list, alpha_map, u0_q, mode="greedy", M_denom=500, verify_stepwise_q=False):
    """Run arbitrary-order or greedy min-q_i shrinking-potential BSS in pure Python,
    then certify S_N > 0 over exact Fraction Q-LDL^T, deterministic z-margin <= 0,
    and exhaustive 0 / 2^m hits! Optionally verifies EVERY SINGLE STEP over Fraction."""
    d = m + 1
    N = len(gates)
    u_q, v_q = [], []
    u_f, v_f = [], []
    for g, ka in zip(gates, k_list):
        u = [Fraction(0)] * d
        v = [Fraction(0)] * d
        v[0] = Fraction(ka - 2)
        if ka == 3:
            a, b, c_idx = g
            u[c_idx + 1] = Fraction(1)
            v[a + 1] += 1
            v[b + 1] += 1
        else:
            a, b, c_idx, dd = g
            u[dd + 1] = Fraction(1)
            v[a + 1] += 1
            v[b + 1] += 1
            v[c_idx + 1] += 1
        u_q.append(u)
        v_q.append(v)
        u_f.append([float(x) for x in u])
        v_f.append([float(x) for x in v])

    eps_q = Fraction(1, 1000 * d)
    signs = [0] * N
    c_qs = [Fraction(0)] * N

    if verify_stepwise_q:
        # 100% step-by-step exact Fraction execution (with rounded rational c_i in (1/M_denom)Z)!
        D_rem = [[Fraction(0)] * d for _ in range(d)]
        for i in range(N):
            aq = alpha_map[k_list[i]]
            u, v = u_q[i], v_q[i]
            for r in range(d):
                for s in range(d):
                    D_rem[r][s] += (aq * u[r] * u[s] + v[r] * v[s] / aq) / 2
        S = [[u0_q * (D_rem[r][s] + (eps_q if r == s else Fraction(0))) for s in range(d)] for r in range(d)]
        Sinv = mat_inv_generic(S, Fraction(1), Fraction(0))
        psi = sum(D_rem[r][s] * Sinv[s][r] for r in range(d) for s in range(d))
        psi0 = psi
        drops_sum = Fraction(0)
        unused = list(range(N))
        for _ in range(N):
            if mode == "greedy":
                best_i = None
                best_q = None
                for i in unused:
                    aq = alpha_map[k_list[i]]
                    u, v = u_q[i], v_q[i]
                    uQu = sum(u[r] * Sinv[r][s] * u[s] for r in range(d) for s in range(d) if u[r] and u[s])
                    vQv = sum(v[r] * Sinv[r][s] * v[s] for r in range(d) for s in range(d) if v[r] and v[s])
                    qi = (aq * uQu + vQv / aq) / 2
                    if best_q is None or qi < best_q:
                        best_q, best_i = qi, i
                i = best_i
                unused.remove(i)
            else:
                i = unused.pop(0)
                aq = alpha_map[k_list[i]]
                u, v = u_q[i], v_q[i]
                uQu = sum(u[r] * Sinv[r][s] * u[s] for r in range(d) for s in range(d) if u[r] and u[s])
                vQv = sum(v[r] * Sinv[r][s] * v[s] for r in range(d) for s in range(d) if v[r] and v[s])
                best_q = (aq * uQu + vQv / aq) / 2
            c_q = rat_c_upper(best_q)
            c_qs[i] = c_q
            aq = alpha_map[k_list[i]]
            u, v = u_q[i], v_q[i]
            B = [[(aq * u[r] * u[s] + v[r] * v[s] / aq) / 2 for s in range(d)] for r in range(d)]
            E = [[(u[r] * v[s] + v[r] * u[s]) / 2 for s in range(d)] for r in range(d)]
            Sp = [[S[r][s] + c_q * B[r][s] - E[r][s] for s in range(d)] for r in range(d)]
            Sm = [[S[r][s] + c_q * B[r][s] + E[r][s] for s in range(d)] for r in range(d)]
            Sinv_p = mat_inv_generic(Sp, Fraction(1), Fraction(0))
            Sinv_m = mat_inv_generic(Sm, Fraction(1), Fraction(0))
            tr_p = sum(D_rem[r][s] * Sinv_p[s][r] for r in range(d) for s in range(d))
            tr_m = sum(D_rem[r][s] * Sinv_m[s][r] for r in range(d) for s in range(d))
            assert min(tr_p, tr_m) <= psi, "Exact rational monotonicity failed!"
            if tr_p <= tr_m:
                S, Sinv, signs[i] = Sp, Sinv_p, 1
            else:
                S, Sinv, signs[i] = Sm, Sinv_m, -1
            D_rem = [[D_rem[r][s] - B[r][s] for s in range(d)] for r in range(d)]
            psi_new = sum(D_rem[r][s] * Sinv[s][r] for r in range(d) for s in range(d))
            drop_lb = best_q / (1 + (1 + c_q) * best_q)
            assert psi - psi_new >= drop_lb, "Exact rational drop bound failed!"
            psi = psi_new
            drops_sum += drop_lb
        assert drops_sum <= psi0
    else:
        # Fast float Woodbury selection + 100% EXACT Fraction S_N & Q-LDL^T certification!
        D_rem = [[0.0] * d for _ in range(d)]
        for i in range(N):
            af = float(alpha_map[k_list[i]])
            u, v = u_f[i], v_f[i]
            for r in range(d):
                if u[r] == 0.0 and v[r] == 0.0:
                    continue
                for s in range(d):
                    if u[s] == 0.0 and v[s] == 0.0:
                        continue
                    D_rem[r][s] += 0.5 * (af * u[r] * u[s] + (v[r] * v[s]) / af)
        u0_f = float(u0_q)
        eps_f = float(eps_q)
        S0 = [[u0_f * (D_rem[r][s] + (eps_f if r == s else 0.0)) for s in range(d)] for r in range(d)]
        Q = mat_inv_generic(S0, 1.0, 0.0)
        unused = list(range(N))
        for _ in range(N):
            if mode == "greedy":
                best_i = None
                best_q = 1e99
                for i in unused:
                    qi = trace_quad_f(Q, u_f[i], v_f[i], float(alpha_map[k_list[i]]))
                    if qi < best_q:
                        best_q, best_i = qi, i
                i = best_i
                unused.remove(i)
            else:
                i = unused.pop(0)
                best_q = trace_quad_f(Q, u_f[i], v_f[i], float(alpha_map[k_list[i]]))
            q_safe = max(0.0, best_q) * (1.0 + 1e-8) + 1e-12
            if mode == "arbitrary":
                c_raw = (q_safe + q_safe * q_safe) / (1.0 + q_safe + q_safe * q_safe)
            else:
                c_raw = (-1.0 + math.sqrt(1.0 + 4.0 * q_safe * q_safe)) / (2.0 * q_safe)
            num_c = min(M_denom - 1, math.ceil(c_raw * M_denom))
            c_q = Fraction(num_c, M_denom)
            c_qs[i] = c_q
            af = float(alpha_map[k_list[i]])
            Qp, ok_p = rank2_woodbury_inv_f(Q, u_f[i], v_f[i], af, float(c_q), 1)
            Qm, ok_m = rank2_woodbury_inv_f(Q, u_f[i], v_f[i], af, float(c_q), -1)
            assert ok_p and ok_m
            tr_p = sum(D_rem[r][s] * Qp[s][r] for r in range(d) for s in range(d))
            tr_m = sum(D_rem[r][s] * Qm[s][r] for r in range(d) for s in range(d))
            if tr_p <= tr_m:
                Q, signs[i] = Qp, 1
            else:
                Q, signs[i] = Qm, -1
            u, v = u_f[i], v_f[i]
            for r in range(d):
                if u[r] == 0.0 and v[r] == 0.0:
                    continue
                for s in range(d):
                    if u[s] == 0.0 and v[s] == 0.0:
                        continue
                    D_rem[r][s] -= 0.5 * (af * u[r] * u[s] + (v[r] * v[s]) / af)

    # 100% EXACT RATIONAL S_N ASSEMBLY + Q-LDL^T CERTIFICATION + DETERMINISTIC MARGIN!
    S_exact = [[u0_q * eps_q if r == s else Fraction(0) for s in range(d)] for r in range(d)]
    total_rhs_z = u0_q * eps_q * d
    for i in range(N):
        ka = k_list[i]
        aq = alpha_map[ka]
        u, v = u_q[i], v_q[i]
        w_b = u0_q + c_qs[i]
        sgn = signs[i]
        for r in range(d):
            if u[r] == 0 and v[r] == 0:
                continue
            for s in range(d):
                if u[s] == 0 and v[s] == 0:
                    continue
                b_rs = (aq * u[r] * u[s] + v[r] * v[s] / aq) / 2
                e_rs = (u[r] * v[s] + v[r] * u[s]) / 2
                S_exact[r][s] += w_b * b_rs - sgn * e_rs
        tmax = 2 * ka - 3
        B1 = aq / 2 + Fraction(1, 2) / aq
        B2 = aq / 2 + Fraction(tmax * tmax, 2) / aq
        total_rhs_z += max(w_b * B1 - 1, w_b * B2 - tmax)

    is_pd, _ = q_ldlt_posdef(S_exact)
    assert is_pd, "EXACT Q-LDL^T FAILED!"
    assert total_rhs_z <= 0, f"Deterministic z-certificate failed: {float(total_rhs_z)}"

    # Exhaustive 0 / 2^m verification!
    hits = 0
    for x in range(1 << m):
        ok = True
        for i, (g, ka) in enumerate(zip(gates, k_list)):
            if ka == 3:
                a, b, c_idx = g
                val = (((x >> a) & 1) & ((x >> b) & 1)) ^ ((x >> c_idx) & 1)
            else:
                a, b, c_idx, dd = g
                val = (((x >> a) & 1) & ((x >> b) & 1) & ((x >> c_idx) & 1)) ^ ((x >> dd) & 1)
            if val != (0 if signs[i] == 1 else 1):
                ok = False
                break
        if ok:
            hits += 1
    assert hits == 0, f"Found {hits} hits!"
    return float(total_rhs_z), float(max(c_qs)), hits


def run_probe_2c():
    print("\n=== [2C] LIVE EXACT RATIONAL Q-LDL^T + EXHAUSTIVE 0 / 2^m VERIFICATION ===")
    rng = random.Random(1337)

    # 1. 100% step-by-step exact Fraction run on m=5, N=9*(5+1)=54 (verifying EVERY step over Q!)
    m0 = 5
    N0 = 9 * (m0 + 1)
    g0 = [tuple(rng.sample(range(m0), 3)) for _ in range(N0)]
    cert0, cmax0, hits0 = run_live_exact_bss(
        m0, g0, [3] * N0, {3: Fraction(9, 5)}, Fraction(9, 25), mode="greedy", verify_stepwise_q=True
    )
    print(
        f"  [STEPWISE-EXACT-Q] 0x03fc m={m0:2d}, N={N0:3d} ( 9(m+1)): "
        f"every step exact Q, Q-LDL^T=PASS, cert={cert0:+.3f}<=0, cmax={cmax0:.3f}, HITS={hits0}/{1<<m0}"
    )

    # 2. Pure 0x03fc at 9(m+1) (random & adversarial) and 19(m+1) (arbitrary order!) for m=10, 12
    for m in (10, 12):
        N = 9 * (m + 1)
        gates = [tuple(rng.sample(range(m), 3)) for _ in range(N)]
        cert, cmax, hits = run_live_exact_bss(m, gates, [3] * N, {3: Fraction(9, 5)}, Fraction(9, 25), mode="greedy")
        print(
            f"  [Q-LDL^T GREEDY]   0x03fc rand m={m:2d}, N={N:3d} ( 9(m+1)): "
            f"Q-LDL^T=PASS, cert={cert:+.3f}<=0, cmax={cmax:.3f}, HITS={hits}/{1<<m}"
        )

    m = 10
    N = 9 * (m + 1)
    adv_03fc = [(i % m, (i + 1) % m, 0) for i in range(N // 2)] + [
        (i % m, (i + 2) % m, (i + 3) % m) for i in range(N - N // 2)
    ]
    cert, cmax, hits = run_live_exact_bss(m, adv_03fc, [3] * N, {3: Fraction(9, 5)}, Fraction(9, 25), mode="greedy")
    print(
        f"  [Q-LDL^T GREEDY]   0x03fc ADV  m={m:2d}, N={N:3d} ( 9(m+1)): "
        f"Q-LDL^T=PASS, cert={cert:+.3f}<=0, cmax={cmax:.3f}, HITS={hits}/{1<<m}"
    )

    N_arb3 = 19 * (m + 1)
    g_arb3 = [tuple(rng.sample(range(m), 3)) for _ in range(N_arb3)]
    cert, cmax, hits = run_live_exact_bss(m, g_arb3, [3] * N_arb3, {3: Fraction(5, 2)}, Fraction(7, 25), mode="arbitrary")
    print(
        f"  [Q-LDL^T ARB-ORD]  0x03fc rand m={m:2d}, N={N_arb3:3d} (19(m+1)): "
        f"Q-LDL^T=PASS, cert={cert:+.3f}<=0, cmax={cmax:.3f}, HITS={hits}/{1<<m}"
    )

    # 3. Pure 0x01fe at 16(m+1) (greedy) & 33(m+1) (arbitrary order) for m=10, 12
    for m in (10, 12):
        N = 16 * (m + 1)
        gates = [tuple(rng.sample(range(m), 4)) for _ in range(N)]
        cert, cmax, hits = run_live_exact_bss(m, gates, [4] * N, {4: Fraction(11, 4)}, Fraction(27, 100), mode="greedy")
        print(
            f"  [Q-LDL^T GREEDY]   0x01fe rand m={m:2d}, N={N:3d} (16(m+1)): "
            f"Q-LDL^T=PASS, cert={cert:+.3f}<=0, cmax={cmax:.3f}, HITS={hits}/{1<<m}"
        )

    m = 10
    N_arb4 = 33 * (m + 1)
    g_arb4 = [tuple(rng.sample(range(m), 4)) for _ in range(N_arb4)]
    cert, cmax, hits = run_live_exact_bss(m, g_arb4, [4] * N_arb4, {4: Fraction(7, 2)}, Fraction(1, 5), mode="arbitrary")
    print(
        f"  [Q-LDL^T ARB-ORD]  0x01fe rand m={m:2d}, N={N_arb4:3d} (33(m+1)): "
        f"Q-LDL^T=PASS, cert={cert:+.3f}<=0, cmax={cmax:.3f}, HITS={hits}/{1<<m}"
    )

    # 4. Heterogeneous {0x03fc, 0x01fe} mixture at 16(m+1)!
    N_mix = 16 * (m + 1)
    g_mix = [tuple(rng.sample(range(m), 3 if i % 2 == 0 else 4)) for i in range(N_mix)]
    k_mix = [3 if i % 2 == 0 else 4 for i in range(N_mix)]
    cert, cmax, hits = run_live_exact_bss(
        m, g_mix, k_mix, {3: Fraction(9, 5), 4: Fraction(11, 4)}, Fraction(27, 100), mode="greedy"
    )
    print(
        f"  [Q-LDL^T GREEDY]   MIX 03fc+01fe m={m:2d}, N={N_mix:3d} (16(m+1)): "
        f"Q-LDL^T=PASS, cert={cert:+.3f}<=0, cmax={cmax:.3f}, HITS={hits}/{1<<m}"
    )


# ============================================================================
# PROBE 3: Structural Autopsies (Single-Pin K_3 Surjectivity vs C_4 Avoidance,
#          Monotone Collapse of Unsigned Tseitin vs Signed ~a&b^c, & Peeling)
# ============================================================================
def run_probe_3():
    print("\n=== [3] STRUCTURAL AUTOPSIES: 1-PIN K_3 vs C_4 & SIGNED TSEITIN NON-MONOTONICITY ===")
    # 1. Exact surjectivity of 1-pin K_3 (m=4, N=3) vs exact avoidance of 1-pin C_4 (m=5, N=4)
    img_k3 = set()
    for x in range(1 << 4):
        x0, x1, x2, x3 = (x & 1), (x >> 1) & 1, (x >> 2) & 1, (x >> 3) & 1
        img_k3.add(((x1 & x2) ^ x0, (x2 & x3) ^ x0, (x3 & x1) ^ x0))
    assert len(img_k3) == 8

    img_c4 = set()
    for x in range(1 << 5):
        x0, x1, x2, x3, x4 = (x & 1), (x >> 1) & 1, (x >> 2) & 1, (x >> 3) & 1, (x >> 4) & 1
        img_c4.add(((x1 & x2) ^ x0, (x2 & x3) ^ x0, (x3 & x4) ^ x0, (x4 & x1) ^ x0))
    missed_c4 = sorted(set((a, b, c, d) for a in (0, 1) for b in (0, 1) for c in (0, 1) for d in (0, 1)) - img_c4)
    assert missed_c4 == [(0, 1, 0, 1), (1, 0, 1, 0)]
    # Exact pure-Q spectral certificate for 1-pin C_4 avoiding y = (1, 0, 1, 0) on V = Im(sum B_i)!
    # On 1-pin C_4, u = e_{x0} and v_1=1+z1+z2, v_2=1+z2+z3, v_3=1+z3+z4, v_4=1+z4+z1.
    # For y = (1, 0, 1, 0) -> signs s = (-1, +1, -1, +1), sum s_i E_i = e_{x0} * (-v1 + v2 - v3 + v4)^T / 2 + sym == 0!!
    # WHOA! -v1 + v2 - v3 + v4 = -(1+e1+e2) + (1+e2+e3) - (1+e3+e4) + (1+e4+e1) == 0 IDENTICALLY!!
    # So sum_{i=1}^4 s_i Q_i(z) == 0 IDENTICALLY FOR EVERY z in {+-1}^5, proving y=(1,0,1,0) is avoided in 1 line!
    for x in range(1 << 5):
        z = [1 - 2 * ((x >> k) & 1) for k in range(5)]
        qs = [
            z[0] * (1 + z[1] + z[2]),
            z[0] * (1 + z[2] + z[3]),
            z[0] * (1 + z[3] + z[4]),
            z[0] * (1 + z[4] + z[1]),
        ]
        assert -qs[0] + qs[1] - qs[2] + qs[3] == 0
    print(
        f"  1-pin K_3 (m=4, N=3): |Im|={len(img_k3)}/8 (100% SURJECTIVE); "
        f"1-pin C_4 (m=5, N=4): misses EXACTLY {missed_c4} via exact identity sum s_i Q_i(z) == 0!"
    )

    # 2. Monotonicity audit across all 4 input-negation patterns of 0x03fc: (x_a^sa)&(x_b^sb) ^ x_c
    def is_monotone_2(f_vals):
        # f_vals[2*a + b] for (a,b) in {0,1}^2
        return (
            f_vals[0] <= f_vals[1]
            and f_vals[0] <= f_vals[2]
            and f_vals[1] <= f_vals[3]
            and f_vals[2] <= f_vals[3]
        )

    monotone_counts = {}
    for sa in (0, 1):
        for sb in (0, 1):
            m_out = []
            for y in (0, 1):
                # x_c = ((x_a ^ sa) & (x_b ^ sb)) ^ y
                f_vals = [(((a ^ sa) & (b ^ sb)) ^ y) for a in (0, 1) for b in (0, 1)]
                m_out.append(is_monotone_2(f_vals))
            monotone_counts[(sa, sb)] = tuple(m_out)
    assert monotone_counts[(0, 0)] == (True, False)   # y=0 gives AND (monotone!)
    assert monotone_counts[(1, 1)] == (False, True)   # y=1 gives OR (monotone!)
    assert monotone_counts[(1, 0)] == (False, False)  # ~a & b vs a | ~b: NEITHER monotone!
    assert monotone_counts[(0, 1)] == (False, False)  # a & ~b vs ~a | b: NEITHER monotone!
    print(f"  0x03fc Tseitin monotonicity by (sa,sb) at (y=0,y=1): {monotone_counts} VERIFIED!")

    # 3. Verify 0x03fc peeling wildfire extinguishment on x_a = 1 (2-XOR merge) vs MAJ_3/MUX
    # For y = x_a x_b ^ x_c: fixing x_a = 1 leaves y = x_b ^ x_c (exact 2-XOR, neither x_b nor x_c fixed!)
    for y in (0, 1):
        sols = [(b, c) for b in (0, 1) for c in (0, 1) if ((1 & b) ^ c) == y]
        assert len({b for b, _ in sols}) == 2 and len({c for _, c in sols}) == 2
    print("  0x03fc wildfire autopsy: fixing x_a=1 yields 2-XOR x_b^x_c (0 coords fixed, merges vars!) VERIFIED!")


def main():
    t0 = time.perf_counter()
    run_probe_1a()
    run_probe_1b()
    run_probe_2a()
    run_probe_2b()
    run_probe_2c()
    run_probe_3()
    elapsed = time.perf_counter() - t0
    print(f"\nALL ALIEN HUNTER #13A CHECKS PASSED IN {elapsed:.2f}s (ZERO ERRORS, ZERO WARNINGS, PURE STDLIB + EXACT Q)!")


if __name__ == "__main__":
    main()
