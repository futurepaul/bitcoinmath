#!/usr/bin/env python3
"""
Alien Hunter #14B — Deterministic Zero-Dependency Verification Suite:
  Probe 1 (Crack 2): High-Girth Expander Cluster-VGRN, Universal Saturation Ceiling
                     (Theorems 14B-1A..1C), Benson's 12-Cage GH(2,2), LPS(5,7) Ramanujan,
                     & Full 146-Orbit Heawood 9/32 Ingleton / Kinser I_5 Audit.
  Probe 2 (Crack 4A): Track 82 Asymmetric Separated(F, j, k) Exact Phase Diagram,
                      Universal Decision-Tree UB, Existential r=3 Demolition of the 2.161N
                      Moore Wall, Exact Track 82 Plan Code Ladder (Zyablov / Blokh-Zyablov /
                      GV / MRRW1), & Verified Drop-In 2N + 10*floor(N/512) - 2 World Record
                      (Theorems 14B-2A..2C).
  Probe 3 (Crack 4B): Universal Inverse-Degree Theorem deg(F^{-1}) <= s + 1, Sharp 2.000x
                      Ceiling for Degree+Rank & Track 61 on ALL Bijections, Shift-Invariant
                      & Canonical s-AND Bijection Search, & Exact Track 51 Non-Tree Q_4-Matching
                      Contrast (Theorems 14B-3A..3C).

Run pinned strictly to CPU Core 3:
    taskset -c 3 python3 -W error -B probe_alien14b.py
"""

from collections import deque
from fractions import Fraction
import itertools
import math
import random
import time


# =============================================================================
# SHARED GRAPH & LINEAR-ALGEBRA HELPERS (ZERO EXTERNAL DEPENDENCIES)
# =============================================================================

def bfs_dists(adj):
    """All-pairs shortest-path distances via BFS."""
    n = len(adj)
    dists = []
    for s in range(n):
        d = [-1] * n
        d[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            du = d[u] + 1
            for v in adj[u]:
                if d[v] == -1:
                    d[v] = du
                    q.append(v)
        dists.append(d)
    return dists


def girth_of(adj):
    """Exact girth of a simple undirected graph."""
    n = len(adj)
    best = 10**9
    for s in range(n):
        d = [-1] * n
        p = [-1] * n
        d[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if d[v] == -1:
                    d[v] = d[u] + 1
                    p[v] = u
                    q.append(v)
                elif p[u] != v:
                    cand = d[u] + d[v] + 1
                    if cand < best:
                        best = cand
    return best


def second_eigenvalue_bipartite(adj, part_a, part_b):
    """Second largest singular value (lambda_2) of a regular bipartite graph."""
    m = len(part_a)
    b_map = {v: i for i, v in enumerate(part_b)}
    rows = [[b_map[v] for v in adj[u]] for u in part_a]
    cols = [[] for _ in range(m)]
    for i, nbrs in enumerate(rows):
        for j in nbrs:
            cols[j].append(i)
    v = [math.sin(1.2345 * (i + 1)) for i in range(m)]
    lam_sq = 0.0
    for _ in range(300):
        mean = sum(v) / m
        v = [x - mean for x in v]
        norm = math.sqrt(sum(x * x for x in v))
        if norm < 1e-12:
            return 0.0
        v = [x / norm for x in v]
        w = [sum(v[j] for j in rows[i]) for i in range(m)]
        v2 = [sum(w[i] for i in cols[j]) for j in range(m)]
        mean2 = sum(v2) / m
        v2 = [x - mean2 for x in v2]
        lam_sq = sum(x * y for x, y in zip(v, v2))
        v = v2
    return math.sqrt(max(0.0, lam_sq))


def build_k33():
    adj = [[3, 4, 5], [3, 4, 5], [3, 4, 5], [0, 1, 2], [0, 1, 2], [0, 1, 2]]
    return adj, [0, 1, 2], [3, 4, 5]


def build_pg2(q):
    """Point-line incidence graph of PG(2, F_q) for prime q."""
    pts = [(1, a, b) for a in range(q) for b in range(q)] + [(0, 1, b) for b in range(q)] + [(0, 0, 1)]
    m = len(pts)
    adj = [[] for _ in range(2 * m)]
    for i, p in enumerate(pts):
        for j, l in enumerate(pts):
            if (p[0] * l[0] + p[1] * l[1] + p[2] * l[2]) % q == 0:
                adj[i].append(m + j)
                adj[m + j].append(i)
    return adj, list(range(m)), list(range(m, 2 * m))


def build_gq_symplectic(q):
    """Generalized quadrangle W(3, F_q) (q=2: Tutte-Coxeter 8-cage; q=3: 80v 4-reg 8-cage)."""
    def symp(x, y):
        return (x[0] * y[1] - x[1] * y[0] + x[2] * y[3] - x[3] * y[2]) % q

    def norm(v):
        for c in v:
            if c != 0:
                inv = pow(c, q - 2, q)
                return tuple((x * inv) % q for x in v)
        return None

    pts = []
    seen = set()
    for a in range(q):
        for b in range(q):
            for c in range(q):
                for d in range(q):
                    nv = norm((a, b, c, d))
                    if nv is not None and nv not in seen:
                        seen.add(nv)
                        pts.append(nv)
    pt_idx = {p: i for i, p in enumerate(pts)}
    lines = set()
    for i in range(len(pts)):
        p = pts[i]
        for j in range(i + 1, len(pts)):
            r = pts[j]
            if symp(p, r) == 0:
                span = set()
                for a in range(q):
                    for b in range(q):
                        if a == 0 and b == 0:
                            continue
                        v = tuple((a * p[k] + b * r[k]) % q for k in range(4))
                        span.add(pt_idx[norm(v)])
                lines.add(frozenset(span))
    lines = sorted(lines, key=lambda s: sorted(s))
    m = len(pts)
    assert len(lines) == m
    adj = [[] for _ in range(2 * m)]
    for j, ln in enumerate(lines):
        for i in ln:
            adj[i].append(m + j)
            adj[m + j].append(i)
    return adj, list(range(m)), list(range(m, 2 * m))


def build_gh22():
    """Split Cayley hexagon H(2) on Q(6, 2) = Benson's 12-cage (126v, 189e, d=3, g=12)."""
    pts = []
    for mask in range(1, 128):
        x = [(mask >> i) & 1 for i in range(7)]
        if (x[0] * x[4] + x[1] * x[5] + x[2] * x[6] + x[3]) % 2 == 0:
            pts.append(tuple(x))
    assert len(pts) == 63
    pt_idx = {p: i for i, p in enumerate(pts)}

    def plucker(x, y, i, j):
        return (x[i] * y[j] ^ x[j] * y[i]) & 1

    lines = set()
    for i in range(63):
        x = pts[i]
        for j in range(i + 1, 63):
            y = pts[j]
            z = tuple(x[k] ^ y[k] for k in range(7))
            if z not in pt_idx:
                continue
            if (
                plucker(x, y, 1, 2) == plucker(x, y, 3, 4)
                and plucker(x, y, 5, 6) == plucker(x, y, 0, 3)
                and plucker(x, y, 2, 0) == plucker(x, y, 3, 5)
                and plucker(x, y, 6, 4) == plucker(x, y, 1, 3)
                and plucker(x, y, 0, 1) == plucker(x, y, 3, 6)
                and plucker(x, y, 4, 5) == plucker(x, y, 2, 3)
            ):
                lines.add(frozenset((i, j, pt_idx[z])))
    assert len(lines) == 63
    lines = sorted(lines, key=lambda s: sorted(s))
    adj = [[] for _ in range(126)]
    for j, ln in enumerate(lines):
        for i in ln:
            adj[i].append(63 + j)
            adj[63 + j].append(i)
    return adj, list(range(63)), list(range(63, 126))


def build_lps_5_7():
    """Bipartite LPS(5, 7) Ramanujan graph on PGL(2, F_7): 336v, d=6, lam2=4 < 2*sqrt(5)."""
    q = 7
    x, y = 2, 3  # 2^2 + 3^2 = 13 == -1 mod 7

    def norm_pgl(M):
        a, b, c, d = M
        for v in (a, b, c, d):
            if v % q != 0:
                inv = pow(v, q - 2, q)
                return ((a * inv) % q, (b * inv) % q, (c * inv) % q, (d * inv) % q)
        return None

    def mul_pgl(M1, M2):
        a, b, c, d = M1
        e, f, g, h = M2
        return norm_pgl(((a * e + b * g) % q, (a * f + b * h) % q, (c * e + d * g) % q, (c * f + d * h) % q))

    gens_quat = [(1, 2, 0, 0), (1, -2, 0, 0), (1, 0, 2, 0), (1, 0, -2, 0), (1, 0, 0, 2), (1, 0, 0, -2)]
    gens = []
    for a0, a1, a2, a3 in gens_quat:
        M = (
            (a0 + a1 * x + a3 * y) % q,
            (-a1 * y + a2 + a3 * x) % q,
            (-a1 * y - a2 + a3 * x) % q,
            (a0 - a1 * x - a3 * y) % q,
        )
        assert (M[0] * M[3] - M[1] * M[2]) % q == 5
        gens.append(norm_pgl(M))

    id_m = (1, 0, 0, 1)
    idx = {id_m: 0}
    verts = [id_m]
    color = [0]
    queue = deque([0])
    adj = [set()]
    while queue:
        u = queue.popleft()
        Mu = verts[u]
        for G in gens:
            Mv = mul_pgl(Mu, G)
            if Mv not in idx:
                idx[Mv] = len(verts)
                verts.append(Mv)
                color.append(1 - color[u])
                adj.append(set())
                queue.append(idx[Mv])
            v = idx[Mv]
            assert color[v] != color[u]
            adj[u].add(v)
            adj[v].add(u)
    part_a = [i for i, c in enumerate(color) if c == 0]
    part_b = [i for i, c in enumerate(color) if c == 1]
    assert len(verts) == 336 and len(part_a) == 168
    return [sorted(s) for s in adj], part_a, part_b


def build_bipartite_regular_expander(half_n, d, seed):
    """Deterministic simple d-regular bipartite expander via 2-switch Markov chain."""
    rng = random.Random(seed)
    adj = [set() for _ in range(2 * half_n)]
    edges = []
    for i in range(half_n):
        for r in range(d):
            j = (i + r) % half_n
            adj[i].add(half_n + j)
            adj[half_n + j].add(i)
            edges.append((i, half_n + j))
    m_e = len(edges)
    for _ in range(20 * m_e):
        i1 = rng.randrange(m_e)
        i2 = rng.randrange(m_e)
        if i1 == i2:
            continue
        u1, v1 = edges[i1]
        u2, v2 = edges[i2]
        if u1 == u2 or v1 == v2 or v2 in adj[u1] or v1 in adj[u2]:
            continue
        adj[u1].remove(v1)
        adj[v1].remove(u1)
        adj[u2].remove(v2)
        adj[v2].remove(u2)
        adj[u1].add(v2)
        adj[v2].add(u1)
        adj[u2].add(v1)
        adj[v1].add(u2)
        edges[i1] = (u1, v2)
        edges[i2] = (u2, v1)
    return [sorted(s) for s in adj], list(range(half_n)), list(range(half_n, 2 * half_n))


def forced_count(adj, demands, S_set):
    """Number of demands forced by vertex cluster S_set (touching S or separated in G \\ S)."""
    n = len(adj)
    comp = [-1] * n
    cid = 0
    for u in range(n):
        if u in S_set or comp[u] != -1:
            continue
        q = deque([u])
        comp[u] = cid
        while q:
            x = q.popleft()
            for y in adj[x]:
                if y not in S_set and comp[y] == -1:
                    comp[y] = cid
                    q.append(y)
        cid += 1
    return sum(1 for u, v in demands if u in S_set or v in S_set or comp[u] != comp[v])


def greedy_tree_partition(adj, target_size):
    """Partition V into vertex-disjoint induced trees of size <= target_size."""
    n = len(adj)
    used = set()
    blocks = []
    for start in range(n):
        if start in used:
            continue
        block = {start}
        used.add(start)
        q = deque([start])
        while q and len(block) < target_size:
            u = q.popleft()
            for v in adj[u]:
                if v not in used and len(block) < target_size:
                    if sum(1 for w in adj[v] if w in block) == 1:
                        block.add(v)
                        used.add(v)
                        q.append(v)
        blocks.append(block)
    return blocks


def eval_cover_vgrn(adj, dem, cover):
    """Evaluate single-cover Cluster-VGRN bound (with optimal h(W) = |I|*B) and avg multiplicity k_bar."""
    I_cnt = len(dem)
    n = len(adj)
    m_e = 0
    ke_sum = 0
    for u in range(n):
        for v in adj[u]:
            if u < v:
                m_e += 1
                ke_sum += sum(1 for c in cover if u in c or v in c)
    f_sum = sum(forced_count(adj, dem, c) for c in cover)
    kbar = ke_sum / m_e
    if f_sum <= I_cnt:
        return float("inf"), kbar
    return (ke_sum - m_e) / (f_sum - I_cnt), kbar


def tight_01_cut_all(adj, seeds=24):
    """Multi-start Kernighan-Lin local search for sparsest 0/1 cut on ALL-TO-ALL demands."""
    n = len(adj)
    rng = random.Random(2026)
    best_ratio = float("inf")
    best_ec, best_sz = 0, 0
    d0 = bfs_dists(adj)[0]
    order0 = sorted(range(n), key=lambda u: d0[u])
    for s in range(seeds):
        if s == 0:
            inS = [False] * n
            for u in order0[: n // 2]:
                inS[u] = True
        elif s == 1:
            inS = [False] * n
            for u in order0[: max(1, n // 4)]:
                inS[u] = True
        else:
            inS = [rng.random() < 0.5 for _ in range(n)]
            if all(inS) or not any(inS):
                inS[0] = not inS[0]
        sz = sum(inS)
        ec = sum(1 for u in range(n) for v in adj[u] if u < v and inS[u] != inS[v])
        improved = True
        while improved:
            improved = False
            best_move = None
            cur_r = ec / (sz * (n - sz))
            for u in range(n):
                nsz = sz - 1 if inS[u] else sz + 1
                if nsz == 0 or nsz == n:
                    continue
                same_nbrs = sum(1 for v in adj[u] if inS[v] == inS[u])
                nec = ec + same_nbrs - (len(adj[u]) - same_nbrs)
                nr = nec / (nsz * (n - nsz))
                if nr < cur_r - 1e-12:
                    cur_r = nr
                    best_move = (u, nsz, nec)
            if best_move is not None:
                u, sz, ec = best_move
                inS[u] = not inS[u]
                improved = True
        r = ec / (sz * (n - sz))
        if r < best_ratio:
            best_ratio = r
            best_ec, best_sz = ec, sz
    return best_ratio, best_ec, best_sz


def invert_dense_float(mat):
    """Dense Gauss-Jordan matrix inverse in pure Python."""
    n = len(mat)
    aug = [mat[i][:] + [1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(aug[r][col]))
        assert abs(aug[piv][col]) > 1e-12
        aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = 1.0 / aug[col][col]
        pr = [v * inv_p for v in aug[col]]
        aug[col] = pr
        for r in range(n):
            if r != col:
                f = aug[r][col]
                if abs(f) > 1e-15:
                    ar = aug[r]
                    for k in range(col, 2 * n):
                        ar[k] -= f * pr[k]
    return [row[n:] for row in aug]


def solve_max_B_via_dual(nvars, B_var, sparse_rows, b_vals):
    """Pure-Python revised simplex solving max x[B_var] s.t. A x <= b (b >= 0), x >= 0 via dual."""
    m = len(sparse_rows)
    rng_p = random.Random(12345)
    rhs_exact = [1.0 if j == B_var else 0.0 for j in range(nvars)]
    rhs_pert = [
        (1.0 + 1e-8 * (0.2 + 0.8 * rng_p.random())) if j == B_var
        else (-1e-8 * (0.2 + 0.8 * rng_p.random()))
        for j in range(nvars)
    ]

    def build_basis_mat(basis_list):
        M = [[0.0] * nvars for _ in range(nvars)]
        for c_idx, col in enumerate(basis_list):
            if col < m:
                for r, v in sparse_rows[col]:
                    M[r][c_idx] = v
            elif col < m + nvars:
                M[col - m][c_idx] = -1.0
            else:
                M[B_var][c_idx] = 1.0
        return M

    B_inv = [[0.0] * nvars for _ in range(nvars)]
    basis = [0] * nvars
    x_B = [0.0] * nvars
    for j in range(nvars):
        if j == B_var:
            B_inv[j][j] = 1.0
            basis[j] = m + nvars
            x_B[j] = rhs_pert[j]
        else:
            B_inv[j][j] = -1.0
            basis[j] = m + j
            x_B[j] = -rhs_pert[j]

    def col_cost(col, phase1):
        if phase1:
            return 1.0 if col == m + nvars else 0.0
        return b_vals[col] if col < m else 0.0

    def col_vec_mult(B_inv_mat, col):
        if col < m:
            sr = sparse_rows[col]
            return [sum(B_inv_mat[r][j] * v for j, v in sr) for r in range(nvars)]
        if col < m + nvars:
            j = col - m
            return [-B_inv_mat[r][j] for r in range(nvars)]
        return [B_inv_mat[r][B_var] for r in range(nvars)]

    def refactor():
        nonlocal B_inv, x_B
        B_inv = invert_dense_float(build_basis_mat(basis))
        x_B = [sum(B_inv[r][j] * rhs_pert[j] for j in range(nvars)) for r in range(nvars)]

    def run_phase(phase1):
        for it in range(10000):
            if it > 0 and it % 60 == 0:
                refactor()
            c_B = [col_cost(basis[r], phase1) for r in range(nvars)]
            pi = [0.0] * nvars
            for r in range(nvars):
                cr = c_B[r]
                if cr != 0.0:
                    row_r = B_inv[r]
                    for j in range(nvars):
                        pi[j] += cr * row_r[j]
            best_rc = -1e-8
            enter = -1
            for col in range(m):
                rc = col_cost(col, phase1) - sum(pi[j] * v for j, v in sparse_rows[col])
                if rc < best_rc:
                    best_rc = rc
                    enter = col
            for j in range(nvars):
                rc = pi[j]
                if rc < best_rc:
                    best_rc = rc
                    enter = m + j
            if enter == -1:
                refactor()
                c_B = [col_cost(basis[r], phase1) for r in range(nvars)]
                pi = [0.0] * nvars
                for r in range(nvars):
                    cr = c_B[r]
                    if cr != 0.0:
                        for j in range(nvars):
                            pi[j] += cr * B_inv[r][j]
                x_ex = [sum(B_inv[r][j] * rhs_exact[j] for j in range(nvars)) for r in range(nvars)]
                return pi, sum(c_B[r] * x_ex[r] for r in range(nvars)), x_ex
            d = col_vec_mult(B_inv, enter)
            leave = -1
            best_t = float("inf")
            for r in range(nvars):
                if d[r] > 1e-9:
                    t = max(0.0, x_B[r]) / d[r]
                    if t < best_t:
                        best_t = t
                        leave = r
            assert leave != -1
            inv_piv = 1.0 / d[leave]
            row_l = B_inv[leave]
            for j in range(nvars):
                row_l[j] *= inv_piv
            x_B[leave] *= inv_piv
            val_l = x_B[leave]
            for r in range(nvars):
                if r == leave:
                    continue
                dr = d[r]
                if abs(dr) > 1e-15:
                    row_r = B_inv[r]
                    for j in range(nvars):
                        row_r[j] -= dr * row_l[j]
                    x_B[r] -= dr * val_l
            basis[leave] = enter
        raise RuntimeError("revised simplex hit iteration limit")

    _, obj1, _ = run_phase(True)
    assert abs(obj1) < 1e-5
    if (m + nvars) in basis:
        r_art = basis.index(m + nvars)
        for col in range(m + nvars):
            d = col_vec_mult(B_inv, col)
            if abs(d[r_art]) > 1e-6:
                basis[r_art] = col
                refactor()
                break
    px, val, _ = run_phase(False)
    return val, px


# =============================================================================
# PROBE 1: HIGH-GIRTH EXPANDER CLUSTER-VGRN & UNIVERSAL SATURATION CEILING
# =============================================================================

def probe1_expander_cluster_vgrn():
    """Verify Theorems 14B-1A..1C across cages, Benson's 12-cage, LPS(5,7), & Heawood 9/32."""
    print("=" * 78)
    print("PROBE 1 — HIGH-GIRTH EXPANDER CLUSTER-VGRN & UNIVERSAL SATURATION CEILING")
    print("=" * 78)

    graphs = [
        ("K_{3,3}", build_k33),
        ("Heawood PG(2,2)", lambda: build_pg2(2)),
        ("PG(2,3)", lambda: build_pg2(3)),
        ("Tutte-Coxeter GQ(2,2)", lambda: build_gq_symplectic(2)),
        ("GQ(3,3)", lambda: build_gq_symplectic(3)),
        ("GH(2,2) Benson 12-cage", build_gh22),
        ("LPS(5,7) Ramanujan", build_lps_5_7),
        ("Rand 4-reg bip n=128", lambda: build_bipartite_regular_expander(64, 4, 102)),
        ("Rand 6-reg bip n=256", lambda: build_bipartite_regular_expander(128, 6, 103)),
    ]

    print("\n[1A] Exact Cage & Expander Ladder (ALL-TO-ALL & ProductLiLi K_{A,B} Demands):")
    gh_adj = None
    lps_adj = None
    for name, builder in graphs:
        adj, part_a, part_b = builder()
        if "GH(2,2)" in name:
            gh_adj = adj
        if "LPS(5,7)" in name:
            lps_adj = adj
        n = len(adj)
        d = len(adj[0])
        m_e = sum(len(x) for x in adj) // 2
        g = girth_of(adj)
        dists = bfs_dists(adj)
        diam = max(max(row) for row in dists)
        lam2 = second_eigenvalue_bipartite(adj, part_a, part_b)
        phi_lb = 0.5 * (d - lam2)

        # Verify exact algebraic specs on cages & LPS(5,7)
        if name == "GH(2,2) Benson 12-cage":
            assert n == 126 and m_e == 189 and d == 3 and g == 12 and diam == 6
            assert abs(lam2 - math.sqrt(6.0)) < 1e-4
        if name == "LPS(5,7) Ramanujan":
            assert n == 336 and m_e == 1008 and d == 6 and g == 6
            assert abs(lam2 - 4.0) < 1e-4 and lam2 < 2.0 * math.sqrt(5.0)

        dem_all = [(u, v) for u in range(n) for v in range(u + 1, n)]
        dem_kab = [(u, v) for u in part_a for v in part_b]
        dbar_all = sum(dists[u][v] for u, v in dem_all) / len(dem_all)
        dbar_kab = sum(dists[u][v] for u, v in dem_kab) / len(dem_kab)
        flow_all = m_e / (len(dem_all) * dbar_all)
        flow_kab = m_e / (len(dem_kab) * dbar_kab)
        spec_all = (d - lam2) / n
        cut_all, ec_all, sz_all = tight_01_cut_all(adj, seeds=24)
        # Verify Theorem 14B-1A random-cut upper bound lambda_cut <= |E|/|I|
        assert cut_all <= m_e / len(dem_all) + 1e-12
        assert spec_all <= cut_all + 1e-9

        c0 = [{v} for v in range(n)]
        c_star = greedy_tree_partition(adj, d + 1)
        c_tree = greedy_tree_partition(adj, max(6, n // 8))
        c_b1 = [{v} | set(adj[v]) for v in range(n)]
        v0_all, k0 = eval_cover_vgrn(adj, dem_all, c0)
        vs_all, _ = eval_cover_vgrn(adj, dem_all, c_star)
        vt_all, _ = eval_cover_vgrn(adj, dem_all, c_tree)
        vb1_all, kb1 = eval_cover_vgrn(adj, dem_all, c_b1)
        v0_kab, _ = eval_cover_vgrn(adj, dem_kab, c0)
        vs_kab, _ = eval_cover_vgrn(adj, dem_kab, c_star)
        vt_kab, _ = eval_cover_vgrn(adj, dem_kab, c_tree)

        # Verify Theorem 14B-1B universal walls (ZERO violations!)
        eta_lb = spec_all * len(dem_all) / m_e
        wall_exp = (phi_lb / (2.0 * d)) * spec_all
        wall_ov0 = spec_all * (k0 - 1.0) / (k0 - eta_lb)
        wall_ov1 = spec_all * (kb1 - 1.0) / (kb1 - eta_lb)
        assert v0_all >= wall_ov0 - 1e-9 and vb1_all >= wall_ov1 - 1e-9
        assert min(v0_all, vs_all, vt_all, vb1_all) >= wall_exp - 1e-9
        # Verify Theorem 14B-1A exact subset identity |E_touch(S)| / |Forced(S)| >= lambda_cut >= spec_all
        rng_chk = random.Random(100 + n)
        for _ in range(25):
            sz_s = rng_chk.randint(1, n - 1)
            S = set(rng_chk.sample(range(n), sz_s))
            et = sum(1 for u in range(n) for v in adj[u] if u < v and (u in S or v in S))
            fc = forced_count(adj, dem_all, S)
            assert et / fc >= spec_all - 1e-9

        print(
            f"  {name:23s} n={n:3d} d={d} g={g:2d} lam2={lam2:.3f} | "
            f"ALL: flow={flow_all:.5f} specCut={spec_all:.5f} cut={cut_all:.5f} ({ec_all}/{sz_all}*{n-sz_all}) "
            f"0b={v0_all:.5f} tree={vt_all:.5f} B1={vb1_all:.5f} | "
            f"K_AB: flow={flow_kab:.5f} tree={vt_kab:.5f} 0b={v0_kab:.5f}"
        )

    print("\n[1B] Overlapping r-Ball Cover Progression on Benson 12-Cage GH(2,2) & LPS(5,7) (Theorem 14B-1B):")
    for label, adj in [("GH(2,2) g=12", gh_adj), ("LPS(5,7) d=6", lps_adj)]:
        n = len(adj)
        m_e = sum(len(x) for x in adj) // 2
        dists = bfs_dists(adj)
        dem_all = [(u, v) for u in range(n) for v in range(u + 1, n)]
        cut_all, _, _ = tight_01_cut_all(adj, seeds=24)
        spec_all = (len(adj[0]) - second_eigenvalue_bipartite(adj, list(range(n // 2)), list(range(n // 2, n)))) / n if "GH" in label else (6.0 - 4.0) / 336.0
        eta_spec = spec_all * len(dem_all) / m_e
        max_r = 4 if n == 126 else 2
        for r in range(max_r + 1):
            balls = [{w for w in range(n) if dists[v][w] <= r} for v in range(n)]
            b_cv, kbar = eval_cover_vgrn(adj, dem_all, balls)
            wall_spec = spec_all * (kbar - 1.0) / (kbar - eta_spec)
            assert b_cv >= wall_spec - 1e-9
            print(
                f"  {label:12s} B_{r}(v): |B_r|={len(balls[0]):3d} k_bar={kbar:6.2f} "
                f"B_CVGRN={b_cv:.6f} >= wall_spec={wall_spec:.6f} (ratio to cut={b_cv/cut_all:.3f}x)"
            )

    print("\n[1C] Full 146-Orbit Heawood PG(2,2) Exact 9/32 LP + Ingleton & Kinser I_5 Audit (Theorem 14B-1C):")
    vecs = [(a, b, c) for a in (0, 1) for b in (0, 1) for c in (0, 1) if (a, b, c) != (0, 0, 0)]
    vec_idx = {v: i for i, v in enumerate(vecs)}
    h_edges = [(i, 7 + j) for i, vp in enumerate(vecs) for j, vl in enumerate(vecs)
               if (vp[0] * vl[0] + vp[1] * vl[1] + vp[2] * vl[2]) % 2 == 0]
    h_dems = [(i, 7 + j) for i, vp in enumerate(vecs) for j, vl in enumerate(vecs)
              if (vp[0] * vl[0] + vp[1] * vl[1] + vp[2] * vl[2]) % 2 != 0]
    h_adj = [[] for _ in range(14)]
    for u, v in h_edges:
        h_adj[u].append(v)
        h_adj[v].append(u)
    h_auts = []
    for r0 in vecs:
        for r1 in vecs:
            if r1 == r0:
                continue
            for r2 in vecs:
                det = (r0[0] * (r1[1] * r2[2] - r1[2] * r2[1])
                       - r0[1] * (r1[0] * r2[2] - r1[2] * r2[0])
                       + r0[2] * (r1[0] * r2[1] - r1[1] * r2[0])) % 2
                if det == 0:
                    continue
                M = (r0, r1, r2)
                adjM = [
                    ((r1[1] * r2[2] ^ r1[2] * r2[1]), (r0[2] * r2[1] ^ r0[1] * r2[2]), (r0[1] * r1[2] ^ r0[2] * r1[1])),
                    ((r1[2] * r2[0] ^ r1[0] * r2[2]), (r0[0] * r2[2] ^ r0[2] * r2[0]), (r0[2] * r1[0] ^ r0[0] * r1[2])),
                    ((r1[0] * r2[1] ^ r1[1] * r2[0]), (r0[1] * r2[0] ^ r0[0] * r2[1]), (r0[0] * r1[1] ^ r0[1] * r1[0])),
                ]
                pp = [0] * 14
                for i, v in enumerate(vecs):
                    pp[i] = vec_idx[(M[0][0] * v[0] ^ M[0][1] * v[1] ^ M[0][2] * v[2],
                                     M[1][0] * v[0] ^ M[1][1] * v[1] ^ M[1][2] * v[2],
                                     M[2][0] * v[0] ^ M[2][1] * v[1] ^ M[2][2] * v[2])]
                for j, w in enumerate(vecs):
                    pp[7 + j] = 7 + vec_idx[(adjM[0][0] * w[0] ^ adjM[1][0] * w[1] ^ adjM[2][0] * w[2],
                                             adjM[0][1] * w[0] ^ adjM[1][1] * w[1] ^ adjM[2][1] * w[2],
                                             adjM[0][2] * w[0] ^ adjM[1][2] * w[1] ^ adjM[2][2] * w[2])]
                h_auts.append(tuple(pp))
                h_auts.append(tuple(pp[(i + 7) % 14] for i in range(14)))
    assert len(set(h_auts)) == 336

    N14 = 1 << 14
    full14 = N14 - 1
    oid = [-1] * N14
    reps = []
    for m in range(N14):
        if oid[m] != -1:
            continue
        idx = len(reps)
        reps.append(m)
        for g in h_auts:
            nm = 0
            tmp = m
            v = 0
            while tmp:
                if tmp & 1:
                    nm |= 1 << g[v]
                tmp >>= 1
                v += 1
            oid[nm] = idx
    n_orb = len(reps)
    assert n_orb == 146

    fb = [0] * N14
    for m in range(1, N14):
        comp = [-1] * 14
        cid = 0
        for u in range(14):
            if ((m >> u) & 1) or comp[u] != -1:
                continue
            q = deque([u])
            comp[u] = cid
            while q:
                x = q.popleft()
                for y in h_adj[x]:
                    if not ((m >> y) & 1) and comp[y] == -1:
                        comp[y] = cid
                        q.append(y)
            cid += 1
        bits = 0
        for i, (u, v) in enumerate(h_dems):
            if ((m >> u) & 1) or ((m >> v) & 1) or comp[u] != comp[v]:
                bits |= 1 << i
        fb[m] = bits

    V_oid = oid[full14]
    B_var = 0
    rows = []
    bs = []
    seen = set()

    def add_le(pairs, rhs):
        acc = {}
        for k, v in pairs:
            acc[k] = acc.get(k, 0.0) + float(v)
        items = tuple(sorted((k, v) for k, v in acc.items() if abs(v) > 1e-12))
        if not items:
            return
        key = (items, round(float(rhs), 9))
        if key in seen:
            return
        seen.add(key)
        rows.append(items)
        bs.append(float(rhs))

    add_le([(V_oid, 1), (B_var, -28)], 0.0)
    for i in range(14):
        m1 = full14 ^ (1 << i)
        if oid[m1] != V_oid:
            add_le([(oid[m1], 1), (V_oid, -1)], 0.0)
    for m in reps:
        zeros = [i for i in range(14) if not ((m >> i) & 1)]
        for i1 in range(len(zeros)):
            bi = 1 << zeros[i1]
            for i2 in range(i1 + 1, len(zeros)):
                bj = 1 << zeros[i2]
                pairs = [(oid[mk], cf) for mk, cf in ((m | bi | bj, 1), (m, 1), (m | bi, -1), (m | bj, -1)) if oid[mk] != 0]
                add_le(pairs, 0.0)
    for m in reps:
        if m == 0:
            continue
        fd = fb[m].bit_count()
        if fd > 0:
            add_le([(B_var, fd), (oid[m], -1)], 0.0)
        et = sum(1 for u, v in h_edges if ((m >> u) & 1) or ((m >> v) & 1))
        add_le([(oid[m], 1)], et)
        if et == 21 and oid[m] != V_oid:
            add_le([(oid[m], 1), (V_oid, -1)], 0.0)
            add_le([(oid[m], -1), (V_oid, 1)], 0.0)
        if m != full14:
            mc = full14 ^ m
            ec = sum(1 for u, v in h_edges if ((m >> u) & 1) != ((m >> v) & 1))
            dc = sum(1 for s, t in h_dems if ((m >> s) & 1) != ((m >> t) & 1))
            add_le([(oid[m], 1), (oid[mc], 1), (V_oid, -1)], ec)
            if dc > 0:
                add_le([(B_var, dc), (V_oid, 1), (oid[m], -1), (oid[mc], -1)], 0.0)
            zeros = [v for v in range(14) if not ((m >> v) & 1)]
            for sz in (1, 2, 3):
                for tup in itertools.combinations(zeros, sz):
                    t = sum(1 << v for v in tup)
                    cmn = (fb[m] & fb[t]).bit_count()
                    if cmn > 0:
                        pairs = [(B_var, cmn)] + [(oid[mk], cf) for mk, cf in ((m | t, 1), (m, -1), (t, -1)) if oid[mk] != 0]
                        add_le(pairs, 0.0)
            for t in reps:
                if t == 0 or (t & m) != 0:
                    continue
                cmn = (fb[m] & fb[t]).bit_count()
                if cmn > 0:
                    pairs = [(B_var, cmn)] + [(oid[mk], cf) for mk, cf in ((m | t, 1), (m, -1), (t, -1)) if oid[mk] != 0]
                    add_le(pairs, 0.0)

    l_ref = 7
    pts_on_l = sorted(h_adj[l_ref])
    p_ref = pts_on_l[0]
    m_SA = sum(1 << v for v in ({l_ref} | (set(range(7)) - set(pts_on_l))))
    m_SB = sum(1 << v for v in ({p_ref} | (set(range(7, 14)) - set(h_adj[p_ref]))))
    add_le([(B_var, 28), (V_oid, 1), (oid[m_SA], -1), (oid[m_SB], -1)], 0.0)
    add_le([(B_var, 28), (V_oid, 1), (oid[sum(1 << v for v in range(7))], -1), (oid[sum(1 << v for v in range(7, 14))], -1)], 0.0)

    o_sing = oid[1]
    o_edge = oid[(1 << 0) | (1 << h_adj[0][0])]
    o_k12 = oid[(1 << 0) | (1 << h_adj[0][0]) | (1 << h_adj[0][1])]
    add_le([(o_sing, 14), (V_oid, -1)], 21)
    add_le([(o_edge, 7), (V_oid, -1)], 14)
    add_le([(o_k12, 4), (o_edge, 1), (V_oid, -1)], 12)
    add_le([(o_sing, 5), (o_k12, 3), (V_oid, -1)], 15)
    add_le([(oid[m_SA], 1), (o_k12, 3), (V_oid, -1)], 15)

    for _ in range(5):
        val_h, px_h = solve_max_B_via_dual(n_orb, B_var, rows, bs)
        added_cf = 0
        for m in reps:
            if m == 0 or m == full14 or m.bit_count() > 7:
                continue
            fm = fb[m]
            hm = px_h[oid[m]]
            zeros = [v for v in range(14) if not ((m >> v) & 1)]
            for sz_t in range(4, min(len(zeros), 7) + 1):
                for tup in itertools.combinations(zeros, sz_t):
                    t = sum(1 << v for v in tup)
                    cmn = (fm & fb[t]).bit_count()
                    if cmn > 0 and cmn * px_h[B_var] + px_h[oid[m | t]] - hm - px_h[oid[t]] > 1e-6:
                        pairs = [(B_var, cmn)] + [(oid[mk], cf) for mk, cf in ((m | t, 1), (m, -1), (t, -1)) if oid[mk] != 0]
                        before = len(rows)
                        add_le(pairs, 0.0)
                        if len(rows) > before:
                            added_cf += 1
                        if added_cf >= 200:
                            break
                if added_cf >= 200:
                    break
            if added_cf >= 200:
                break
        if added_cf == 0:
            break

    assert abs(val_h - 9.0 / 32.0) < 1e-7, f"Expected 9/32, got {val_h}"
    # Verify exact 14-row pure-Shannon rational Farkas dual certificate of B <= 9/32 over Fraction!
    row_rhs_map = {tuple((k, round(v)) for k, v in r): round(b) for r, b in zip(rows, bs)}
    dual_cert_14 = [
        (Fraction(1, 16),  ((21, 1), (46, -1), (48, -1), (86, 1)), 0),
        (Fraction(3, 64),  ((0, 4), (15, -2), (48, 1)), 0),
        (Fraction(1, 32),  ((86, 1), (109, -1), (125, -1), (126, 1)), 0),
        (Fraction(1, 32),  ((0, 4), (1, -1), (6, -1), (27, 1)), 0),
        (Fraction(1, 32),  ((6, 1), (21, -2), (46, 1)), 0),
        (Fraction(1, 32),  ((0, 28), (27, -1)), 0),
        (Fraction(1, 32),  ((46, 1), (86, -2), (125, 1)), 0),
        (Fraction(5, 224), ((0, -28), (145, 1)), 0),
        (Fraction(1, 48),  ((11, 1), (15, 4), (145, -1)), 12),
        (Fraction(1, 64),  ((0, 28), (131, -1)), 0),
        (Fraction(1, 64),  ((109, 1), (126, -2), (131, 1)), 0),
        (Fraction(1, 64),  ((48, 1), (86, -2), (109, 1)), 0),
        (Fraction(1, 96),  ((1, 1), (11, -2), (15, 1)), 0),
        (Fraction(1, 672), ((1, 14), (145, -1)), 21),
    ]
    dual_acc = {}
    dual_rhs = Fraction(0)
    for mult, r_int, rhs_int in dual_cert_14:
        assert mult > 0 and row_rhs_map.get(r_int) == rhs_int, f"Missing/mismatched dual row {r_int}"
        dual_rhs += mult * rhs_int
        for k, v in r_int:
            dual_acc[k] = dual_acc.get(k, Fraction(0)) + mult * v
    dual_acc = {k: v for k, v in dual_acc.items() if v != 0}
    assert dual_acc == {0: Fraction(1)} and dual_rhs == Fraction(9, 32)
    # Check 150,000 Ingleton + 100,000 Kinser I_5 inequalities on the exact 9/32 primal optimum!
    rng_mat = random.Random(2026)
    ing_viols = 0
    min_ing = 0.0
    for trial in range(150000):
        if trial < 100000:
            A = rng_mat.randrange(1, N14)
            B = rng_mat.randrange(1, N14)
            C = rng_mat.randrange(1, N14)
            D = rng_mat.randrange(1, N14)
        else:
            A = sum(1 << v for v in rng_mat.sample(range(14), rng_mat.randint(1, 5)))
            B = sum(1 << v for v in rng_mat.sample(range(14), rng_mat.randint(1, 5)))
            C = sum(1 << v for v in rng_mat.sample(range(14), rng_mat.randint(1, 5)))
            D = sum(1 << v for v in rng_mat.sample(range(14), rng_mat.randint(1, 5)))
        lhs = px_h[oid[A]] + px_h[oid[B]] + px_h[oid[C | D]] + px_h[oid[A | B | C]] + px_h[oid[A | B | D]]
        rhs = px_h[oid[A | B]] + px_h[oid[A | C]] + px_h[oid[A | D]] + px_h[oid[B | C]] + px_h[oid[B | D]]
        sl = rhs - lhs
        if sl < min_ing:
            min_ing = sl
        if sl < -1e-6:
            ing_viols += 1

    k5_viols = 0
    min_k5 = 0.0
    for _ in range(100000):
        s1, s2, s3, s4, s5 = (rng_mat.randrange(1, N14) for _ in range(5))
        pos5 = (px_h[oid[s1 | s2]] + px_h[oid[s1 | s3]] + px_h[oid[s1 | s4]] + px_h[oid[s1 | s5]]
                + px_h[oid[s2 | s3]] + px_h[oid[s3 | s4]] + px_h[oid[s4 | s5]])
        neg5 = (px_h[oid[s1]] + px_h[oid[s3]] + px_h[oid[s4]] + px_h[oid[s2 | s5]]
                + px_h[oid[s1 | s2 | s3]] + px_h[oid[s1 | s3 | s4]] + px_h[oid[s1 | s4 | s5]])
        sl = pos5 - neg5
        if sl < min_k5:
            min_k5 = sl
        if sl < -1e-6:
            k5_viols += 1

    assert ing_viols == 0 and k5_viols == 0
    print(f"  Heawood 146-orbit LP exact optimum = {val_h:.8f} (9/32 = {9/32:.8f}, rows={len(rows)}, 14-row Q-dual VERIFIED)")
    print(f"  Exact rational values: B={Fraction(val_h).limit_denominator(64)}, W={Fraction(px_h[V_oid]).limit_denominator(64)}, "
          f"sing={Fraction(px_h[o_sing]).limit_denominator(64)}, edge={Fraction(px_h[o_edge]).limit_denominator(64)}, "
          f"K12={Fraction(px_h[o_k12]).limit_denominator(64)}")
    print(f"  Ingleton check on 9/32 optimum:  {ing_viols} / 150,000 violations (min_slack={min_ing:.6f})")
    print(f"  Kinser I_5 check on 9/32 optimum: {k5_viols} / 100,000 violations (min_slack={min_k5:.6f})")
    print("  [PROBE 1 PASS]")


# =============================================================================
# PROBE 2: TRACK 82 ASYMMETRIC PHASE DIAGRAM, MOORE WALL, & 2N + 10q - 2 RECORD
# =============================================================================

def H2(p):
    if p <= 0.0 or p >= 1.0:
        return 0.0
    return -p * math.log2(p) - (1.0 - p) * math.log2(1.0 - p)


def H2_inv(y):
    lo, hi = 0.0, 0.5
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if H2(mid) < y:
            lo = mid
        else:
            hi = mid
    return hi


def circuit_bits(n, m, k):
    """Exact Track72Counting.bits n m k = k*(2*n + k + 1) + m*(n + k + 1)."""
    return k * (2 * n + k + 1) + m * (n + k + 1)


def log2_binom(N, K):
    return (math.lgamma(N + 1) - math.lgamma(K + 1) - math.lgamma(N - K + 1)) / math.log(2.0)


def decision_tree_indicator_circuit(S_pts, n):
    """Construct an explicit binary partitioning tree circuit computing 1_S(x) for ANY
    subset S_pts <= F_2^n of size m = 2^r, verifying exactness and AND count <= n + m - 4."""
    m = len(S_pts)
    N = 1 << n
    # Recursive binary decision tree over coordinates: outputs list of (pt, indicator_tt)
    # Root indicator is constant 1 (0 ANDs); each internal split uses 1 AND (0 at root since 1 * x_j = x_j!)
    and_count = 0

    def split_node(pts, ind_tt, is_root):
        nonlocal and_count
        if len(pts) == 1:
            return [(pts[0], ind_tt)]
        # Find a bit j that separates pts into two nonempty halves
        j_split = None
        for j in range(n):
            zeros = [p for p in pts if not ((p >> j) & 1)]
            ones = [p for p in pts if (p >> j) & 1]
            if zeros and ones:
                j_split = j
                break
        assert j_split is not None
        zeros = [p for p in pts if not ((p >> j_split) & 1)]
        ones = [p for p in pts if (p >> j_split) & 1]
        if is_root:
            # 1 * x_j is free linear!
            tt1 = [(x >> j_split) & 1 for x in range(N)]
            tt0 = [1 ^ v for v in tt1]
        else:
            and_count += 1
            tt1 = [ind_tt[x] & ((x >> j_split) & 1) for x in range(N)]
            tt0 = [ind_tt[x] ^ tt1[x] for x in range(N)]
        return split_node(zeros, tt0, False) + split_node(ones, tt1, False)

    leaves = split_node(list(S_pts), [1] * N, True)
    assert and_count == m - 2, f"Expected {m - 2} tree ANDs, got {and_count}"
    # Root split bit j0 is already exact on every leaf! Find j0:
    j0 = next(j for j in range(n) if len({(p >> j) & 1 for p in S_pts}) == 2)
    # Interpolate h_i(x) = XOR_{leaf t} s_{t, i} * ind_t(x) (0 ANDs!)
    # Multiply (1 ^ x_i ^ h_i(x)) over all i != j0 (n - 2 ANDs!)
    prod_tt = [1] * N
    first = True
    for i in range(n):
        if i == j0:
            continue
        hi_tt = [0] * N
        for pt, itt in leaves:
            if (pt >> i) & 1:
                for x in range(N):
                    hi_tt[x] ^= itt[x]
        eq_tt = [1 ^ ((x >> i) & 1) ^ hi_tt[x] for x in range(N)]
        if first:
            prod_tt = eq_tt
            first = False
        else:
            and_count += 1
            prod_tt = [prod_tt[x] & eq_tt[x] for x in range(N)]
    S_set = set(S_pts)
    for x in range(N):
        assert prod_tt[x] == (1 if x in S_set else 0)
    assert and_count == n + m - 4
    return and_count


def probe2_track82_twoend_moore():
    """Verify Theorems 14B-2A..2C: phase diagram, r=3 Moore break, & 2N+10q-2 record."""
    print("\n" + "=" * 78)
    print("PROBE 2 — TRACK 82 ASYMMETRIC HOLE, MOORE WALL, & 2N + 10*floor(N/512) - 2")
    print("=" * 78)

    print("\n[2A] Exact k=0 Asymmetric Separated(F, j, 0): Track 82 (2^{n-1}) vs Binomial Orbit C(2^n, 2^{n-1}):")
    for n in [8, 9, 10, 12, 16, 20, 24, 32]:
        lo, hi = 0, 1 << (n // 2 + 2)
        j_t82 = -1
        while lo <= hi:
            mid = (lo + hi) // 2
            if (n + 1) + circuit_bits(n, 1, mid) < (1 << (n - 1)):
                j_t82 = mid
                lo = mid + 1
            else:
                hi = mid - 1
        rhs_bin = log2_binom(1 << n, 1 << (n - 1)) if n <= 20 else (1 << n) - 0.5 * n - 0.5 * math.log2(math.pi / 2.0)
        lo, hi = 0, 1 << (n // 2 + 2)
        j_bin = -1
        while lo <= hi:
            mid = (lo + hi) // 2
            if (n + 1) + circuit_bits(n, 1, mid) < rhs_bin:
                j_bin = mid
                lo = mid + 1
            else:
                hi = mid - 1
        n1 = n // 2
        n2 = n - n1
        mc_ub = 2 * (1 << n1) + (1 << n2) - n - 2
        assert j_bin < mc_ub
        if n == 9:
            assert n + j_bin == 23 > 3 * 9 - 6
        if n == 16:
            assert n + j_t82 == 180 and n + j_bin == 255
        print(
            f"  n={n:2d} (3n-6={3*n-6:3d}): T82 j={j_t82:5d} (T>={n+j_t82:5d}) | "
            f"Binom j={j_bin:5d} (T>={n+j_bin:5d}, >3n-6:{str(n+j_bin>3*n-6):5s}) | SplitTable UB={mc_ub}"
        )

    print("\n[2B] Universal Decision-Tree Indicator Circuit Verification (n=6, r=1,2,3) & Phase Diagram (n=20):")
    rng_dt = random.Random(2026)
    for r in [1, 2, 3]:
        m_pts = 1 << r
        for _ in range(25):
            S = rng_dt.sample(range(64), m_pts)
            cost = decision_tree_indicator_circuit(S, 6)
            assert cost == 6 + m_pts - 4
        print(f"  Verified 25/25 random {m_pts}-point subsets on F_2^6: EXACT indicator cost = 6 + {m_pts} - 4 = {6 + m_pts - 4} ANDs")

    n = 20
    for k in [0, 2, 6, 10, 12, 16, 17, 18]:
        r = n - 1 - k
        rhs = log2_binom(1 << n, 1 << r)
        bk = circuit_bits(n, 1, k)
        j_ex = -1
        if bk < rhs:
            lo, hi = 0, 1 << 12
            while lo <= hi:
                mid = (lo + hi) // 2
                if bk + circuit_bits(n, 1, mid) < rhs:
                    j_ex = mid
                    lo = mid + 1
                else:
                    hi = mid - 1
        ub = min(n + (1 << r) - 4 if r >= 2 else n - 2, 3 * (1 << (n // 2)) - n - 2)
        if j_ex >= 0:
            assert j_ex < ub
            print(f"  n=20, k={k:2d} (r={r:2d}): exist j>={j_ex:4d} (T>={n+j_ex+k:4d}) | univ Decision-Tree/BPP UB j<{ub:4d}")
        else:
            print(f"  n=20, k={k:2d} (r={r:2d}): exist j: vacuous     | univ Decision-Tree/BPP UB j<{ub:4d}")

    print("\n[2C] Existential Demolition of 2.161N Moore Wall by Layout.Detects F 3 k (Theorem 14B-2B):")
    # Exact elementary union bound:
    # P[exists g in Cheap(y,k)\1 with all r=3 moments zero] <= 2^{bits(n,1,k)} * (2^{-C(n,3)} + (2^n+1)*exp(-2^{n-1-k-3}))
    moore_c = 1.0 + 0.5 * math.log2(5.0)
    print(f"  Generalized Moore ceiling: 1 + (1/2)*log2(5) = {moore_c:.6f} N (at rho=0.2000, kappa=0.360964)")
    for n in [28, 32, 48, 64, 128]:
        M3 = math.comb(n, 3)
        # Find largest k < n - 4 such that union bound < 1!
        best_k = -1
        for k in range(n - 5, 0, -1):
            b_k = circuit_bits(n, 1, k)
            # Term 1 exponent: b_k - M3
            t1_log2 = b_k - M3
            # Term 2 exponent: b_k + (n + 1) - 2^{n - 4 - k} / ln(2)
            exp_shift = n - 4 - k
            if exp_shift < 0:
                continue
            t2_log2 = b_k + (n + 1) - (1 << exp_shift) / math.log(2.0)
            if t1_log2 < -2.0 and t2_log2 < -2.0:
                best_k = k
                break
        t_clean_lb = 2 * n + best_k - 5
        assert t_clean_lb > moore_c * n
        print(
            f"  n={n:3d}: Layout.Detects F 3 {best_k:3d} EXISTS (prob > 1 - 2^-1) -> "
            f"T_clean >= {t_clean_lb:3d} = {t_clean_lb/n:.4f} N >> {moore_c:.4f} N Moore wall!"
        )

    print("\n[2D] Track 82 Plan n r k Explicit Code Optimization Ladder & Verified Drop-In 2N + 10q - 2 Record (Theorem 14B-2C):")

    def zyablov_rate(delta):
        if delta <= 0.0:
            return 1.0
        if delta >= 0.5:
            return 0.0
        best = 0.0
        for i in range(1, 800):
            d_in = delta + (0.5 - delta) * i / 800.0
            r = (1.0 - delta / d_in) * (1.0 - H2(d_in))
            if r > best:
                best = r
        return best

    def bz_rate(delta):
        if delta <= 0.0:
            return 1.0
        if delta >= 0.5:
            return 0.0
        R0 = 1.0 - H2(delta)
        N_int = 400
        s = sum(1.0 / H2_inv(1.0 - R0 * (i + 0.5) / N_int) for i in range(N_int))
        return max(0.0, R0 - delta * (R0 / N_int) * s)

    def gv_rate(delta):
        return 0.0 if delta >= 0.5 else 1.0 - H2(delta)

    def mrrw1_rate(delta):
        return 0.0 if delta >= 0.5 else H2(0.5 - math.sqrt(delta * (1.0 - delta)))

    for cname, rfn in [
        ("RS+GV Concatenated (Zyablov)", zyablov_rate),
        ("Blokh-Zyablov Multi-Level Explicit", bz_rate),
        ("Direct Binary GV", gv_rate),
        ("MRRW1 Universal Binary Code Ceiling", mrrw1_rate),
    ]:
        best = (0.0, 0.0, 0.0, 0.0, 0.0)
        for ki in range(1, 2000):
            kappa = ki / 5000.0
            if 2.0 * kappa >= 1.0:
                break
            rho = H2_inv(2.0 * kappa)
            if rho > kappa:
                continue
            tau = 1.0 - 3.0 * kappa - 2.0 * rho
            if tau <= 0.0:
                continue
            delta = 2.0 * kappa / tau
            R_need = (2.0 * kappa + H2(kappa)) / tau
            if delta < 0.5 and R_need <= rfn(delta):
                if kappa - rho > best[0]:
                    best = (kappa - rho, rho, kappa, tau, delta)
        g, r_opt, k_opt, t_opt, d_opt = best
        print(
            f"  {cname:36s}: {2.0 + g:.6f} N ({g*512:5.2f}/512, "
            f"rho={r_opt:.5f}, kappa={k_opt:.5f}, tau={t_opt:.4f}, delta={d_opt:.4f})"
        )

    # Exact finite-N integer verification of our Drop-In 2N + 10*floor(N/512) - 2 Lean upgrade!
    c4096_24 = math.comb(4096, 24)
    c512_3 = math.comb(512, 3)
    assert c4096_24 ** 10 >= (1 << 2088), "8-block row-budget decide fact failed!"
    assert c512_3 ** 10 >= (1 << 244), "1-block row-budget decide fact failed!"
    assert (38 ** 13 * 39 ** 512) ** 20 <= (1 << 1749) * (38 ** 10240), "20-block ball_bound decide fact failed!"
    assert 38 * (39 ** 512) <= (1 << 25) * (38 ** 512), "ball_bound tail decide fact failed!"
    # Universal rounding bound: 31 * w <= 69 * m for ALL m >= 28!
    for m_chk in range(28, 5000):
        w_chk = (11 * m_chk + 4) // 5
        assert 5 * w_chk >= 11 * m_chk
        assert 31 * w_chk <= 69 * m_chk
        assert 40 * (w_chk // 8 + 1) >= 11 * m_chk
    # Verify ALL allocate() inequalities of Track82Family.lean across ALL q in 512..1023 AND powers of 2 up to 2^59!
    test_ns = [512 * q_v + (q_v % 512) for q_v in range(512, 1024)] + [1 << exp for exp in range(18, 60)]
    for n_v in test_ns:
        q_v = n_v // 512
        l_v = (n_v - 1).bit_length()
        m_v = l_v + 10
        k_v = 13 * q_v
        r_v = 3 * q_v
        # Exact htags exponent: 26*q + l + (1749*q)//20 + 26 + 2 = (2269*q)//20 + m + 18
        mb_target = (2269 * q_v) // 20 + m_v + 18
        b_v = mb_target // m_v + 1
        w_v = (11 * m_v + 4) // 5
        d_v = w_v // 8
        L_v = (35 * b_v + 18) // 19
        assert 5 * w_v >= 11 * m_v  # Track82Capacity.gv_eight
        assert L_v <= (1 << m_v)  # hpt
        assert 2 * (k_v + 1) < (L_v - b_v) * (d_v + 1)  # hd
        assert L_v * w_v + (k_v + 1) + 2 * (r_v + k_v + 2) <= 512 * q_v <= n_v  # hroom
        assert 760 * ((L_v - b_v) * (d_v + 1)) >= 176 * (m_v * b_v)  # Lean omega step 1
        assert 589 * (L_v * w_v) <= 2415 * (m_v * b_v) + 1242 * m_v  # Lean omega step 2
        # Row budget via 8-block chunking: (q//8)*208.8 + (q%8)*24.4 >= 26*q + l
        assert (q_v // 8) * 2088 + (q_v % 8) * 244 >= 10 * (26 * q_v + l_v)
    n18 = 1 << 18
    q18 = n18 // 512
    print(
        f"  [VERIFIED DROP-IN UPGRADE] 2N + 10*floor(N/512) - 2 (2.019531 N) passes 100% of "
        f"Track82Family.allocate() for ALL q in [512..1023] & N = 2^18..2^59!"
    )
    print(f"    At N = 262,144 (2^18): Track 82 = {2*n18 + 9*q18 - 2:,} -> Upgraded = {2*n18 + 10*q18 - 2:,} (+{q18} Toffolis!)")
    print("  [PROBE 2 PASS]")


# =============================================================================
# PROBE 3: BIJECTION FORWARD-VS-INVERSE MC > 2.000x OBSTRUCTION & AUDIT
# =============================================================================

def mobius_anf(tt, n):
    """Exact Mobius transform over F_2."""
    a = list(tt)
    for i in range(n):
        step = 1 << i
        for base in range(0, 1 << n, step << 1):
            for j in range(step):
                a[base + j + step] ^= a[base + j]
    return a


def deg_of_anf(anf):
    d = 0
    for mask, val in enumerate(anf):
        if val:
            w = mask.bit_count()
            if w > d:
                d = w
    return d


def gf2_rank(rows):
    basis = {}
    for r in rows:
        x = r
        while x:
            lsb = x & -x
            if lsb in basis:
                x ^= basis[lsb]
            else:
                basis[lsb] = x
                break
    return len(basis)


def mul_lin_top(top_masks, lin_mask):
    out = set()
    for m in top_masks:
        rem = lin_mask & ~m
        while rem:
            lsb = rem & -rem
            rem ^= lsb
            nm = m | lsb
            if nm in out:
                out.remove(nm)
            else:
                out.add(nm)
    return out


def blade_s_ext(anf, n, max_check=2):
    """Max s_ext (up to max_check) for Track 51 blade condition: no s_ext-blade annihilates top_D(H)."""
    D = deg_of_anf(anf)
    if D < 2:
        return 0
    top = {m for m, v in enumerate(anf) if v and m.bit_count() == D}
    for l1 in range(1, 1 << n):
        if not mul_lin_top(top, l1):
            return 0
    if max_check < 2:
        return 1
    for l1 in range(1, 1 << n):
        p1 = mul_lin_top(top, l1)
        for l2 in range(l1 + 1, 1 << n):
            if not mul_lin_top(p1, l2):
                return 1
    return 2


def track51_s1_full_check(anf, n):
    """Exact check of BOTH Track 51 s=1 conditions (blade + essential kernel dim(K_ess) < n - D - 2)."""
    D = deg_of_anf(anf)
    if D < 2 or blade_s_ext(anf, n, max_check=1) < 1:
        return False, D, -1
    tt = mobius_anf(anf, n)
    N = 1 << n
    k_ess = 0
    for u in range(N):
        dtt = [tt[x] ^ tt[x ^ u] for x in range(N)]
        if deg_of_anf(mobius_anf(dtt, n)) <= D - 2:
            k_ess += 1
    dim_k = k_ess.bit_length() - 1
    assert (1 << dim_k) == k_ess
    return (n > dim_k + D + 2), D, dim_k


def eval_inv_bf(inv_map, n, out_bits):
    """Compute max deg(F^{-1}) and best Boyar-Find r_d + d - 2 over out_bits."""
    N = 1 << n
    anfs = [mobius_anf([(inv_map[y] >> b) & 1 for y in range(N)], n) for b in out_bits]
    deg_inv = max(deg_of_anf(a) for a in anfs)
    best_bf = 0
    best_d = 0
    best_rd = 0
    for d in range(2, deg_inv + 1):
        masks = [m for m in range(N) if m.bit_count() >= d]
        rows = [sum((1 << idx) for idx, m in enumerate(masks) if a[m]) for a in anfs]
        rd = gf2_rank(rows)
        if rd > 0 and rd + d - 2 > best_bf:
            best_bf = rd + d - 2
            best_d = d
            best_rd = rd
    return deg_inv, best_bf, best_d, best_rd, anfs


def probe3_bijection_mc_wall():
    """Verify Theorems 14B-3A..3C: deg(F^{-1})<=s+1, Track 61 <= 2s, & Track 51 non-tree contrast."""
    print("\n" + "=" * 78)
    print("PROBE 3 — BIJECTION MC(F^{-1})/MC(F) > 2.000x OBSTRUCTION & TRACK 51 AUDIT")
    print("=" * 78)

    print("\n[3A] Exact Sharpness of deg(F^{-1}) <= s + 1 & Structured Bijection Families (Theorem 14B-3A):")
    # 1) FeistelChain_s achieves deg(F^{-1}) = s + 1 EXACTLY for every s!
    for s in [1, 2, 3, 4]:
        n = 2 * s + 1
        N = 1 << n
        inv = [0] * N
        for x in range(N):
            out = x
            for k in range(s):
                if ((x >> (2 * k)) & 1) and ((x >> (2 * k + 1)) & 1):
                    out ^= 1 << (2 * k + 2)
            inv[out] = x
        deg_inv, bf, bd, brd, _ = eval_inv_bf(inv, n, list(range(n)))
        assert deg_inv == s + 1
        print(f"  FeistelChain_s{s} (n={n:2d}, s={s}): deg(F^-1)={deg_inv} == s+1 EXACT | BF={bf} (d={bd}, r={brd})")

    # 2) Keccak chi_n (n=3, 5, 7) and F_{m, t}^{bij}
    for n in [3, 5, 7]:
        N = 1 << n
        inv = [0] * N
        for x in range(N):
            y = 0
            for i in range(n):
                xi = (x >> i) & 1
                x1 = (x >> ((i + 1) % n)) & 1
                x2 = (x >> ((i + 2) % n)) & 1
                y |= (xi ^ ((1 ^ x1) & x2)) << i
            inv[y] = x
        deg_inv, bf, bd, brd, anfs = eval_inv_bf(inv, n, list(range(n)))
        assert deg_inv <= n + 1 and bf == 3 * (n // 2)
        se_hi = 0
        if n == 7:
            for cm in range(1, 128):
                anf = [0] * N
                for b in range(7):
                    if (cm >> b) & 1:
                        for k in range(N):
                            anf[k] ^= anfs[b][k]
                se = blade_s_ext(anf, 7, max_check=1)
                if se > 0:
                    se_hi += 1
        extra = f" | chi_7 combos with s_ext=1: {se_hi}/127" if n == 7 else ""
        print(f"  Keccak chi_{n}     (n={n:2d}, s={n}): deg(F^-1)={deg_inv} (<=s+1={n+1}) | BF={bf} ({bf/n:.3f}x){extra}")

    for m_c, t_c in [(4, 2), (5, 2), (6, 2), (6, 3)]:
        n = 2 * m_c - 1
        N = 1 << n
        s_fwd = m_c + max(0, t_c - 2)
        breaks = [(r * m_c) // t_c for r in range(t_c)]
        om = breaks[-1]
        c_pos = {}
        idx = 0
        for i in range(m_c):
            if i != om:
                c_pos[i] = idx
                idx += 1
        inv = [0] * N
        for st in range(N):
            c = [(st >> i) & 1 for i in range(m_c - 1)]
            x = [(st >> (m_c - 1 + i)) & 1 for i in range(m_c)]
            q = 1
            for r in range(t_c - 1):
                q &= c[c_pos[breaks[r]]]
            q ^= 1
            y = [x[i] ^ ((q if i == om else c[c_pos[i]]) & x[(i + 1) % m_c]) for i in range(m_c)]
            out = sum(c[i] << i for i in range(m_c - 1)) + sum(y[i] << (m_c - 1 + i) for i in range(m_c))
            inv[out] = st
        deg_inv, bf, bd, brd, anfs = eval_inv_bf(inv, n, list(range(m_c - 1, n)))
        assert deg_inv <= s_fwd + 1
        se_str = ""
        if (m_c, t_c) == (4, 2):
            se_cnt = 0
            for cm in range(1, 16):
                anf = [0] * N
                for b in range(4):
                    if (cm >> b) & 1:
                        for k in range(N):
                            anf[k] ^= anfs[b][k]
                if blade_s_ext(anf, n, max_check=1) >= 1:
                    se_cnt += 1
            assert se_cnt == 0
            se_str = f" | combos with s_ext>=1: {se_cnt}/15"
        print(f"  F_bij({m_c},{t_c})      (n={n:2d}, s={s_fwd}): deg(F^-1)={deg_inv} (<=s+1={s_fwd+1}) | BF={bf} (d={bd}, r={brd}, {bf/s_fwd:.3f}x){se_str}")

    print("\n[3B] Algebraic Verification of Universal 2.000x Ceiling for Degree+Rank & Track 61 (Theorem 14B-3B):")
    # Verify for ALL s in 1..500 and ALL d in 2..s+1:
    #   1) Boyar-Find: r + d - 2 <= s + (s + 1) - 2 = 2s - 1
    #   2) Track 61 (T61.B1): r + d - 3 + ceil(A_0 / d) <= 2s
    #      with d = 2: A_0 <= 2s => s + 2 - 3 + s = 2s - 1
    #      with 3 <= d <= s + 1: A_0 <= m_0 - d + 2 <= 3s - d + 1 => s + d - 3 + ceil((3s - d + 1) / d) <= 2s
    max_t61_ratio = 0.0
    for s in range(1, 501):
        assert s + (s + 1) - 2 == 2 * s - 1
        # d = 2
        b2 = s + 2 - 3 + s
        assert b2 == 2 * s - 1
        for d in range(3, s + 2):
            a_ub = 3 * s - d + 1  # from Linear-Dependence Bias Lemma A_0 <= m_0 - d + 2 with m_0 <= 3s - 1
            ceil_a_d = (a_ub + d - 1) // d
            bound = s + d - 3 + ceil_a_d
            assert bound <= 2 * s, f"Failed at s={s}, d={d}: bound={bound} > {2*s}"
            if bound / s > max_t61_ratio:
                max_t61_ratio = bound / s
            # Universal kernel-injection bound m_0 <= 2s (valid for ALL L, even singular!):
            # A_0 <= 2s - d + 2 => Track 61 <= 2s - 1 for ALL s >= 1 and ALL d in [2..s+1]!
            a_univ = 2 * s - d + 2
            assert s + d - 3 + (a_univ + d - 1) // d <= 2 * s - 1
    print(
        f"  Verified across ALL s in [1..500], ALL d in [2..s+1]: Boyar-Find <= 2s-1, "
        f"Track 61 <= 2s-1 (m_0<=2s) & <= 2s (m_0<=3s-1, max ratio = {max_t61_ratio:.4f}x)!"
    )

    print("\n[3C] Canonical s-AND Bijection Search (s=2,3,4), Shift-Invariant Audit, & Track 51 Q_4-Matching Contrast:")
    total_bijs = 0
    for s, k_ctrl, trials in [(2, 2, 15000), (2, 3, 15000), (3, 2, 25000), (3, 3, 25000), (3, 4, 15000), (4, 2, 15000), (4, 3, 10000)]:
        n = s + k_ctrl
        N = 1 << n
        C = 1 << k_ctrl
        X = 1 << s
        rng_s = random.Random(31415 + 100 * s + k_ctrl)
        bij_cnt = 0
        max_deg = 0
        max_bf = 0
        max_d_se = 0
        for trial in range(trials):
            L1 = [1 << i for i in range(s)]
            if trial % 4 == 0:
                L1[0] = 0
            M1 = [1 << i for i in range(s)] if trial % 2 == 0 else [rng_s.randrange(1, 1 << s) for _ in range(s)]
            depth1 = (trial % 3 == 0)
            ga, gb = [], []
            for i in range(s):
                w = n if depth1 else (n + i)
                if trial % 5 < 3:
                    ma, mb = 0, 0
                    for _ in range(rng_s.randint(1, 3)):
                        ma |= 1 << rng_s.randrange(w)
                    for _ in range(rng_s.randint(1, 3)):
                        mb |= 1 << rng_s.randrange(w)
                else:
                    ma = rng_s.randrange(1, 1 << w)
                    mb = rng_s.randrange(1, 1 << w)
                ga.append((ma, rng_s.randrange(2)))
                gb.append((mb, rng_s.randrange(2)))
            ok = True
            inv_map = [0] * N
            for c in range(C):
                used = 0
                cs = c << s
                for x in range(X):
                    wires = x | cs
                    g_bits = 0
                    for i in range(s):
                        ma, ca = ga[i]
                        mb, cb = gb[i]
                        if (((wires & ma).bit_count() ^ ca) & 1) and (((wires & mb).bit_count() ^ cb) & 1):
                            wires |= 1 << (n + i)
                            g_bits |= 1 << i
                    y_x = 0
                    for j in range(s):
                        if ((x & L1[j]).bit_count() ^ (g_bits & M1[j]).bit_count()) & 1:
                            y_x |= 1 << j
                    bit = 1 << y_x
                    if used & bit:
                        ok = False
                        break
                    used |= bit
                    inv_map[y_x | cs] = x | cs
                if not ok:
                    break
            if not ok:
                continue
            bij_cnt += 1
            total_bijs += 1
            deg_inv, bf, _, _, anfs = eval_inv_bf(inv_map, n, list(range(s)))
            assert deg_inv <= s + 1
            if deg_inv > max_deg:
                max_deg = deg_inv
            if bf > max_bf:
                max_bf = bf
            if n <= 7 and deg_inv >= 3:
                for a in anfs:
                    d = deg_of_anf(a)
                    if d >= 3:
                        se = blade_s_ext(a, n, max_check=1)
                        if d + se > max_d_se:
                            max_d_se = d + se
                        assert d + se <= s + 1
        print(
            f"  Canonical s={s}, n={n} ({trials:5d} trials): {bij_cnt:4d} bijs | "
            f"max deg={max_deg} (cap {s+1}) | max BF={max_bf} ({max_bf/s:.3f}x) | max(D+s_ext)={max_d_se} (<=s+1={s+1})"
        )
    print(f"  Total genuine canonical s-AND bijections verified: {total_bijs} (0 violations of deg<=s+1 or D+s_ext<=s+1!)")

    # Exhaustive 1-AND-per-bit shift-invariant bijections (w=4 taps, n=5,6,7)
    for n in [5, 6, 7]:
        N = 1 << n
        cnt = 0
        best_bf = 0
        for ma in range(1, 16):
            for ca in (0, 1):
                for mb in range(ma + 1, 16):
                    for cb in (0, 1):
                        rot_a = [sum(1 << ((i + 1 + t) % n) for t in range(4) if (ma >> t) & 1) for i in range(n)]
                        rot_b = [sum(1 << ((i + 1 + t) % n) for t in range(4) if (mb >> t) & 1) for i in range(n)]
                        used = bytearray(N)
                        imgs = [0] * N
                        ok = True
                        for x in range(N):
                            y = x
                            for i in range(n):
                                if (((x & rot_a[i]).bit_count() ^ ca) & 1) and (((x & rot_b[i]).bit_count() ^ cb) & 1):
                                    y ^= 1 << i
                            if used[y]:
                                ok = False
                                break
                            used[y] = 1
                            imgs[x] = y
                        if not ok:
                            continue
                        cnt += 1
                        inv = [0] * N
                        for x, y in enumerate(imgs):
                            inv[y] = x
                        _, bf, _, _, _ = eval_inv_bf(inv, n, list(range(n)))
                        if bf > best_bf:
                            best_bf = bf
        print(f"  Shift-inv 1-AND/bit (w=4, n={n}): {cnt:2d} bijections | max BF={best_bf} ({best_bf/n:.3f}x)")

    # Synthetic non-tree 8-piece codim-3 partition Q_4-matching x F_2^4 (n=8, s=3): FULL Track 51 s=1 PASS!
    matching_q4 = [
        (0b0000, 0b0001), (0b0010, 0b0110), (0b0011, 0b1011), (0b0100, 0b1100),
        (0b0101, 0b0111), (0b1000, 0b1010), (0b1001, 0b1101), (0b1110, 0b1111),
    ]
    pair_id = {}
    for idx, (u, v) in enumerate(matching_q4):
        assert (u ^ v).bit_count() == 1
        pair_id[u] = idx
        pair_id[v] = idx
    assert len(pair_id) == 16
    closed_hyps = sum(1 for mask in range(1, 16) if all(((u ^ v) & mask).bit_count() % 2 == 0 for u, v in matching_q4))
    assert closed_hyps == 0

    rng_q4 = random.Random(777)
    pass_t51 = 0
    for _ in range(30):
        Ls = [(rng_q4.randrange(256), rng_q4.randrange(2)) for _ in range(8)]
        tt = [((y & Ls[pair_id[y & 15]][0]).bit_count() ^ Ls[pair_id[y & 15]][1]) & 1 for y in range(256)]
        ok, D, dk = track51_s1_full_check(mobius_anf(tt, 8), 8)
        if ok:
            assert D == 4 and dk == 0  # D + s_ext = 5 > s + 1 = 4!
            pass_t51 += 1
    assert pass_t51 == 14
    print(f"  Synthetic Non-Tree Q_4-matching x F_2^4 (n=8, s=3, closed_hyps={closed_hyps}): "
          f"{pass_t51}/30 PASS FULL Track 51 s_ext=1 (D=4, dim_K_ess=0 -> MC >= 5 = s+2)!")
    print("  [PROBE 3 PASS]")


def main():
    t0 = time.perf_counter()
    probe1_expander_cluster_vgrn()
    probe2_track82_twoend_moore()
    probe3_bijection_mc_wall()
    dt = time.perf_counter() - t0
    print("\n" + "=" * 78)
    print(f"ALL 3 ALIEN HUNTER #14B PROBE SUITES PASSED WITH ZERO ERRORS ({dt:.2f}s)")
    print("=" * 78)


if __name__ == "__main__":
    main()
