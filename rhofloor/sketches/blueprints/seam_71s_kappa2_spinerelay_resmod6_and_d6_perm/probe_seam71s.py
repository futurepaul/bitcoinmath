"""Exact finite diagnostics for Seam 71S. Zero floats, zero asserts."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product


def check(cond, name):
    if not cond:
        raise ValueError(name)


def same(actual, expected, name):
    if actual != expected:
        raise ValueError(f"{name}: {actual!r} != {expected!r}")


def rank_mod(rows, p):
    pivots = {}
    for raw in rows:
        row = [v % p for v in raw]
        for i in range(len(row)):
            a = row[i]
            if not a:
                continue
            if i not in pivots:
                inv = pow(a, -1, p)
                pivots[i] = [(x * inv) % p for x in row]
                break
            row[:] = [(x - a * y) % p for x, y in zip(row, pivots[i], strict=True)]
    return len(pivots)


def inv_f3(rows):
    n = len(rows)
    mat = [[v % 3 for v in r] + [int(i == j) for j in range(n)] for i, r in enumerate(rows)]
    for col in range(n):
        piv = next((r for r in range(col, n) if mat[r][col]), None)
        if piv is None:
            return None
        mat[col], mat[piv] = mat[piv], mat[col]
        inv = 1 if mat[col][col] == 1 else 2
        mat[col] = [(x * inv) % 3 for x in mat[col]]
        for r in range(n):
            if r != col and mat[r][col]:
                f = mat[r][col]
                mat[r] = [(x - f * y) % 3 for x, y in zip(mat[r], mat[col], strict=True)]
    return tuple(tuple(mat[i][n + j] for i in range(n)) for j in range(n))


def prod_ext_f3(cols):
    poly = {0: 1}
    for c in cols:
        nxt = {}
        for mask, val in poly.items():
            for i, ci in enumerate(c):
                if ci and not (mask & (1 << i)):
                    nm = mask + (1 << i)
                    nxt[nm] = (nxt.get(nm, 0) + val * ci) % 3
        poly = {k: v for k, v in nxt.items() if v}
    return poly


def longest_dag_path(n_verts, adj, blocked):
    dp = [0] * n_verts
    best = 0
    for u in range(n_verts - 1, -1, -1):
        if u in blocked:
            continue
        cur = 0
        for v in adj[u]:
            if v not in blocked and 1 + dp[v] > cur:
                cur = 1 + dp[v]
        dp[u] = cur
        if cur > best:
            best = cur
    return best


def relay_stop():
    j_step = 6
    n0 = j_step * j_step
    adj = [[] for _ in range(n0)]
    indeg = [0] * n0
    jump_edges = []
    for u in range(n0):
        if u + 1 < n0:
            adj[u].append(u + 1)
            indeg[u + 1] += 1
        if u + j_step < n0:
            v_jmp = u + j_step
            adj[u].append(v_jmp)
            indeg[v_jmp] += 1
            jump_edges.append((u, v_jmp))
    same(indeg, [0] + [1] * (j_step - 1) + [2] * (n0 - j_step), "exact tilted-grid indegrees")
    check(max(len(a) for a in adj) <= 2, "tilted-grid outdegree two")

    desc = [set() for _ in range(n0)]
    for u in range(n0 - 1, -1, -1):
        cur = {u}
        for v in adj[u]:
            cur |= desc[v]
        desc[u] = cur
        same(len(cur), n0 - u, "tilted-grid descendant potential")
    for u, v in jump_edges:
        check(0 <= u < v < n0, "forward jump orientation")
        same(len(desc[u]) - len(desc[v]), j_step, "single-scale descendant drop")

    min_vc = sum((len(range(rem, n0 - j_step, j_step)) + 1) // 2 for rem in range(j_step))
    same(min_vc, 18, "jump-edge minimum vertex cover")

    m0 = longest_dag_path(n0, adj, set())
    m1 = min(longest_dag_path(n0, adj, {a}) for a in range(n0))
    m2 = min(longest_dag_path(n0, adj, {a, b}) for a, b in combinations(range(n0), 2))
    check(m1 >= (j_step // 2 - 1) * j_step and m2 >= (j_step // 2 - 2) * j_step, "clean-row-pair bound")
    same((m0, m1, m2), (35, 30, 25), "exact H_{36,6} cut spectrum")

    sc_n = 11
    sc_adj = [list(range(1, sc_n))] + [[k + 1] if k + 1 < sc_n else [] for k in range(1, sc_n)]
    sc_in = [0] * sc_n
    for vs in sc_adj:
        for v in vs:
            sc_in[v] += 1
    same(sc_in, [0, 1] + [2] * (sc_n - 2), "shortcut center indegrees")
    post_del = longest_dag_path(sc_n, sc_adj, {0})
    same(post_del, 9, "unconfined spine after center deletion")

    fano = ((0, 1, 3), (1, 2, 4), (2, 3, 5), (3, 4, 6), (4, 5, 0), (5, 6, 1), (6, 0, 2))
    f_par = [[] for _ in range(77)]
    top_terms = tuple(range(14))
    for p in range(7):
        u_p = 14 + p
        f_par[u_p] = [2 * p, 2 * p + 1]
        f_par[21 + 2 * p] = [u_p]
        f_par[21 + 2 * p + 1] = [u_p]
    inc_out = [[] for _ in range(7)]
    for l_idx, pts in enumerate(fano):
        for p in pts:
            inc_out[p].append(l_idx)
    head_relays = []
    bot_terms = []
    for l_idx, pts in enumerate(fano):
        base = 35 + 4 * l_idx
        head_relays.append(base + 1)
        srcs = [21 + 2 * p + (inc_out[p].index(l_idx) // 2) for p in pts]
        f_par[base] = [srcs[0], srcs[1]]
        f_par[base + 1] = [base, srcs[2]]
        f_par[base + 2] = [base + 1]
        f_par[base + 3] = [base + 2]
        b0, b1 = 63 + 2 * l_idx, 64 + 2 * l_idx
        f_par[b0] = [base + 3]
        f_par[b1] = [base + 3]
        bot_terms.extend((b0, b1))

    f_adj = [[] for _ in range(77)]
    for v, ps in enumerate(f_par):
        check(len(ps) <= 2, "Fano spine indegree two")
        for u in ps:
            f_adj[u].append(v)
    check(all(len(f_adj[21 + 2 * p]) == 2 and len(f_adj[22 + 2 * p]) == 1 for p in range(7)),
          "Fano split outdegrees")

    all_terms = {*top_terms, *bot_terms}
    same(len(all_terms), 28, "twenty-eight Fano terminals")
    d_nodes = [v for v in range(77) if v not in all_terms]
    anc_y = {z: set() for z in d_nodes}
    sum_dplus = 0
    for t in top_terms:
        stack = [v for v in f_adj[t] if v not in all_terms]
        seen = set(stack)
        while stack:
            z = stack.pop()
            for nxt in f_adj[z]:
                if nxt not in all_terms and nxt not in seen:
                    seen.add(nxt)
                    stack.append(nxt)
        sum_dplus += len(seen)
        for z in seen:
            anc_y[z].add(t)

    sum_anc = sum(len(anc_y[z]) for z in d_nodes)
    same(sum_anc, sum_dplus, "exact anc_y double-counting identity")
    same(sum_anc, 196, "exact Fano anc_y volume")
    for z in d_nodes:
        for nxt in f_adj[z]:
            if nxt in anc_y:
                check(anc_y[z] <= anc_y[nxt], "monotone anc_y along D")

    def comp_edges(cut_set):
        total = 0
        for src in cut_set:
            stack = list(f_adj[src])
            seen = set(stack)
            hits = set()
            while stack:
                z = stack.pop()
                if z in cut_set:
                    hits.add(z)
                    continue
                for nxt in f_adj[z]:
                    if nxt not in seen:
                        seen.add(nxt)
                        stack.append(nxt)
            total += len(hits)
        return total

    raw_e = comp_edges(all_terms)
    rel_e = comp_edges({*all_terms, *head_relays})
    same((raw_e, rel_e), (84, 56), "Fano head-relay edge collapse")

    lam = (Fraction(4), Fraction(49, 32), Fraction(1, 2))
    abel_tau = max(sum(lam[i:]) / lam[i] for i in range(3))
    jump_dens = Fraction(len(jump_edges), n0)
    same((abel_tau, jump_dens), (Fraction(193, 128), Fraction(5, 6)), "Abel ratio vs jump density")
    return ((m0, m1, m2), min_vc, post_del, (sum_anc, raw_e, rel_e), (abel_tau, jump_dens))


def perm_d6_pinch():
    vecs4 = [v for v in product(range(3), repeat=4) if any(v)]
    u3_cnt = 0
    u3_sol_sum = 0
    for l12, l13, l23 in product(range(3), repeat=3):
        if (l12 != 0) + (l13 != 0) + (l23 != 0) < 2:
            continue
        u3_cnt += 1
        good = [
            v for v in vecs4
            if (l12 * v[0] * v[1] + l13 * v[0] * v[2] + l23 * v[1] * v[2]) % 3 == 0
            and (v[1] * (l13 * v[0] + l23 * v[1])) % 3 == 0
            and (v[2] * (l12 * v[0] + l23 * v[2])) % 3 == 0
            and (v[2] * (l12 * v[1] + l13 * v[2])) % 3 == 0
            and (v[1] * (l13 * v[2] + l12 * v[1])) % 3 == 0
        ]
        check(rank_mod(good, 3) <= 3, "dim P_4 = 1 |U|=3 rank<=3")
        u3_sol_sum += len(good)

    pairs4 = list(combinations(range(4), 2))
    triples4 = list(combinations(range(4), 3))
    u4_proj = []
    for lam in product(range(3), repeat=6):
        nz = [x for x in lam if x]
        if nz and nz[0] == 1:
            used = {k for (i, j), val in zip(pairs4, lam, strict=True) if val for k in (i, j)}
            if len(used) == 4:
                u4_proj.append(lam)
    same(len(u4_proj), 318, "projective |U|=4 quartic graphs")

    perm_quads = []
    for i in range(4):
        rem = [x for x in range(4) if x != i]
        for j in rem:
            r0, r1 = [x for x in rem if x != j]
            for p, q in ((r0, r1), (r1, r0)):
                perm_quads.append((i, j, p, q, triples4.index(tuple(sorted((i, p, q))))))

    match_cnt = 0
    star_cnt = 0
    for lam in u4_proj:
        ld = {}
        for (i, j), val in zip(pairs4, lam, strict=True):
            ld[(i, j)] = val
            ld[(j, i)] = val
        if (ld[(0, 1)] and ld[(2, 3)]) or (ld[(0, 2)] and ld[(1, 3)]) or (ld[(0, 3)] and ld[(1, 2)]):
            match_cnt += 1
        else:
            star_cnt += 1
        q_zeros = [v for v in vecs4
                   if sum(val * v[i] * v[j] for (i, j), val in zip(pairs4, lam, strict=True)) % 3 == 0]
        act = [(i, j, p, t_idx, ld[(j, q)]) for i, j, p, q, t_idx in perm_quads]
        for c3 in product(range(3), repeat=4):
            good = [v for v in q_zeros
                    if all((ljq * v[j] * v[j] + c3[t_idx] * v[i] * v[p]) % 3 == 0
                           for i, j, p, t_idx, ljq in act)]
            check(len(good) < 4 or rank_mod(good, 3) < 4, "dim P_4 = 1 |U|=4 rank<4")
    same((match_cnt, star_cnt), (302, 16), "|U|=4 matching vs star split")

    nwz4 = [(1,) + tail for tail in product((1, 2), repeat=3)]
    perm4_nz = 0
    had4_cnt = 0
    mons3 = [m for m in range(16) if m.bit_count() == 3]
    for c_rows in combinations(nwz4, 4):
        c_inv = inv_f3(c_rows)
        if c_inv is None:
            continue
        if prod_ext_f3(c_inv):
            perm4_nz += 1
        else:
            p3_rows = [[prod_ext_f3(comb).get(m, 0) for m in mons3] for comb in combinations(c_inv, 3)]
            same(rank_mod(p3_rows, 3), 4, "H_4 inverse cubic rank 4")
            had4_cnt += 1
    same((perm4_nz, had4_cnt), (34, 24), "(2,4) block dichotomy")

    b_top = ((1, 1, 1, 0, 0, 0), (1, 1, 2, 0, 0, 0), (0, 0, 0, 1, 1, 1), (0, 0, 0, 1, 1, 2))
    u_vec, v_vec = (1, 2, 0, 0, 0, 0), (0, 0, 0, 1, 2, 0)
    m_no3, m_no6 = 63 ^ 4, 63 ^ 32
    k222_tot = 0
    prim_k = 0
    skew_k = 0
    norm6 = [(1,) + tail for tail in product((1, 2), repeat=5)]
    for b5 in norm6:
        for b6 in norm6:
            cols = inv_f3(b_top + (b5, b6))
            if cols is None:
                continue
            k222_tot += 1
            same(rank_mod([cols[4], cols[5], u_vec, v_vec], 3), 2, "span(y5,y6)==span(u,v)")
            al = [(2 * cols[m][1]) % 3 for m in range(4)]
            be = [(2 * cols[m][4]) % 3 for m in range(4)]
            cu3 = (((1 + al[0]) * be[1] + (1 + al[1]) * be[0]) * (be[2] - be[3])
                   + be[0] * be[1] * (al[2] - al[3])) % 3
            cv6 = (((1 + be[2]) * al[3] + (1 + be[3]) * al[2]) * (al[0] - al[1])
                   + al[2] * al[3] * (be[0] - be[1])) % 3
            pu = prod_ext_f3(cols[:4] + (u_vec,))
            pv = prod_ext_f3(cols[:4] + (v_vec,))
            same(cu3, pu.get(m_no3, 0), "closed-form C_{u,no3}")
            same(cv6, pv.get(m_no6, 0), "closed-form C_{v,no6}")
            if cu3 or cv6:
                prim_k += 1
            elif pu.get(m_no6, 0) or pv.get(m_no3, 0):
                skew_k += 1
    same((k222_tot, prim_k, skew_k), (416, 392, 24), "(3,3) k=2,2,2 elimination")

    reps = (
        ((1, 1, 0, 0, 0, 0), (1, 2, 0, 0, 0, 0), (0, 0, 1, 1, 0, 0),
         (0, 0, 1, 2, 0, 0), (0, 0, 0, 1, 1, 2), (0, 0, 0, 2, 2, 2)),
        ((0, 1, 0, 0, 2, 0), (1, 0, 0, 2, 0, 2), (1, 0, 0, 1, 0, 1),
         (0, 1, 2, 1, 1, 0), (0, 0, 1, 1, 0, 0), (0, 0, 1, 2, 0, 0)),
        ((0, 0, 1, 1, 1, 2), (1, 1, 0, 0, 0, 0), (0, 0, 1, 2, 1, 2),
         (0, 0, 1, 0, 0, 2), (0, 0, 1, 0, 0, 1), (1, 2, 0, 0, 0, 0)),
        ((0, 0, 1, 1, 1, 2), (1, 1, 0, 0, 0, 0), (0, 0, 1, 2, 1, 2),
         (0, 0, 1, 0, 0, 2), (0, 0, 1, 0, 0, 1), (1, 2, 0, 0, 0, 1)),
    )
    profs = []
    for cols in reps:
        b_inv = inv_f3(tuple(tuple(cols[m][i] for m in range(6)) for i in range(6)))
        check(b_inv is not None, "invertible boundary rep")
        check(rank_mod([[x * x % 3 for x in r] for r in b_inv], 3) in (3, 4), "rank(B^2) in {3,4}")
        prof = tuple(
            rank_mod([[prod_ext_f3(comb).get(m, 0) for m in range(64) if m.bit_count() == j]
                      for comb in combinations(cols, j)], 3)
            for j in range(1, 7)
        )
        check(2 <= prof[3] <= 3 and prof[4] == 0 and prof[5] == 0, "pinched dim P_4 in {2,3}")
        profs.append(prof)

    m9 = reps[0]
    m9_p = {j: [f for f in (prod_ext_f3(c) for c in combinations(m9, j)) if f] for j in (2, 3, 4)}
    perm_kills = 0
    for perm in permutations(range(6)):
        hit = False
        for j in (2, 4, 3):
            for f1 in m9_p[j]:
                for f2 in m9_p[6 - j]:
                    tot = 0
                    for m1, v1 in f1.items():
                        kc = 63 ^ m1
                        om = sum(1 << perm[i] for i in range(6) if (kc >> i) & 1)
                        tot += v1 * f2.get(om, 0)
                    if tot % 3 != 0:
                        hit = True
                        break
                if hit:
                    break
            if hit:
                break
        if hit:
            perm_kills += 1
    same(perm_kills, 720, "all 720 M_9 permutations complete")
    return ((u3_cnt, u3_sol_sum, match_cnt, star_cnt), (perm4_nz, had4_cnt),
            (k222_tot, prim_k, skew_k), tuple(profs), perm_kills)


def tallbank_and_frege():
    g_ratios = []
    for p in (2, 3):
        r, delta = 3, 4
        for l_dim in (1, 2, 3):
            num = 1
            den = 1
            for j in range(l_dim):
                num *= p ** (r - j) - 1
                den *= p ** (l_dim - j) - 1
            lhs = Fraction(num, den * (p ** ((r + delta) * l_dim)))
            rhs = Fraction(4, p ** (l_dim * l_dim + delta * l_dim))
            check(lhs < rhs, "Gaussian binomial tall-surplus bound")
            g_ratios.append(lhs / rhs)

    d_lay, b0, h_cut, delta_b = 3, 1, 8, 288
    check(4 * d_lay * d_lay * h_cut <= delta_b, "uniform-cutoff surplus regime")
    t1_exp = d_lay * h_cut * (2 * d_lay * h_cut + b0) - (h_cut - b0) * delta_b
    t2_exp = d_lay * h_cut * (2 * d_lay * h_cut + b0 + 1) - 2 * d_lay * h_cut * (2 * d_lay * h_cut + 1 + delta_b)
    tgt_exp = -(3 * delta_b * h_cut) // 16
    check(t1_exp <= tgt_exp and t2_exp <= tgt_exp, "uniform-cutoff tiers <= -3*Delta*h/16")

    zeta_pows = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))
    q_mods = []
    for k in range(1, 6):
        a, b = 1 + zeta_pows[k][0], zeta_pows[k][1]
        nsq = a * a + a * b + b * b
        check(nsq <= 3, "mod-6 character contraction <= 3/4")
        q_mods.append(nsq)
    same(tuple(q_mods), (3, 1, 0, 1, 3), "Z[zeta_6] contraction spectrum")

    base_bank = (1, 1, 2, 2, 3, 5, 1)
    u_dir = (1, 0, 2, 1, 4, 3, 5)
    attained = 0
    min_ways = 1 << 7
    for z0, z1, z2 in product((0, 1), repeat=3):
        phi = (z0 * z1 + 2 * z1 * z2 + 3 * z0 * z2) % 6
        resp = [((a + phi * u) % 6) for a, u in zip(base_bank, u_dir, strict=True)]
        cnts = Counter(sum(resp[i] for i in range(7) if (mask >> i) & 1) % 6 for mask in range(1 << 7))
        for res in range(6):
            check(cnts[res] > 0, "pointwise mod-6 bank surjectivity")
            attained += 1
            if cnts[res] < min_ways:
                min_ways = cnts[res]
    same((attained, min_ways), (48, 20), "adaptive nonlinear mod-6 bank coverage")

    dnf_terms = ((0, 1), (0, 1, 2), (0, 1, 3), (0, 1, 4), (2, 3), (2, 3, 4), (0, 2, 3))
    scr_core = ((0, 1), (2, 3))
    check(all(any(set(s) <= set(t) for s in scr_core) for t in dnf_terms), "upward-containment screen")
    pw_matches = 0
    for x in product((0, 1), repeat=5):
        g_val = int(any(all(x[i] for i in t) for t in dnf_terms))
        s_val = int(any(all(x[i] for i in s) for s in scr_core))
        same(g_val, s_val, "#175 screen pointwise replay")
        pw_matches += 1

    p_star = Fraction(1, 5)
    theta = Fraction((2 * p_star) ** 2, (1 - p_star) ** 2)
    same(theta, Fraction(1, 4), "#112 theta at a=2,b0=1,p=1/5")
    undec_mean = 1 + p_star * p_star
    same((undec_mean, Fraction(1, 1 - theta)), (Fraction(26, 25), Fraction(4, 3)), "#112 weight mean")
    check(undec_mean not in (0, 1), "#112 weight non-Boolean")

    surv_w2 = (1 - Fraction(1, 4)) ** 2
    surv_w6 = (1 - Fraction(1, 4)) ** 6
    same((surv_w2, surv_w6), (Fraction(9, 16), Fraction(729, 4096)), "dyadic width survival gap")
    return ((g_ratios[0], g_ratios[3]), (t1_exp, t2_exp, tgt_exp), tuple(q_mods),
            (attained, min_ways), (pw_matches, undec_mean, surv_w2, surv_w6))


def evidence():
    return dict(relay=relay_stop(), perm6=perm_d6_pinch(), tall_frege=tallbank_and_frege())


EXPECTED = {
    "relay": ((35, 30, 25), 18, 9, (196, 84, 56), (Fraction(193, 128), Fraction(5, 6))),
    "perm6": (
        (20, 232, 302, 16),
        (34, 24),
        (416, 392, 24),
        ((6, 12, 9, 2, 0, 0), (6, 12, 10, 3, 0, 0), (6, 13, 11, 2, 0, 0), (6, 13, 11, 3, 0, 0)),
        720,
    ),
    "tall_frege": (
        (Fraction(7, 16), Fraction(13, 36)),
        (-840, -14976, -432),
        (3, 1, 0, 1, 3),
        (48, 20),
        (32, Fraction(26, 25), Fraction(9, 16), Fraction(729, 4096)),
    ),
}


def data_checks():
    w = evidence()
    tests = {key: (lambda z, k=key: z[k] == EXPECTED[k]) for key in EXPECTED}
    corrupt = {}

    def damage(label, key, pos, value):
        part = list(w[key])
        part[pos] = value
        corrupt[label] = key, {**w, key: tuple(part)}

    damage("broken tilted-grid path survival", "relay", 0, (35, 17, 5))
    damage("sublinear single-scale vertex cover", "relay", 1, 6)
    damage("confined chain after center deletion", "relay", 2, 1)
    damage("uncollapsed Fano spine or broken double count", "relay", 3, (196, 84, 84))
    damage("matched Abel ratio and jump density", "relay", 4, (Fraction(1), Fraction(1)))

    damage("missed |U|=4 star or |U|=3 solution count", "perm6", 0, (20, 0, 318, 0))
    damage("missing Hadamard 4-block dichotomy branch", "perm6", 1, (34, 0))
    damage("unkilled (3,3) mixed k=2,2,2 block", "perm6", 2, (416, 392, 23))
    damage("unpinched quartic dimension 4", "perm6", 3,
           EXPECTED["perm6"][3][:3] + ((6, 11, 10, 4, 0, 0),))
    damage("uncompleted M_9 permutation twist", "perm6", 4, 719)

    damage("loose Gaussian binomial surplus ratio", "tall_frege", 0, (Fraction(1), Fraction(1)))
    damage("positive uniform-cutoff net exponent", "tall_frege", 1, (1, -14976, -432))
    damage("uncontracted order-6 character", "tall_frege", 2, (4, 1, 0, 1, 4))
    damage("missing nonlinear mod-6 bank residue", "tall_frege", 3, (47, 0))
    damage("booleanized #112 weight or zero width-2 survival", "tall_frege", 4,
           (32, Fraction(1), Fraction(0), Fraction(729, 4096)))

    same(len(corrupt), 15, "unique targeted corruptions")
    return w, tests, corrupt


def main():
    w, tests, corrupt = data_checks()
    for key, test in tests.items():
        check(test(w), key)
    for expected, candidate in corrupt.values():
        failure = next((k for k, fn in tests.items() if not fn(candidate)), None)
        same(failure, expected, "first failing obligation")
    for key, value in w.items():
        print(key, value)
    print("targeted", len(corrupt))


if __name__ == "__main__":
    main()
