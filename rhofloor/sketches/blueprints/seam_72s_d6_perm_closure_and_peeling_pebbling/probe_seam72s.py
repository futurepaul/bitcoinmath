"""Exact finite diagnostics for Seam 72S. Zero floats, zero asserts."""
from fractions import Fraction
from itertools import combinations, permutations, product


def check(cond, name):
    if not cond:
        raise ValueError(name)


def same(actual, expected, name):
    if actual != expected:
        raise ValueError(f"{name}: {actual!r} != {expected!r}")


def rref3(rows, keep_src=None):
    pivs, kept = {}, []
    for idx, raw in enumerate(rows):
        row = [v % 3 for v in raw]
        for i in range(len(row)):
            a = row[i]
            if not a:
                continue
            if i not in pivs:
                pivs[i] = row if a == 1 else [(2 * x) % 3 for x in row]
                if keep_src is not None:
                    kept.append(keep_src[idx])
                break
            row[:] = [(x - a * y) % 3 for x, y in zip(row, pivs[i], strict=True)]
    return (pivs, kept) if keep_src is not None else pivs


def rank3(rows):
    return len(rref3(rows))


def inv_f3(rows):
    n = len(rows)
    mat = [[v % 3 for v in r] + [int(i == j) for j in range(n)] for i, r in enumerate(rows)]
    for col in range(n):
        piv = next((r for r in range(col, n) if mat[r][col]), None)
        if piv is None:
            return None
        mat[col], mat[piv] = mat[piv], mat[col]
        if mat[col][col] == 2:
            mat[col] = [(2 * x) % 3 for x in mat[col]]
        mc = mat[col]
        for r in range(n):
            if r != col and mat[r][col]:
                f = mat[r][col]
                mat[r] = [(x - f * y) % 3 for x, y in zip(mat[r], mc, strict=True)]
    return tuple(tuple(mat[i][n + j] for i in range(n)) for j in range(n))


def prod_ext_f3(cols):
    poly = {0: 1}
    for c in cols:
        nxt = {}
        for m, v in poly.items():
            for i, ci in enumerate(c):
                if ci and not (m & (1 << i)):
                    nm = m + (1 << i)
                    nxt[nm] = (nxt.get(nm, 0) + v * ci) % 3
        poly = {k: v for k, v in nxt.items() if v}
    return poly


SUB6 = tuple((m, -1 if (6 - m.bit_count()) & 1 else 1) for m in range(1, 64))
MONS4 = tuple(m for m in range(64) if m.bit_count() == 4)


def perm6_f3(cols):
    tot = 0
    for mask, sgn in SUB6:
        prod = 1
        for i in range(6):
            s = sum(cols[j][i] for j in range(6) if (mask >> j) & 1) % 3
            if not s:
                prod = 0
                break
            if s == 2:
                prod = 3 - prod
        if prod:
            tot = (tot + sgn * prod) % 3
    return tot


def d2_apply(f_pol, v, nv, only_sd=False):
    out = {}
    for e, coef in f_pol.items():
        for i in range(nv):
            if e[i] == 2 and v[i]:
                nt = e[:i] + (0,) + e[i + 1:]
                if not only_sd or nt.count(2) == 1:
                    out[nt] = (out.get(nt, 0) + coef * 2 * v[i] * v[i]) % 3
        for i in range(nv):
            for j in range(i + 1, nv):
                if e[i] >= 1 and e[j] >= 1 and v[i] and v[j]:
                    nt = e[:i] + (e[i] - 1,) + e[i + 1:j] + (e[j] - 1,) + e[j + 1:]
                    if not only_sd or nt.count(2) == 1:
                        out[nt] = (out.get(nt, 0) + coef * 2 * e[i] * e[j] * v[i] * v[j]) % 3
    return out


def bfs_reach(adj, starts, block):
    st, seen = list(starts), set(starts)
    while st:
        u = st.pop()
        for w in adj[u]:
            if w not in block and w not in seen:
                seen.add(w)
                st.append(w)
    return seen


def comp_edges(adj, cut):
    tot = 0
    for s in cut:
        st, seen, hits = list(adj[s]), set(adj[s]), set()
        while st:
            z = st.pop()
            if z in cut:
                hits.add(z)
            else:
                for w in adj[z]:
                    if w not in seen:
                        seen.add(w)
                        st.append(w)
        tot += len(hits)
    return tot


def norm_proj(v):
    return v if next(x for x in v if x) == 1 else tuple((2 * x) % 3 for x in v)


def perm6_closure():
    p4, t4 = tuple(combinations(range(4), 2)), tuple(combinations(range(4), 3))
    v4 = tuple(v for v in product(range(3), repeat=4) if any(v))

    # 1. Exact Isolated-Monomial Theorem (364 proj quartic graphs x 81 cubics)
    eqs = tuple(
        (p4.index(tuple(sorted((6 - i - p - q, q)))), p4.index(tuple(sorted((i, q)))),
         p4.index(tuple(sorted((p, q)))), t4.index(tuple(sorted((i, p, q)))), i, 6 - i - p - q, p)
        for q in range(4) for i, p in combinations([x for x in range(4) if x != q], 2)
    )
    plams = [l for l in product(range(3), repeat=6) if any(l) and next(x for x in l if x) == 1]
    same(len(plams), 364, "364 projective quartic graphs")
    iso_hits = iso_surv = 0
    for lam in plams:
        vm = []
        for v in v4:
            if sum(lam[k] * v[i] * v[j] for k, (i, j) in enumerate(p4)) % 3:
                continue
            ms = [7, 7, 7, 7]
            for ijq, iiq, ipq, tid, i, j, p in eqs:
                rv = (2 * lam[ijq] * v[j] * v[j] + lam[iiq] * v[i] * v[j] + lam[ipq] * v[p] * v[j]) % 3
                vp = (2 * v[i] * v[p]) % 3
                ms[tid] &= sum(1 << cv for cv in (0, 1, 2) if (rv + cv * vp) % 3 == 0)
                if not ms[tid]:
                    break
            if all(ms):
                vm.append((v, ms))
        if rank3([x[0] for x in vm]) == 4:
            for c0, c1, c2, c3 in product((1, 2, 4), repeat=4):
                surv = [v for v, ms in vm if (ms[0] & c0) and (ms[1] & c1) and (ms[2] & c2) and (ms[3] & c3)]
                iso_surv += len(surv)
                if len(surv) >= 4 and rank3(surv) == 4:
                    iso_hits += 1
    same((iso_hits, iso_surv), (0, 4224), "exact isolated-monomial zero rank-4 hits")

    # 2. Exact d=4 classification (4 dim P_3=1 orbits) & Forced-Row Rank Budget kill of all 1220 H_2 exts
    d4_cfgs = (
        tuple({(2, 1, 1, 0): a, (2, 1, 0, 1): b, (2, 0, 1, 1): c} for a, b, c in ((1, 0, 0), (1, 1, 0), (1, 1, 1)))
        + tuple({(2, 1, 1, 0): a, (1, 2, 1, 0): (l1 * a) % 3, (2, 1, 0, 1): b, (1, 2, 0, 1): (l1 * b) % 3}
                for l1 in (1, 2) for a, b in ((1, 0), (1, 1)))
    )
    sq_m = tuple(tuple(2 if k == i else 0 for k in range(4)) for i in range(4))
    pr_m = tuple(tuple(1 if k in (i, j) else 0 for k in range(4)) for i, j in p4)
    d4_orbs = set()
    for raw_bf in d4_cfgs:
        bf = {k: v for k, v in raw_bf.items() if v}
        pre = []
        for v in v4:
            out = d2_apply(bf, v, 4)
            pm = tuple(sum(1 << cv for cv in (0, 1, 2) if (out.get(pr_m[k], 0) + 2 * cv * v[i] * v[j]) % 3 == 0)
                       for k, (i, j) in enumerate(p4))
            if all(pm):
                pre.append((v, tuple(out.get(m, 0) for m in sq_m), pm, tuple((x * x) % 3 for x in v)))
        sq_terms = (((0, 1), (1, 2), (2, 3)), ((0, 0), (3, 2), (4, 3)),
                    ((1, 0), (3, 1), (5, 3)), ((2, 0), (4, 1), (5, 2)))
        for c in product(range(3), repeat=6):
            cb = tuple(1 << x for x in c)
            good = [
                v for v, bs, pm, w in pre
                if all(pm[k] & cb[k] for k in range(6))
                and all((bs[j] + 2 * sum(c[k] * w[t] for k, t in sq_terms[j])) % 3 == 0 for j in range(4))
            ]
            if len(good) < 4 or rank3(good) < 4:
                continue
            fp = {**bf, **{tuple(2 if k in ij else 0 for k in range(4)): c[idx] for idx, ij in enumerate(p4) if c[idx]}}
            for dm in combinations(sorted({v for v in good if next(x for x in v if x) == 1}), 4):
                sc = inv_f3(dm)
                if sc is None:
                    continue
                pf = {(0, 0, 0, 0): 1}
                for col in sc:
                    npf = {}
                    for exp, val in pf.items():
                        for i, ci in enumerate(col):
                            if ci and exp[i] < 2:
                                nt = exp[:i] + (exp[i] + 1,) + exp[i + 1:]
                                npf[nt] = (npf.get(nt, 0) + val * ci) % 3
                    pf = {k: v for k, v in npf.items() if v}
                if pf == fp or {k: (2 * v) % 3 for k, v in pf.items()} == fp:
                    d4_orbs.add(min(
                        tuple(sorted(norm_proj(tuple((col[p[i]] * s[i]) % 3 for i in range(4))) for col in sc))
                        for p in permutations(range(4)) for s in product((1, 2), repeat=4)
                    ))
    same(len(d4_orbs), 4, "four d=4 dim P_3=1 orbits")
    check(all({(0, 0, 1, 1), (0, 0, 1, 2)}.issubset(o) for o in d4_orbs), "all d=4 orbits have H_2 pair")

    def rec_rk2(mat):
        pivs = rref3(mat)
        if len(pivs) != 2:
            return ()
        b0, b1 = pivs.values()
        pr = [norm_proj(tuple((c0 * b0[i] + c1 * b1[i]) % 3 for i in range(6)))
              for c0, c1 in ((1, 0), (0, 1), (1, 1), (1, 2))]
        a0, b_idx = next((a, b) for a in range(6) for b in range(6) if mat[a][b])
        out = []
        for r1, r2 in combinations(pr, 2):
            if tuple((x * x) % 3 for x in r1) != tuple((x * x) % 3 for x in r2):
                continue
            diff = [[(r1[a] * r1[b] - r2[a] * r2[b]) % 3 for b in range(6)] for a in range(6)]
            sgn = (mat[a0][b_idx] * diff[a0][b_idx]) % 3
            if [[(sgn * x) % 3 for x in row] for row in diff] == mat:
                out.append((r1, r2))
        return tuple(out)

    def rank_budget_stats(mats, forced):
        out_s = ov_c = 0
        for rv, mat in mats:
            out_cnt = sum(1 for fr in forced if rank3(mat + [list(fr)]) != rv)
            out_s += out_cnt
            if rv + out_cnt > 6:
                ov_c += 1
        return out_s, ov_c

    h2_3_mats = [(2, [[1 if (i, j) in ((2 * k, 2 * k + 1), (2 * k + 1, 2 * k)) else 0 for j in range(6)]
                      for i in range(6)]) for k in range(3)]
    h2_3_forced = tuple(r for _, mat in h2_3_mats for r in rec_rk2(mat)[0])
    same(rank_budget_stats(h2_3_mats, h2_3_forced), (12, 0), "valid H_2^3 passes rank budget")

    ext_tot = ext_kill = budget_out = budget_over = 0
    for u_mat in (((0, 0, 1, 1), (0, 0, 1, 2), (1, 1, 0, 0), (1, 2, 0, 0)),) + tuple(sorted(d4_orbs)):
        p3s = [prod_ext_f3([u_mat[r] for r in range(4) if r != m]) for m in range(4)]
        va = [a for a in product(range(3), repeat=4)
              if all(sum(a[m] * p3s[m].get(k, 0) for m in range(4)) % 3 == 0 for k in range(16))]
        for a, b in product(va, repeat=2):
            cols = ((1, 1, 0, 0, 0, 0), (1, 2, 0, 0, 0, 0)) + tuple((a[m], b[m]) + u_mat[m] for m in range(4))
            pols = [p for p in (prod_ext_f3(c) for c in combinations(cols, 4)) if p]
            _, basis = rref3([[p.get(m, 0) for m in MONS4] for p in pols], pols)
            if len(basis) not in (2, 3):
                continue
            ext_tot += 1
            mats = []
            for cf in product(range(3), repeat=len(basis)):
                if not any(cf) or next(x for x in cf if x) != 1:
                    continue
                hp = {}
                for cv, bp in zip(cf, basis, strict=True):
                    if cv:
                        for m, val in bp.items():
                            hp[m] = (hp.get(m, 0) + cv * val) % 3
                mat = [[0] * 6 for _ in range(6)]
                for m, val in hp.items():
                    if val:
                        i0, j0 = [k for k in range(6) if not ((m >> k) & 1)]
                        mat[i0][j0] = mat[j0][i0] = val
                mats.append((rank3(mat), mat))
            forced, bad = set(), False
            for rv, mat in mats:
                if rv == 2:
                    ps = rec_rk2(mat)
                    if not ps:
                        bad = True
                        break
                    if len(ps) == 1:
                        forced.update(ps[0])
            if not bad and forced:
                if rank3(forced) < len(forced):
                    bad = True
                else:
                    os_i, ov_i = rank_budget_stats(mats, forced)
                    budget_out += os_i
                    budget_over += ov_i
                    if ov_i:
                        bad = True
            ext_kill += int(bad)
    same((ext_tot, ext_kill), (1220, 1220), "all 1220 H_2 extensions killed")
    same((budget_out, budget_over), (3840, 864), "exact forced-row budget")

    # 3. Algebraic (3,4) 5-equation killer + symmetric x_5-free (3,3) case
    loc_m = loc_s = 0
    for l01, l02, l12 in product(range(3), repeat=3):
        nz = (l01 != 0) + (l02 != 0) + (l12 != 0)
        if not nz:
            continue
        for c01, c02, c12 in product(range(3), repeat=3):
            rk4 = rank3([
                (a, b, c, d) for a, b, c, d in v4
                if (l01 * a * b + l02 * a * c + l12 * b * c) % 3 == 0
                and (c01 * a * b) % 3 == (c02 * a * c) % 3 == (c12 * b * c) % 3 == 0
                and (2 * l12 * c * c + l01 * a * c + 2 * c01 * a * d) % 3 == 0
                and (2 * l01 * a * a + l12 * a * c + 2 * c12 * c * d) % 3 == 0
                and (2 * l12 * b * b + l02 * a * b + 2 * c02 * a * d) % 3 == 0
                and (2 * l02 * a * a + l12 * a * b + 2 * c12 * b * d) % 3 == 0
            ])
            if nz >= 2:
                loc_m = max(loc_m, rk4)
            elif rk4 == 4:
                loc_s += 1
    same((loc_m, loc_s), (3, 8), "(3,4) 5-eq killer")

    v5, t5 = tuple(v for v in product(range(3), repeat=5) if any(v)), tuple(combinations(range(5), 3))
    sym33 = 0
    for l1 in (l for l in product(range(3), repeat=3) if any(l) and next(x for x in l if x) == 1):
        u1 = [v for v in v5 if (l1[0] * v[0] * v[1] + l1[1] * v[0] * v[2] + l1[2] * v[1] * v[2]) % 3 == 0]
        for l2 in (l for l in product(range(3), repeat=3) if any(l)):
            u12 = [v for v in u1 if (l2[0] * v[2] * v[3] + l2[1] * v[2] * v[4] + l2[2] * v[3] * v[4]) % 3 == 0]
            if len(u12) < 5:
                continue
            f2 = {}
            for lv, ps, rs, ti in ((l1, ((0, 1), (0, 2), (1, 2)), (3, 4), 3),
                                   (l2, ((2, 3), (2, 4), (3, 4)), (0, 1), 9)):
                for k, (i, j) in enumerate(ps):
                    if lv[k]:
                        for r in rs:
                            e = tuple(2 if x in (i, j) else (1 if x in (ti - i - j, r) else 0) for x in range(5))
                            f2[e] = (f2.get(e, 0) + lv[k]) % 3
            f2 = {k: v for k, v in f2.items() if v}
            g5 = [
                v for v in u12 for sd in (d2_apply(f2, v, 5, True),)
                if all(
                    (not (ra or rb or rc)) or any(
                        (ra + 2 * cv * v[b] * v[c]) % 3 == (rb + 2 * cv * v[a] * v[c]) % 3 == (rc + 2 * cv * v[a] * v[b]) % 3 == 0
                        for cv in (0, 1, 2)
                    )
                    for a, b, c in t5 for ra, rb, rc in ((
                        sd.get(tuple(2 if x == a else (1 if x in (b, c) else 0) for x in range(5)), 0),
                        sd.get(tuple(2 if x == b else (1 if x in (a, c) else 0) for x in range(5)), 0),
                        sd.get(tuple(2 if x == c else (1 if x in (a, b) else 0) for x in range(5)), 0),
                    ),)
                )
            ]
            sym33 = max(sym33, rank3(g5))
    same(sym33, 4, "symmetric (3,3) dual rank <= 4")

    # 4. All 14 three-generator B-types: 13 three-pair types + unique (2,2,2;4,4,4)
    def mk_row(supp, vals):
        r = [0] * 6
        for i, v in zip(supp, vals, strict=True):
            r[i] = v
        return tuple(r)

    def audit_b(b_iter):
        ni = n6 = n5 = ns = 0
        for rows in b_iter:
            cols = inv_f3(rows)
            if cols is None:
                continue
            ni += 1
            if perm6_f3(cols):
                continue
            n6 += 1
            if any(prod_ext_f3(c) for c in combinations(cols, 5)):
                continue
            n5 += 1
            if rank3([[prod_ext_f3(c).get(m, 0) for m in MONS4] for c in combinations(cols, 4)]) <= 3:
                ns += 1
        return ni, n6, n5, ns

    def gen_3pair():
        codes = ("012.034.135", "012.034.0135", "012.034.1235", "012.345.0134", "012.0134.0135",
                 "012.0134.0235", "012.0134.0345", "012.0134.2345", "012.0345.1345", "0123.0124.0125",
                 "0123.0124.0135", "0123.0124.0345", "0123.0145.2345")
        for spec in codes:
            u1, u2, u3 = sorted((tuple(int(ch) for ch in s) for s in spec.split(".")), key=lambda z: -len(z))
            u2v, u3v = [x for x in u2 if x in u1][1:], [x for x in u3 if x in u1 or x in u2][1:]
            po = tuple([(1,) + t for t in product((1, 2), repeat=len(u) - 1) if any(x != 1 for x in t)] for u in (u1, u2, u3))
            r1, r2s = mk_row(u1, (1,) * len(u1)), [mk_row(u1, o) for o in po[0]]
            for s2 in product((1, 2), repeat=len(u2v)):
                r3v = [s2[u2v.index(x)] if x in u2v else 1 for x in u2]
                r3, r4s = mk_row(u2, r3v), [mk_row(u2, [(r3v[i] * o[i]) % 3 for i in range(len(u2))]) for o in po[1]]
                for s3 in product((1, 2), repeat=len(u3v)):
                    r5v = [s3[u3v.index(x)] if x in u3v else 1 for x in u3]
                    r5, r6s = mk_row(u3, r5v), [mk_row(u3, [(r5v[i] * o[i]) % 3 for i in range(len(u3))]) for o in po[2]]
                    for r2, r4, r6 in product(r2s, r4s, r6s):
                        yield (r1, r2, r3, r4, r5, r6)

    opts4 = [(1,) + t for t in product((1, 2), repeat=3) if t != (1, 1, 1)]
    b222 = ((1, 1, 0, 0, 0, 0), (0, 0, 1, 1, 0, 0), (0, 0, 0, 0, 1, 1))
    t3 = audit_b(gen_3pair())
    tii = audit_b(b222 + (mk_row((0, 1, 2, 3), o4), mk_row((0, 1, 4, 5), o5), mk_row((2, 3, 4, 5), o6))
                  for o4, o5, o6 in product(opts4, repeat=3))
    same(t3, (15832, 9634, 41, 0), "13 three-pair B-types killed")
    same(tii, (116, 100, 4, 0), "unique (2,2,2;4,4,4) B-type killed")

    # 5. Exact perm(I_3 - J_3) == 1 (mod 3) check & d=7 weight-1 column obstruction witness: H_2^3 + I_1
    same(prod_ext_f3(((0, 2, 2), (2, 0, 2), (2, 2, 0))).get(7, 0), 1, "perm(I_3 - J_3) == 1 mod 3")
    h23 = ((1, 1, 0, 0, 0, 0, 0), (1, 2, 0, 0, 0, 0, 0), (0, 0, 1, 1, 0, 0, 0), (0, 0, 1, 2, 0, 0, 0),
           (0, 0, 0, 0, 1, 1, 0), (0, 0, 0, 0, 1, 2, 0), (0, 0, 0, 0, 0, 0, 1))
    d7 = tuple(rank3([[prod_ext_f3(c).get(m, 0) for m in range(128) if m.bit_count() == j]
                      for c in combinations(h23, j)]) for j in range(4, 8))
    same(d7, (8, 0, 0, 0), "d=7 weight-1 column obstruction")
    return ((len(plams), iso_hits), (len(d4_orbs), ext_tot, ext_kill),
            (loc_m, loc_s, sym33), ((t3[0], t3[2], t3[3]), (tii[0], tii[2], tii[3])), d7)


def peeling_pebbling_barriers():
    def mk_dag():
        par = []
        def add(ps):
            check(len(ps) <= 2, "indegree two")
            par.append(tuple(ps))
            return len(par) - 1
        def to_adj():
            adj = [[] for _ in range(len(par))]
            for v, ps in enumerate(par):
                for u in ps:
                    adj[u].append(v)
            return adj
        return add, to_adj

    # A. Shared-tail foreign-antichain W_antichain (f=2, a0=3)
    a0, (add, to_adj) = 3, mk_dag()
    top_t = [add(()) for _ in range(4)]
    u_star = add((add((top_t[0], top_t[1])), add((top_t[2], top_t[3]))))
    f0, f1 = add((u_star,)), add((u_star,))
    f_srcs, f_ends = [], []
    for _ in range(4):
        cur = add(())
        f_srcs.append(cur)
        for _ in range(a0):
            cur = add((cur,))
        f_ends.append(cur)
    leaves = [add(((f0, f0, f1, f1)[k], f_ends[k])) for k in range(4)]
    m0a, m0b = add((leaves[0], leaves[1])), add((leaves[0], leaves[1]))
    m1a, m1b = add((leaves[2], leaves[3])), add((leaves[2], leaves[3]))
    ll, lr = add((m0a, m1a)), add((m0b, m1b))
    for _ in range(a0):
        ll, lr = add((ll, lr)), add((ll, lr))
    adj = to_adj()
    alive, cj = set(range(len(adj))), set()
    for src in f_srcs:
        dist, q = {src: 0}, [src]
        for u in q:
            if dist[u] < 2 * a0:
                for w in adj[u]:
                    if w in alive and w not in dist:
                        dist[w] = dist[u] + 1
                        q.append(w)
        lays = {d: [u for u, du in dist.items() if du == d] for d in range(a0 + 1, 2 * a0 + 1)}
        same([d for d, vs in lays.items() if len(vs) == min(len(x) for x in lays.values())], [a0 + 1], "unique min layer")
        cl = set(lays[a0 + 1])
        same(len(cl), 1, "min layer size 1")
        cj.update(cl)
        alive -= cl
        dead = set(range(len(adj))) - alive
        alive -= bfs_reach(adj, [u for u, du in dist.items() if du <= a0], dead)
    same(cj, set(leaves), "all f^2 leaves forced into C_{J_*}")
    ep = comp_edges(adj, set(top_t).union(cj))
    eu = comp_edges(adj, set(top_t).union((u_star,), cj))
    same((ep, eu), (16, 8), "antichain K_{4,4}=16 vs u* cut 8")

    # B. Parallel-path ladder W_ladder (f=3, s0=2, r=4)
    r_step = 4
    add_l, to_ladj = mk_dag()
    l_top, taps = [], [[] for _ in range(3)]
    for _ in range(3):
        t0, t1 = add_l(()), add_l(())
        l_top.extend((t0, t1))
        cur = add_l((t0, t1))
        for blk in range(3):
            for _ in range(r_step - 1):
                cur = add_l((cur,))
            taps[blk].append(cur)
            if blk < 2:
                cur = add_l((cur,))
    l_bot, m_tr = [], []
    for p0, p1, p2 in taps:
        g0 = add_l((p0, p1))
        g1 = add_l((g0, p2))
        m_tr.extend((g0, g1))
        l_bot.extend((add_l((g1,)), add_l((g1,))))
    l_adj = to_ladj()
    lt = set(l_top).union(l_bot)
    dn = [v for v in range(len(l_adj)) if v not in lt]
    anc, dp_sum = {z: set() for z in dn}, 0
    for t in l_top:
        seen = bfs_reach(l_adj, [v for v in l_adj[t] if v not in lt], lt)
        dp_sum += len(seen)
        for z in seen:
            anc[z].add(t)
    same(sum(len(anc[z]) for z in dn), dp_sum, "W_ladder anc_y double count")
    dy = {z for z in dn if len(anc[z]) > 2}
    same(dy, set(m_tr), "D_y^+ equals merge trees only")
    dp = {}
    for u in sorted(dy, reverse=True):
        dp[u] = max((1 + dp[v] for v in l_adj[u] if v in dy), default=0)
    mdp = max(dp.values())
    check(mdp < r_step, "D_y^+ max path < r forces empty cut")
    rl, pl = comp_edges(l_adj, lt), comp_edges(l_adj, lt.union(v for blk in taps for v in blk))
    same((dp_sum, rl, pl, mdp, len(dy)), (102, 36, 30, 1, 6), "W_ladder exact metrics")
    return ((len(cj), ep, eu), (dp_sum, len(dy), mdp, rl, pl))


def frege_bottompiece_stop():
    def avg_sens(fn, n_bits):
        tot = zf = 0
        for xs in product((0, 1), repeat=n_bits):
            val = fn(xs)
            fl = sum(1 for i in range(n_bits) if fn(xs[:i] + (1 - xs[i],) + xs[i + 1:]) != val)
            tot += fl
            if not any(xs):
                zf = fl
        return Fraction(tot, 1 << n_bits), zf

    pairs = ((0, 1), (2, 3), (4, 5), (6, 7))
    am, zf = avg_sens(lambda x: int(any(x[a] and x[b] for a, b in pairs)), 8)
    same((am, zf), (Fraction(27, 16), 0), "G_match avg vs all-0 sensitivity")
    same(min(sum(m) for m in product((0, 1), repeat=8)
             if all(m[a] or m[b] for a, b in pairs)), 4, "G_match 0-cert cost")

    gs = lambda x: int(x[0] and any(x[1:]))
    avg_s, _ = avg_sens(gs, 5)
    sok = sum(1 for xs in product((0, 1), repeat=5) if xs[0] == 0 and gs(xs) == 0)
    zpt = (1, 0, 0, 0, 0)
    star_cert = min(
        sum(m) for m in product((0, 1), repeat=5)
        if all(gs(xs) == 0 for xs in product((0, 1), repeat=5)
               if all(xs[i] == zpt[i] for i in range(5) if m[i]))
    )
    same((avg_s, sok, star_cert), (Fraction(19, 16), 16, 4), "G_star screen vs pointwise (1,0^4) gap")

    lr = sum(
        1 for k in (1, 2, 3) for pos in combinations(range(4), k) for bits in product((0, 1), repeat=k)
        if {int((3 * sum(xs)) % 6 == 0) for xs in product((0, 1), repeat=4)
            if all(xs[p] == b for p, b in zip(pos, bits, strict=True))} == {0, 1}
    )
    az = sum(1 for xs in product((0, 1), repeat=4) if (3 * sum(xs)) % 6 != 0)
    same((lr, az), (64, 8), "parity-mod-6 resists all sub-full fixings")

    bp, lp, w0 = 64, 4, 2
    df_sc, df_175 = Fraction(bp ** 3, w0 * lp), Fraction(bp * bp, w0 * (lp ** w0))
    same((df_sc, df_175), (Fraction(32768), Fraction(128)), "depth-3 budget separation")
    return ((am, zf), (avg_s, sok, star_cert), (lr, az), (df_sc, df_175))


def evidence():
    return dict(perm6=perm6_closure(), peeling=peeling_pebbling_barriers(), frege=frege_bottompiece_stop())


EXPECTED = {
    "perm6": ((364, 0), (4, 1220, 1220), (3, 8, 4), ((15832, 41, 0), (116, 4, 0)), (8, 0, 0, 0)),
    "peeling": ((4, 16, 8), (102, 6, 1, 36, 30)),
    "frege": ((Fraction(27, 16), 0), (Fraction(19, 16), 16, 4), (64, 8), (Fraction(32768), Fraction(128))),
}


def data_checks():
    w = evidence()
    tests = {key: (lambda z, k=key: z[k] == EXPECTED[k]) for key in EXPECTED}
    corrupt = {}

    def damage(label, key, pos, value):
        part = list(w[key])
        part[pos] = value
        corrupt[label] = key, {**w, key: tuple(part)}

    damage("isolated-monomial rank-4 leak", "perm6", 0, (364, 1))
    damage("unkilled H_2 extension in Forced-Row Rank Budget", "perm6", 1, (4, 1220, 1219))
    damage("surviving multi-edge (3,4) or symmetric (3,3) dual", "perm6", 2, (4, 8, 5))
    damage("surviving 3-generator B-type matrix", "perm6", 3, ((15832, 41, 1), (116, 4, 0)))
    damage("missing d=7 weight-1 column obstruction", "perm6", 4, (0, 0, 0, 0))
    damage("broken foreign-antichain kappa=3 blowup", "peeling", 0, (4, 8, 8))
    damage("nonempty D_y^+ distance cut on W_ladder", "peeling", 1, (102, 6, 4, 36, 30))
    damage("wrong G_match sensitivity", "frege", 0, (Fraction(1), 0))
    damage("broken G_star screen vs pointwise gap", "frege", 1, (Fraction(19, 16), 16, 1))
    damage("killed parity-mod-6 sub-full literal restriction", "frege", 2, (63, 8))
    damage("wrong depth-3 budget separation", "frege", 3, (Fraction(32768), Fraction(64)))
    same(len(corrupt), 11, "unique targeted corruptions")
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
