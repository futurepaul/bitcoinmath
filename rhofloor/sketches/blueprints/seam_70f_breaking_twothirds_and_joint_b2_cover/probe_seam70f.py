"""Exact finite replays for Seam 70F. No project dependencies."""
from fractions import Fraction as F
from itertools import product


def equal(actual, expected, where):
    if actual != expected:
        raise ArithmeticError((where, actual, expected))


def require(truth, where):
    if not truth:
        raise ArithmeticError(where)


def bit(x, j):
    return (x >> j) & 1


def parity(x):
    return x.bit_count() % 2


def mat_mul(a, b):
    return tuple(
        tuple(sum(a[i][k] * b[k][j] for k in range(2)) for j in range(2))
        for i in range(2)
    )


def mat_tr(a):
    return a[0][0] + a[1][1]


def mat_T(a):
    return ((a[0][0], a[1][0]), (a[0][1], a[1][1]))


def mat_add(a, b):
    return tuple(tuple(a[i][j] + b[i][j] for j in range(2)) for i in range(2))


def mat_scale(c, a):
    return tuple(tuple(c * a[i][j] for j in range(2)) for i in range(2))


def mat_sub(a, b):
    return tuple(tuple(a[i][j] - b[i][j] for j in range(2)) for i in range(2))


def group_contraction(w):
    # 1. Abelian product-of-ANDs: exact Efron-Stein weights & bi-modal dichotomy.
    probs = (F(1, 3), F(1, 4), F(1, 5), F(2, 5))
    sig2 = tuple(4 * p * (1 - p) for p in probs)
    alpha = tuple(1 - 2 * p for p in probs)
    law = []
    for mask in range(16):
        pr = F(1)
        for i in range(4):
            pr *= probs[i] if bit(mask, i) else (1 - probs[i])
        law.append((mask, pr))
    equal(sum(pr for _, pr in law), 1, "product law sum")
    deg_w = [F(0)] * 5
    for s_mask in range(16):
        term_sq = F(0)
        for mask, pr in law:
            v = F(1)
            for i in range(4):
                hi = -1 if bit(mask, i) else 1
                v *= (hi - alpha[i]) if bit(s_mask, i) else alpha[i]
            term_sq += pr * v * v
        exp_sq = F(1)
        for i in range(4):
            exp_sq *= sig2[i] if bit(s_mask, i) else (1 - sig2[i])
        equal(term_sq, exp_sq, "abelian efron-stein")
        deg_w[s_mask.bit_count()] += term_sq
    equal(sum(deg_w), 1, "abelian parseval")
    ch_l, ch_u = F(1), F(1)
    for s2 in sig2:
        ch_l *= 1 - F(3, 4) * s2
        ch_u *= 1 + s2
    cum = F(0)
    for d in range(5):
        cum += deg_w[d]
        require(cum <= (4 ** d) * ch_l, "lower tail bound")
        require(1 - cum <= F(1, 2 ** d) * ch_u, "upper tail bound")
    unif_d1 = F(1, 256) + 4 * F(3, 256)
    equal(unif_d1, F(13, 256), "uniform product-of-ANDs deg<=1")
    require(unif_d1 <= 4 * (F(7, 16) ** 4), "uniform product-of-ANDs chernoff")

    # 2. Non-abelian D_4 faithful 2D orthogonal irrep: quantum-channel contraction.
    I2 = ((F(1), F(0)), (F(0), F(1)))
    R = ((F(0), F(-1)), (F(1), F(0)))
    S = ((F(1), F(0)), (F(0), F(-1)))
    rho = {}
    cur = I2
    for k in range(4):
        rho[(k, 0)] = cur
        rho[(k, 1)] = mat_mul(cur, S)
        cur = mat_mul(cur, R)
    for (k1, f1), (k2, f2) in product(rho, repeat=2):
        k3 = (k1 + (k2 if f1 == 0 else -k2)) % 4
        equal(mat_mul(rho[(k1, f1)], rho[(k2, f2)]), rho[(k3, f1 ^ f2)], "D4 hom")

    steps = (
        (((0, 0), F(1, 2)), ((0, 1), F(1, 4)), ((2, 0), F(1, 4))),
        (((0, 0), F(3, 4)), ((1, 0), F(1, 4))),
        (((2, 1), F(1, 2)), ((0, 1), F(1, 4)), ((1, 1), F(1, 4))),
    )
    means = []
    lams = (F(1, 4), F(5, 8), F(1, 8))
    for dist, lam in zip(steps, lams, strict=True):
        equal(sum(p for _, p in dist), 1, "step dist")
        M = ((F(0), F(0)), (F(0), F(0)))
        for g_el, p in dist:
            M = mat_add(M, mat_scale(p, rho[g_el]))
        diff = mat_sub(mat_scale(lam, I2), mat_mul(mat_T(M), M))
        det_d = diff[0][0] * diff[1][1] - diff[0][1] * diff[1][0]
        require(mat_tr(diff) >= 0, "psd trace")
        equal(det_d, 0, "exact op norm squared")
        means.append(M)
    require(mat_mul(means[0], means[1]) != mat_mul(means[1], means[0]), "noncommute 01")
    require(mat_mul(means[0], means[2]) != mat_mul(means[2], means[0]), "noncommute 02")

    phi = {s_mask: [] for s_mask in range(8)}
    joint = []
    for (g0, p0), (g1, p1), (g2, p2) in product(*steps):
        mats = (rho[g0], rho[g1], rho[g2])
        deltas = tuple(mat_sub(mats[i], means[i]) for i in range(3))
        joint.append(p0 * p1 * p2)
        for s_mask in range(8):
            pm = I2
            for i in range(3):
                pm = mat_mul(pm, deltas[i] if bit(s_mask, i) else means[i])
            phi[s_mask].append(pm)
    frob_sq = {}
    for s1, s2 in product(range(8), repeat=2):
        ip = sum(
            pr * mat_tr(mat_mul(mat_T(a), b))
            for pr, a, b in zip(joint, phi[s1], phi[s2], strict=True)
        )
        if s1 != s2:
            equal(ip, 0, "nonabelian orthogonality")
        else:
            frob_sq[s1] = ip
    equal(sum(frob_sq.values()), 2, "nonabelian total frobenius = d_rho")

    state = I2
    for idx in range(3):
        M = means[idx]
        mA = mat_mul(mat_mul(mat_T(M), state), M)
        eA = ((F(0), F(0)), (F(0), F(0)))
        for g_el, p in steps[idx]:
            D = mat_sub(rho[g_el], M)
            eA = mat_add(eA, mat_scale(p, mat_mul(mat_mul(mat_T(D), state), D)))
        equal(mat_tr(mat_add(mA, eA)), mat_tr(state), "trace preservation")
        state = mat_add(mA, mat_scale(F(1, 4), eA))
    gen_direct = sum(F(1, 4 ** s.bit_count()) * v for s, v in frob_sq.items())
    equal(mat_tr(state), gen_direct, "quantum channel generating function")
    bound_prod = F(2)
    for lam in lams:
        bound_prod *= 1 - F(3, 4) * (1 - lam)
    require(gen_direct <= bound_prod, "quantum channel contraction")
    d4_deg1 = sum(v for s, v in frob_sq.items() if s.bit_count() <= 1)
    require(d4_deg1 <= 4 * bound_prod, "D4 deg<=1 bound")

    # 3. Peter-Weyl Plancherel check on D_4.
    f_vals = {(k, f): F(k * k + 3 * f - 2) for k in range(4) for f in range(2)}
    rhs_pl = sum(v * v for v in f_vals.values()) / 8
    one_d = (
        lambda k, f: 1,
        lambda k, f: -1 if f else 1,
        lambda k, f: -1 if k % 2 else 1,
        lambda k, f: -1 if (k + f) % 2 else 1,
    )
    lhs_pl = sum((sum(f_vals[g] * chi(*g) for g in f_vals) / 8) ** 2 for chi in one_d)
    fhat2 = ((F(0), F(0)), (F(0), F(0)))
    for g, v in f_vals.items():
        fhat2 = mat_add(fhat2, mat_scale(v / 8, rho[g]))
    lhs_pl += 2 * mat_tr(mat_mul(mat_T(fhat2), fhat2))
    equal(lhs_pl, rhs_pl, "D4 plancherel")

    # 4. Independent-set projection monotonicity on C_4 chain product.
    vals = []
    for x in range(256):
        gv = 1
        for i in range(4):
            gv *= 1 - 2 * bit(x, 2 * i) * bit(x, 2 * ((i + 1) % 4) + 1)
        vals.append(gv)
    chain_w, indep_w = [F(0)] * 5, [F(0)] * 5
    for u in range(256):
        c = F(sum(vals[x] * (-1 if parity(x & u) else 1) for x in range(256)), 256)
        c2 = c * c
        chain_w[sum(1 for i in range(4) if (u >> (2 * i)) & 3)] += c2
        indep_w[sum(1 for i in (0, 2) if (u >> (2 * i)) & 3)] += c2
    equal(sum(chain_w), 1, "chain parseval")
    equal(sum(indep_w), 1, "indep parseval")
    c_cum, i_cum = F(0), F(0)
    for d in range(5):
        c_cum += chain_w[d]
        i_cum += indep_w[d]
        require(c_cum <= i_cum, "independent-set monotonicity")
    require(chain_w[0] + chain_w[1] < indep_w[0] + indep_w[1], "strict monotonicity")
    w["group"] = (unif_d1, gen_direct, bound_prod, d4_deg1, chain_w[0] + chain_w[1], indep_w[0] + indep_w[1])


def formula_enemies(w):
    # 1. Tribes(2,2) sign: (x0|x1)&(x2|x3) -> {+1,-1}.
    tribes = [1 if ((bit(x, 0) | bit(x, 1)) & (bit(x, 2) | bit(x, 3))) else -1 for x in range(16)]
    t_deg = [F(0)] * 5
    nz = 0
    for u in range(16):
        c = F(sum(tribes[x] * (-1 if parity(x & u) else 1) for x in range(16)), 16)
        if c:
            nz += 1
        t_deg[u.bit_count()] += c * c
    equal(nz, 16, "tribes full walsh support")
    equal(sum(t_deg), 1, "tribes parseval")

    # 2. MAJ_5 and MAJ_7: exact odd Fourier spectra & odd symmetry.
    maj_spectra = []
    for n in (5, 7):
        vals = [1 if x.bit_count() * 2 > n else -1 for x in range(1 << n)]
        full = (1 << n) - 1
        require(all(vals[x] + vals[x ^ full] == 0 for x in range(1 << n)), "odd symmetry")
        deg = [F(0)] * (n + 1)
        for u in range(1 << n):
            c = F(sum(vals[x] * (-1 if parity(x & u) else 1) for x in range(1 << n)), 1 << n)
            deg[u.bit_count()] += c * c
        equal(sum(deg), 1, "maj parseval")
        require(all(deg[d] == 0 for d in range(0, n + 1, 2)), "maj zero even")
        maj_spectra.append(tuple(deg[d] for d in range(1, n + 1, 2)))

    # 3. Iterated MAJ_3^{o 2} on 9 bits (25 De Morgan leaves).
    q1 = [F(0), F(3, 4), F(0), F(1, 4)]

    def poly_mul(p, q):
        res = [F(0)] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                res[i + j] += a * b
        return res

    q1_3 = poly_mul(poly_mul(q1, q1), q1)
    q2 = [F(3, 4) * (q1[i] if i < len(q1) else 0) + F(1, 4) * q1_3[i] for i in range(10)]
    equal(sum(q2), 1, "iterated maj3 parseval")
    equal(sum(i * c for i, c in enumerate(q2)), F(9, 4), "iterated maj3 influence")
    equal(q2[9], F(1, 256), "iterated maj3 top weight")
    require(all(q2[i] == 0 for i in range(0, 10, 2)), "iterated maj3 zero even")

    # 4. 69F (2) row-complement remnant on product-of-ANDs (n=4).
    rem_and = F(0)
    for x in range(256):
        fx = 1
        for i in range(4):
            fx *= 1 - 2 * bit(x, 2 * i) * bit(x, 2 * i + 1)
        for i in range(4):
            y = x ^ (3 << (2 * i))
            fy = 1
            for j in range(4):
                fy *= 1 - 2 * bit(y, 2 * j) * bit(y, 2 * j + 1)
            rem_and += F((fx + fy) ** 2, 4 * 256)
    equal(rem_and, F(2), "product-of-ANDs tau remnant")
    w["enemies"] = (tuple(t_deg), maj_spectra[0], maj_spectra[1], q2[9], rem_and)


def adaptive_chaos(w):
    # 1. Exact 2-coloring decoupling identity on N=6 words for an adaptive b=2 sampler.
    pairs = ((0, 1), (2, 3), (4, 5))
    weights = {}
    for idx, (a, b) in enumerate(pairs):
        for pos, c in enumerate(c for c in range(6) if c not in (a, b)):
            weights[(a, b, c)] = F(idx + pos + 1, 72)
    alpha_tot = sum(weights.values())
    for gm in range(64):
        g = tuple(-1 if bit(gm, j) else 1 for j in range(6))
        fg = sum(wt * g[a] * g[b] * g[c] for (a, b, c), wt in weights.items())
        avg = sum(
            wt * g[a] * g[b] * g[c]
            for vm in range(64)
            for (a, b, c), wt in weights.items()
            if bit(vm, a) == 0 and bit(vm, b) == 0 and bit(vm, c) == 1
        )
        equal(fg, 8 * avg / 64, "2-coloring decoupling")

    # 2. Exact adaptive (y_a, z, y_b) Cauchy-Schwarz + Jensen variance cancellation.
    M0 = 4
    p_z = {(0, 0): F(1, 3), (0, 1): F(2, 3), (1, 0): F(1, 4), (1, 1): F(3, 4)}
    A = {
        (0, 0, 0): F(1, 48), (0, 0, 1): F(1, 96),
        (0, 1, 0): F(1, 24), (0, 1, 1): F(1, 48),
        (1, 0, 0): F(1, 64), (1, 0, 1): F(1, 128),
        (1, 1, 0): F(1, 32), (1, 1, 1): F(1, 64),
    }
    for val in A.values():
        require(val > 0, "positive entry")
    equal(max(val / p_z[(ya, z)] for (ya, z, _), val in A.items()), F(1, M0 * M0), "tight entry cap")
    a_yz = {(ya, z): sum(A[(ya, z, yb)] for yb in (0, 1)) for ya in (0, 1) for z in (0, 1)}
    a_y = {ya: sum(a_yz[(ya, z)] for z in (0, 1)) for ya in (0, 1)}
    alpha = sum(a_y.values())
    w_yz = {(ya, z): a_y[ya] * p_z[(ya, z)] / alpha for ya in (0, 1) for z in (0, 1)}
    equal(sum(w_yz.values()), 1, "jensen weights")
    lam = F(M0 * M0, 4) / alpha
    ratios = [
        lam * (alpha / (p_z[(ya, z)] * a_yz[(ya, z)])) * sum(A[(ya, z, yb)] ** 2 for yb in (0, 1))
        for ya in (0, 1) for z in (0, 1)
    ]
    max_ratio = max(ratios)
    require(max_ratio <= F(1, 4), "exact variance cancellation <= 1/4")
    # Exact Rademacher 2r-th moment <= (2r-1)!! * sigma^(2r).
    a_vec = (F(1, 3), F(1, 5), F(2, 7), F(1, 2))
    s2 = sum(x * x for x in a_vec)
    for r, dbl in ((1, 1), (2, 3), (3, 15)):
        mom = sum(
            sum(a_vec[i] * (-1 if bit(m, i) else 1) for i in range(4)) ** (2 * r)
            for m in range(16)
        ) / 16
        require(mom <= dbl * (s2 ** r), "subgaussian moment")

    # 3. Exact binary-exponent ledger for Theorem B1 & Corollary B2.
    k, ell, h = 2 ** 40, 2 ** 10, 2 ** 20
    b = h // 10
    s0 = 2 * b
    q_log = (115 * h) // 100
    q_nec = h + 3 * ell + 40
    require(k // s0 >= b + 1, "dual distance exceeds b")
    err_exp = F(s0 + 2 * b - h - 2 * ell + 20 * 40) + F(q_log, 2)
    require(err_exp < -10000, "character error negligible")
    size_gain = q_log - q_nec
    require(size_gain > 150000, "super-neciporuk size gain")
    w["chaos"] = (alpha_tot, max_ratio, err_exp, size_gain)


def joint_cover_staircase(w):
    g = tuple(bit(x, 0) ^ (bit(x, 1) & bit(x, 2)) for x in range(16))
    equal(sum(g), 8, "g balanced")
    code_I = tuple(
        i for i in range(16)
        if (bit(i, 0) ^ bit(i, 1) == 0) and (bit(i, 2) ^ bit(i, 3) == 0)
    )
    equal(code_I, (0, 3, 12, 15), "block parity code I")
    dual = tuple(u for u in range(16) if all(parity(u & i) == 0 for i in code_I))
    equal(dual, (0, 3, 12, 15), "dual code")
    d_perp = min(u.bit_count() for u in dual if u)
    equal(d_perp, 2, "dual distance 2")
    for c in range(16):
        equal(4 if c in code_I else 0, sum(-1 if parity(u & c) else 1 for u in dual), "code fourier")
    cosets = [tuple(sorted(i ^ t for i in code_I)) for t in (0, 1, 4, 5)]
    equal(sorted(sum(cosets, ())), list(range(16)), "coset partition")
    for j in range(4):
        equal({bit(i, j) for i in code_I}, {0, 1}, "full 1-coord projection")
    vals_j0 = {bit(i, 0) for i in code_I}
    cost_joint = F(sum(1 for x in range(16) if g[x] in vals_j0), 16)
    cost_m2 = F(sum(1 for i in code_I for x in range(16) if g[x] == bit(i, 0)), 16 * len(code_I))
    code_cl = (0, 1, 2, 3)
    dual_cl = tuple(u for u in range(16) if all(parity(u & i) == 0 for i in code_cl))
    equal(min(u.bit_count() for u in dual_cl if u), 1, "clustered dual distance 1")
    equal(F(sum(1 for x in range(16) if g[x] in {bit(i, 2) for i in code_cl}), 16), F(1, 2), "clustered cost")

    p_s = (F(1, 2), F(1, 3), F(1, 6))
    eta_s = (F(1, 10), F(1, 5), F(1, 4))
    equal(sum(p_s), 1, "summary prob sum")
    eta_avg = sum(p * e for p, e in zip(p_s, eta_s, strict=True))
    lhs_cs = sum(p * p * (1 - e) for p, e in zip(p_s, eta_s, strict=True))
    rhs_cs = (1 - eta_avg) ** 2 / 3
    require(lhs_cs >= rhs_cs, "M-summary cauchy-schwarz")

    clamped_ok = 0
    for gate in range(16):
        for l0, l1, r0 in product((0, 1), repeat=3):
            out0 = bit(gate, 2 * l0 + r0)
            R_L, R_R, R_root = {(l0, l0)}, {(r0, r0)}, {(out0, out0)}
            for rel in (R_L, R_R, R_root):
                equal(len(rel), 1, "nonempty singleton relation")
            e_L = (l0, l1) not in R_L
            e_R = (r0, r0) not in R_R
            e_root = any(
                (bit(gate, 2 * a + c), bit(gate, 2 * b + d)) not in R_root
                for (a, b) in R_L for (c, d) in R_R
            )
            equal((e_L, e_R, e_root), (l0 != l1, False, False), "clamped exact cover")
            clamped_ok += 1
    equal(clamped_ok, 128, "all 128 gate-clamping cases")
    w["staircase"] = (d_perp, cost_joint, cost_m2, lhs_cs, rhs_cs, clamped_ok)


def domrect_transfer(w):
    g = tuple(bit(x, 0) ^ (bit(x, 1) & bit(x, 2)) for x in range(16))
    code_I = (0, 3, 12, 15)
    slabs = {v: tuple(x for x in range(16) if (x >> 2) == v) for v in range(4)}
    for xs in slabs.values():
        equal(len(xs), 4, "slab size")
        equal(sum(g[x] for x in xs), 2, "slab g balance")
    diag_hits = 0
    for x0 in range(16):
        for i in code_I:
            if g[x0] == bit(i, 0):
                equal(sum(1 for v in range(4) if (x0 >> 2) == v and g[x0] == bit(i, 0)), 1, "unique slab")
                diag_hits += 1
    equal(diag_hits, 32, "all 32 x0-consistent pairs")
    eps = F(sum(1 for x0 in slabs[0] for i in code_I if g[x0] == bit(i, 0)), 16 * len(code_I))
    total_cost = 4 * eps
    x_star = tuple(x0 for x0 in slabs[0] if g[x0] == 0)
    i_star = tuple(i for i in code_I if bit(i, 0) == 0)
    mu_r = F(len(x_star), 16) * F(len(i_star), len(code_I))
    require(mu_r >= eps * eps, "69N w=0 rectangle bound")
    dual_star = tuple(u for u in range(16) if all(parity(u & i) == 0 for i in i_star))
    d_perp_star = min(u.bit_count() for u in dual_star if u)
    equal(d_perp_star, 1, "dual distance collapse 2 -> 1")

    for N in (2, 4, 8, 16):
        equal(max(F(m, N * (2 ** m)) for m in range(1, N + 1)), F(1, 2 * N), "monochromatic ceiling")
    max_mono = F(0)
    for mask in range(1, 16):
        names = [i for i in range(4) if bit(mask, i)]
        for target in (0, 1):
            p_cnt = sum(1 for P in range(16) if all(bit(P, i) == target for i in names))
            mu_rect = F(len(names), 4) * F(p_cnt, 16)
            if mu_rect > max_mono:
                max_mono = mu_rect
    equal(max_mono, F(1, 8), "exhaustive N=4 monochromatic max")
    w["domrect"] = (eps, total_cost, mu_r, d_perp_star, max_mono)


REFERENCE = {
    "group": (F(13, 256), F(2783, 16384), F(1771, 8192), F(39, 128), F(13, 256), F(7, 16)),
    "enemies": (
        (F(1, 64), F(9, 16), F(11, 32), F(1, 16), F(1, 64)),
        (F(45, 64), F(5, 32), F(9, 64)),
        (F(175, 256), F(35, 256), F(21, 256), F(25, 256)),
        F(1, 256),
        F(2),
    ),
    "chaos": (F(7, 12), F(5, 24), F(-27465), 154174),
    "staircase": (2, F(1), F(1, 2), F(241, 720), F(10201, 43200), 128),
    "domrect": (F(1, 8), F(1, 2), F(1, 16), 1, F(1, 8)),
}


def witness():
    record = {}
    for fn in (group_contraction, formula_enemies, adaptive_chaos, joint_cover_staircase, domrect_transfer):
        fn(record)
    return record


def data_checks():
    record = witness()
    tests = {key: (lambda obj, k=key: obj[k] == REFERENCE[k]) for key in REFERENCE}
    damages = {}
    for key, original in record.items():
        fields = original if isinstance(original, tuple) else (original,)
        for i, value in enumerate(fields):
            if isinstance(value, tuple):
                wrong = value[::-1]
            elif isinstance(value, bool):
                wrong = not value
            else:
                wrong = value + 1
            altered = fields[:i] + (wrong,) + fields[i + 1:]
            if not isinstance(original, tuple):
                altered = wrong
            equal(type(altered), type(original), "preserve witness type")
            if isinstance(original, tuple):
                equal(len(altered), len(original), "preserve witness length")
            damages[f"{key}-{i}"] = key, {**record, key: altered}
    return record, tests, damages


def main():
    record, tests, damages = data_checks()
    equal(record.keys(), REFERENCE.keys(), "obligations")
    for key, test in tests.items():
        require(test(record), key)
    for label, (key, damage) in damages.items():
        require(not tests[key](damage), label)
    print("70F exact replay")
    print("1  D4 quantum channel=2783/16384 <= 1771/8192; C4 indep=13/256 < 7/16")
    print("2  Tribes full=16 MAJ7 odd sum=1 iterMAJ3 top=1/256 AND-remnant=2")
    print("3  decoupling=64/64 jensen=5/24<=1/4 err=-27465 gain=154174")
    print("4  d_perp=2 joint=1 M2=1/2 cs=241/720>=10201/43200 clamp=128/128")
    print("5  STOP 69N.domrect -> 70F.jointcover eps=1/8 mu_R=1/16 d_perp:2->1 mono=1/8")
    print("named damages", len(damages))


if __name__ == "__main__":
    main()
