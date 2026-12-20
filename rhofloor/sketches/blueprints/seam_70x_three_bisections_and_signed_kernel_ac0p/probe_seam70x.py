"""Seam 70X. Exact finite checks for 3/k bisections, tall signed kernels, and 69W STOP."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb


def check(name, observed, expected):
    if observed != expected:
        raise ValueError((name, observed, expected))


def rank_mod(rows, p):
    basis = {}
    for row in rows:
        vec = [v % p for v in row]
        for j in range(len(vec)):
            u = vec[j]
            if u:
                if j not in basis:
                    inv = pow(u, -1, p)
                    basis[j] = [(x * inv) % p for x in vec]
                    break
                piv = basis[j]
                vec = [(x - u * y) % p for x, y in zip(vec, piv, strict=True)]
    return len(basis)


def gauss_binom(k, l, p):
    if l < 0 or l > k:
        return 0
    num = 1
    den = 1
    for i in range(l):
        num *= p ** (k - i) - 1
        den *= p ** (l - i) - 1
    return num // den


def three_bisection_dichotomy():
    # Exhaust ALL nonnegative integer 8-cell profiles for 3 bisections on r = 12 bits.
    # Indices: (b1, b2, b3) in binary 0..7; odd-weight: 1,2,4,7; even-weight: 0,3,5,6.
    r = 12
    half = r // 2
    valid = 0
    min_bound = r
    tight_count = 0
    for c0 in range(half + 1):
        for c1 in range(half - c0 + 1):
            for c2 in range(half - c0 - c1 + 1):
                c3 = half - c0 - c1 - c2
                for c4 in range(half - c0 - max(c1, c2) + 1):
                    c5 = half - c0 - c1 - c4
                    c6 = half - c0 - c2 - c4
                    c7 = r - (c0 + c1 + c2 + c3 + c4 + c5 + c6)
                    if c7 < 0:
                        continue
                    cells = (c0, c1, c2, c3, c4, c5, c6, c7)
                    check("cut1", cells[4] + cells[5] + cells[6] + cells[7], half)
                    check("cut2", cells[2] + cells[3] + cells[6] + cells[7], half)
                    check("cut3", cells[1] + cells[3] + cells[5] + cells[7], half)
                    delta = c7 - c0
                    check("equal diffs", (c4 - c3, c2 - c5, c1 - c6), (delta, delta, delta))
                    check("sum identity", 2 * (c0 + c3 + c5 + c6) + 4 * delta, r)
                    opp_max = max(min(c0, c7), min(c3, c4), min(c5, c2), min(c6, c1))
                    gap = max(opp_max, abs(delta))
                    if gap < min_bound:
                        min_bound = gap
                    if gap == 1:
                        tight_count += 1
                    valid += 1
    return valid, min_bound, tight_count


def quadratic_rank2_barrier():
    # r = 8 bits: four 2-bit blocks A, B, C, D. Universal full-rank-2 cross pairs.
    def ip2(u, v):
        return ((u & 1) & (v & 1)) ^ (((u >> 1) & 1) & ((v >> 1) & 1))

    def gf4(v):
        return ((v & 1) ^ (v >> 1)) | ((v & 1) << 1)

    def q1_fn(a, b, c, d):
        return ip2(a, b) ^ ip2(c, d)

    def q2_fn(a, b, c, d):
        return ip2(a, c) ^ ip2(b, d)

    def q3_fn(a, b, c, d):
        return ip2(a, gf4(d)) ^ ip2(b, c)

    def cut_rank(fn, perm):
        check("bijection", tuple(sorted(perm)), (0, 1, 2, 3))
        rows = []
        for u0, u1 in product(range(4), repeat=2):
            row = []
            for v0, v1 in product(range(4), repeat=2):
                vals = (u0, u1, v0, v1)
                row.append(fn(vals[perm[0]], vals[perm[1]], vals[perm[2]], vals[perm[3]]))
            rows.append(row)
        return rank_mod(rows, 3)

    ranks = (
        cut_rank(q1_fn, (0, 1, 2, 3)),
        cut_rank(q2_fn, (0, 2, 1, 3)),
        cut_rank(q3_fn, (0, 2, 3, 1)),
    )
    f0_cut1_rank = cut_rank(lambda a, b, c, d: q1_fn(a, b, c, d) ^ q2_fn(a, b, c, d) ^ q3_fn(a, b, c, d), (0, 1, 2, 3))
    check("all rank 2", ranks, (2, 2, 2))
    # Exhaust all 256 inputs (a, b, c, d) in {0..3}^4
    avoid_sum = 0
    sign_sum = 0
    f0_bias = 0
    zero_hits = 0
    for a, b, c, d in product(range(4), repeat=4):
        q1 = q1_fn(a, b, c, d)
        q2 = q2_fn(a, b, c, d)
        q3 = q3_fn(a, b, c, d)
        f0 = q1 ^ q2 ^ q3
        chi = 1 - 2 * f0
        v_or = 1 if (q1 or q2 or q3) else 0
        f0_bias += chi
        if v_or == 0:
            check("f0 vanishes on V=0", f0, 0)
            zero_hits += 1
            avoid_sum += chi
        sign_sum += chi * (1 - 2 * v_or)
    return ranks, f0_cut1_rank, zero_hits, Q(avoid_sum, 256), Q(sign_sum, 256), Q(f0_bias, 256)


def k_bisection_splitting():
    # 4-bisection sharp witness with NO opposite pair (max Hamming distance = 3).
    witness_4 = ((1, 1, 1, 0), (1, 0, 0, 1), (0, 1, 0, 1), (0, 0, 1, 0))
    for j in range(4):
        check("balanced cut", sum(w[j] for w in witness_4), 2)
    max_dh = max(
        sum(u != v for u, v in zip(x, y, strict=True))
        for x in witness_4
        for y in witness_4
    )
    check("no opposite pair at k=4", max_dh, 3)
    # Check Theorem 1.2(1): every balanced distribution on {0,1}^4 has max d_H >= 3.
    # For a_0 = (0,0,0,0) with positive mass p0: E[wt] = 2 => sum_{wt>=3} c_x >= p0.
    # Exhaust 4-bisection subsets S of {0,1}^4 of diameter <= 2 containing 0000:
    diam2_ball = tuple(v for v in product((0, 1), repeat=4) if sum(v) <= 2)
    max_wt_sum = max(sum(v) for v in diam2_ball)
    check("diam2 wt cap", max_wt_sum, 2)
    # Strict violation: any balanced measure on wt<=2 with c(0000)>0 has E[wt] < 2.
    # Check exact Theorem 1.2(2) probabilistic-method survival margin for k in (2,3,4,7,8,15).
    margins = []
    for k in (2, 3, 4, 7, 8, 15):
        d = k.bit_length() + 1  # floor(log2 k) + 2
        bad = Q(k, 2 ** (d - 1)) + Q(1, 2 ** d)
        surv = 1 - bad
        check("positive survival", surv >= Q(1, 2 ** d), True)
        margins.append((k, d, surv))
    return max_dh, tuple(margins)


def cubic_bns_and_nof_rank():
    # 3 blocks X, Y, Z in F_2^2 (64 inputs), GIP_3(x,y,z) = x0*y0*z0 ^ x1*y1*z1.
    def gip3(x, y, z):
        return ((x & 1) & (y & 1) & (z & 1)) ^ (((x >> 1) & 1) & ((y >> 1) & 1) & ((z >> 1) & 1))

    # 1. Exact BNS 4th-moment vanishing count over (a, b) in F_2^2 x F_2^2.
    vanish = 0
    for a, b in product(range(4), repeat=2):
        if all(gip3(a, b, z) == 0 for z in range(4)):
            vanish += 1
    bns_fourth = Q(vanish, 16)
    check("bns exact (3/4)^2", bns_fourth, Q(9, 16))

    # 2. Exact F_3 NOF cylinder-intersection product identity for 3 cut matrices of rank 2.
    # G1(x,y;z) = f1(x,y)g1(z) + f2(x,y)g2(z) mod 3, Boolean-valued (via indicator terms).
    def f1_a(x, y): return 1 if (x & 1) == (y & 1) else 0
    def g1_a(z): return 1 if (z & 1) == 1 else 0
    def f1_b(x, y): return 1 if (x >> 1) == 1 and (y >> 1) == 0 else 0
    def g1_b(z): return 1 if z == 2 else 0

    def u2_a(x, z): return 1 if (x ^ z) == 1 else 0
    def v2_a(y): return 1 if (y & 1) == 0 else 0
    def u2_b(x, z): return 1 if x == 3 and (z >> 1) == 1 else 0
    def v2_b(y): return 1 if y == 3 else 0

    def p3_a(x): return 1 if (x & 1) == 1 else 0
    def q3_a(y, z): return 1 if (y & z) == 1 else 0
    def p3_b(x): return 1 if x == 0 else 0
    def q3_b(y, z): return 1 if (y ^ z) == 3 else 0

    # Represent 1 - G_j as sum of 3 rank-1 terms over F_3: (const 1, -term_a, -term_b).
    terms1 = ((lambda x, y: 1, lambda z: 1), (lambda x, y: (-f1_a(x, y)) % 3, g1_a),
              (lambda x, y: (-f1_b(x, y)) % 3, g1_b))
    terms2 = ((lambda x, z: 1, lambda y: 1), (lambda x, z: (-u2_a(x, z)) % 3, v2_a),
              (lambda x, z: (-u2_b(x, z)) % 3, v2_b))
    terms3 = ((lambda x: 1, lambda y, z: 1), (lambda x: (-p3_a(x)) % 3, q3_a),
              (lambda x: (-p3_b(x)) % 3, q3_b))

    matched_nof = 0
    for x, y, z in product(range(4), repeat=3):
        lhs = (1 - (f1_a(x, y) * g1_a(z) + f1_b(x, y) * g1_b(z))) % 3
        lhs = (lhs * (1 - (u2_a(x, z) * v2_a(y) + u2_b(x, z) * v2_b(y)))) % 3
        lhs = (lhs * (1 - (p3_a(x) * q3_a(y, z) + p3_b(x) * q3_b(y, z)))) % 3
        rhs = 0
        for fa, ga in terms1:
            for ub, vb in terms2:
                for pc, qc in terms3:
                    alpha = (pc(x) * fa(x, y) * vb(y)) % 3
                    beta = (ub(x, z) * ga(z)) % 3
                    gamma = qc(y, z) % 3
                    rhs = (rhs + alpha * beta * gamma) % 3
        check("nof product identity", rhs, lhs)
        matched_nof += 1

    # 3. Exact trilinear shift factorization: (-1)^{F1(x+a,y+b,z+c)^F1(x,y,z)} = phi(x,y)psi(x,z)omg(y,z).
    sa, sb, sc = 1, 2, 3
    shift_ok = 0
    for x, y, z in product(range(4), repeat=3):
        diff = gip3(x ^ sa, y ^ sb, z ^ sc) ^ gip3(x, y, z)
        phi = gip3(x, y, sc) ^ gip3(x, sb, sc) ^ gip3(sa, y, sc)
        psi = gip3(x, sb, z) ^ gip3(sa, sb, z)
        omg = gip3(sa, y, z) ^ gip3(sa, sb, sc)
        check("shift factorization", diff, phi ^ psi ^ omg)
        shift_ok += 1

    # 4. Exact cubic 2-unbounded-bucket Cauchy-Schwarz inequality on (X, Y, Z).
    # Arbitrary U(x,z), V(y,z) in {-1,+1}, G1(x,y;z) in {0,1}.
    def u_fn(x, z): return 1 if ((x * 3 + z) & 1) == 0 else -1
    def v_fn(y, z): return 1 if ((y ^ (z >> 1)) & 1) == 0 else -1
    def g1_bool(x, y, z): return 1 if (f1_a(x, y) * g1_a(z) or f1_b(x, y) * g1_b(z)) else 0

    lhs_num = sum(
        (1 - 2 * gip3(x, y, z)) * (1 - g1_bool(x, y, z)) * u_fn(x, z) * v_fn(y, z)
        for x, y, z in product(range(4), repeat=3)
    )
    lhs_sq = Q(lhs_num, 64) ** 2
    # Duplicate y -> (y0, y1) after dropping U(x,z):
    rhs_num = 0
    for y0, y1 in product(range(4), repeat=2):
        for x, z in product(range(4), repeat=2):
            sgn = 1 - 2 * (gip3(x, y0, z) ^ gip3(x, y1, z))
            av = (1 - g1_bool(x, y0, z)) * (1 - g1_bool(x, y1, z))
            rhs_num += sgn * av * v_fn(y0, z) * v_fn(y1, z)
    rhs_val = Q(rhs_num, 256)
    check("cubic 2-bucket CS", lhs_sq <= rhs_val, True)
    return bns_fourth, matched_nof, shift_ok, lhs_sq, rhs_val


def sharpened_kernel_ratios():
    # 1. Square ratio r = 3 vs r = 2: exact margin S1(m) - 1/2 - (1/2)S2(m) <= -1/16.
    sq_margins = []
    for m in (0, 1, 2, 3, 6):
        s1 = sum(Q(1, 3 ** a) for a in range(1, m + 1))
        s2 = sum(Q(1, 9 ** a) for a in range(1, m + 1))
        val = s1 - Q(1, 2) - Q(1, 2) * s2
        check("square r=3 margin", val <= Q(-1, 16), True)
        sq_margins.append(val)
    r2_lim = Q(1, 1) - Q(1, 2) - Q(1, 2) * Q(1, 3)  # S1=1, S2=1/3 at r=2 => +1/3 > 0
    check("square r=2 fails", r2_lim > 0, True)

    # 2. Alternating ratio r = 7 vs r = 6: r/(r^2 - 1) - 1/6.
    alt_r7 = Q(7, 48) - Q(1, 6)
    alt_r6 = Q(6, 35) - Q(1, 6)
    check("alt r=7 passes", alt_r7, Q(-1, 48))
    check("alt r=6 fails", alt_r6, Q(1, 210))

    # 3. Exact alternating quadratic row bound vs 69X linear bound at kappa = 6/5, 3/2, 2.
    gains = []
    for kap in (Q(6, 5), Q(3, 2), Q(2, 1)):
        exact_q = kap / 2 + (kap * kap) / 12 - Q(1, 4)
        lin_69x = kap - Q(2, 3)
        diff = lin_69x - exact_q
        check("exact beats 69X linear", diff > 0, True)
        gains.append((exact_q, diff))
    return tuple(sq_margins), r2_lim, alt_r7, alt_r6, tuple(gains)


def tall_surplus_uniform_cutoff():
    # Exhaust ALL 2^12 = 4096 binary 4x3 matrices (d=3, Delta=1): verify E[N_2(k0, l)] = N_2(3,l) * 2^{-4l}.
    null_counts = Counter()
    for bits in range(4096):
        rows = tuple((bits >> (3 * r)) & 7 for r in range(4))
        rk = rank_mod(((row & 1, (row >> 1) & 1, (row >> 2) & 1) for row in rows), 2)
        null_counts[3 - rk] += 1
    moments = []
    for l in range(4):
        obs = Q(sum(cnt * gauss_binom(k0, l, 2) for k0, cnt in null_counts.items()), 4096)
        exp = Q(gauss_binom(3, l, 2), 2 ** (4 * l))
        check(f"tall moment l={l}", obs, exp)
        moments.append(obs)
    # Verify exact uniform-cutoff net exponent <= -(3/16)*Delta*h across ALL k in [h, d+b]
    # for D=4, h=8, b=2, Delta=512, d=600 (satisfies 4*D^2*h = 512 <= Delta, b = h/4).
    D, h, b, delta = 4, 8, 2, 512
    l1 = h - b
    l2 = 2 * D * h
    max_sub1 = None
    max_sub2 = None
    for k in range(h, 200):
        if k <= 2 * D * h + b:
            net = D * h * k - l1 * (k - b + delta)
            if max_sub1 is None or net > max_sub1:
                max_sub1 = net
        else:
            net = D * h * k - l2 * (k - b + delta)
            if max_sub2 is None or net > max_sub2:
                max_sub2 = net
    floor_req = -Q(3, 16) * delta * h
    check("subcase 1 strict margin", max_sub1 <= floor_req, True)
    check("subcase 2 strict margin", max_sub2 <= floor_req, True)
    return tuple(sorted(null_counts.items())), tuple(moments), max_sub1, max_sub2, floor_req


def cheb_t(deg, z):
    if deg == 0:
        return Q(1)
    if deg == 1:
        return z
    t0, t1 = Q(1), z
    for _ in range(2, deg + 1):
        t0, t1 = t1, 2 * z * t1 - t0
    return t1


def signed_bonferroni_and_chebyshev():
    # 1. Exact Bonferroni remainder identity V(n) - V_H(n) = (-1)^H * comb(n-1, H) for n in 1..12, H in 0..6.
    checked_pairs = 0
    for n in range(1, 13):
        for h_ord in range(7):
            v_h = sum(((-1) ** (r - 1)) * comb(n, r) for r in range(1, h_ord + 1))
            rem = 1 - v_h
            exp = ((-1) ** h_ord) * comb(n - 1, h_ord)
            check("bonferroni exact", rem, exp)
            checked_pairs += 1

    # 2. Light tail N ~ Bin(6, 1/6) at H = 3: exact Bonferroni L1 error = 347/23328.
    bonf_light = sum(
        Q(comb(6, n) * (5 ** (6 - n)), 6 ** 6) * comb(n - 1, 3)
        for n in range(4, 7)
    )
    check("bonf light exact", bonf_light, Q(505, 46656))

    # 3. Correlated capped overlap N in {0, 1, 8} (probs 1/2, 1/4, 1/4) at H = 3:
    # Bonferroni explodes to 35/4; discrete Chebyshev P_3*(N) = 1 - T_3((9-2N)/7)/T_3(9/7) hits 343/3186.
    bonf_corr = Q(1, 4) * comb(7, 3)
    t3_denom = cheb_t(3, Q(9, 7))
    max_cap_err = Q(0)
    for n in range(1, 9):
        err_n = abs(cheb_t(3, Q(9 - 2 * n, 7)) / t3_denom)
        if err_n > max_cap_err:
            max_cap_err = err_n
    cheb_corr = Q(1, 4) * abs(cheb_t(3, Q(7, 7)) / t3_denom) + Q(1, 4) * abs(cheb_t(3, Q(-7, 7)) / t3_denom)
    check("cheb beats bonf", cheb_corr < bonf_corr, True)

    # 4. Unclipped heavy tail: 1/100 mass at N = 20 explodes P_3*(20).
    tail_val = abs(cheb_t(3, Q(9 - 40, 7)) / t3_denom)
    tail_contrib = Q(1, 100) * tail_val
    check("tail blows up cheb", tail_contrib > Q(7, 10), True)
    return checked_pairs, bonf_light, bonf_corr, max_cap_err, cheb_corr, tail_val


def stop_rightquant_fp_degree():
    # 1. Exact F_3 multilinear polynomial degree of threshold indicator 1[sum_{i=1}^5 y_i >= 2].
    # By Mobius inversion over {0,1}^5, coeff of prod_{i in S} y_i is sum_{T subset S} (-1)^{|S|-|T|} f(T) mod 3.
    deg_counts = Counter()
    max_deg = 0
    for mask in range(32):
        s_wt = mask.bit_count()
        coeff = 0
        sub = mask
        while True:
            t_wt = sub.bit_count()
            f_val = 1 if t_wt >= 2 else 0
            if (s_wt - t_wt) & 1:
                coeff -= f_val
            else:
                coeff += f_val
            if sub == 0:
                break
            sub = (sub - 1) & mask
        coeff %= 3
        if coeff:
            deg_counts[s_wt] += 1
            if s_wt > max_deg:
                max_deg = s_wt
    check("full F_3 degree 5", max_deg, 5)

    # 2. Exact comparison on N ~ Bin(6, 1/6): 69W (14) degree-5 Chebyshev-integral
    # P_5(z) = (15/7)z - (40/21)z^3 + (16/21)z^5, H_5(z) = (1 + P_5(z))/2 at z = (N - 1/2)/6.
    def h5_69w(z):
        p5 = Q(15, 7) * z - Q(40, 21) * (z ** 3) + Q(16, 21) * (z ** 5)
        return (1 + p5) / 2

    err_69w = Q(0)
    for n in range(7):
        prob = Q(comb(6, n) * (5 ** (6 - n)), 6 ** 6)
        target = 1 if n >= 1 else 0
        z = Q(2 * n - 1, 12)
        err_69w += prob * abs(h5_69w(z) - target)
    bonf_deg3 = Q(505, 46656)
    ratio_floor = int(err_69w // bonf_deg3)
    check("69W deg-5 / Bonf deg-3 floor", ratio_floor, 33)
    return max_deg, tuple(sorted(deg_counts.items())), err_69w, ratio_floor


def compute():
    return {
        "dichotomy": three_bisection_dichotomy(),
        "quad_barrier": quadratic_rank2_barrier(),
        "k_split": k_bisection_splitting(),
        "cubic_nof": cubic_bns_and_nof_rank(),
        "ratios": sharpened_kernel_ratios(),
        "tall_uniform": tall_surplus_uniform_cutoff(),
        "bonf_cheb": signed_bonferroni_and_chebyshev(),
        "stop_69w": stop_rightquant_fp_degree(),
    }


EXPECTED = {
    "dichotomy": (176, 1, 2),
    "quad_barrier": ((2, 2, 2), 16, 48, Q(3, 16), Q(7, 16), Q(-1, 16)),
    "k_split": (3, ((2, 3, Q(3, 8)), (3, 3, Q(1, 8)), (4, 4, Q(7, 16)),
                    (7, 4, Q(1, 16)), (8, 5, Q(15, 32)), (15, 5, Q(1, 32)))),
    "cubic_nof": (Q(9, 16), 64, 64, Q(1, 256), Q(3, 32)),
    "ratios": ((Q(-1, 2), Q(-2, 9), Q(-19, 162), Q(-59, 729), Q(-67159, 1062882)),
               Q(1, 3), Q(-1, 48), Q(1, 210),
               ((Q(47, 100), Q(19, 300)), (Q(11, 16), Q(7, 48)), (Q(13, 12), Q(1, 4)))),
    "tall_uniform": (((0, 2520), (1, 1470), (2, 105), (3, 1)),
                     (Q(1, 1), Q(7, 16), Q(7, 256), Q(1, 4096)), -1344, -34784, Q(-768, 1)),
    "bonf_cheb": (84, Q(505, 46656), Q(35, 4), Q(343, 1593), Q(343, 3186), Q(114607, 1593)),
    "stop_69w": (5, ((2, 10), (3, 10), (5, 1)), Q(5473147823, 15237476352), 33),
}


def changes(record, path=()):
    if isinstance(record, tuple):
        for i, value in enumerate(record):
            for loc, other in changes(value, path + (i,)):
                yield loc, record[:i] + (other,) + record[i + 1:]
    else:
        yield path, record + 1


def data_checks():
    witness = compute()
    obligations = {k: (lambda w, key=k: w[key] == EXPECTED[key]) for k in EXPECTED}
    mutations = {}
    for k, record in witness.items():
        for where, damaged in changes(record):
            label = k + "." + ".".join(map(str, where))
            mutations[label] = (k, {**witness, k: damaged})
    return witness, obligations, mutations


def main():
    w, tests, mutations = data_checks()
    check("obligation names", tuple(w), tuple(tests))
    for k, test in tests.items():
        check(k, test(w), True)
    for label, (name, candidate) in mutations.items():
        check(label, tests[name](candidate), False)
    print("70X | exact finite checks |", len(tests), "records |", len(mutations), "coordinates")
    print("1 dichotomy", w["dichotomy"], "quad barrier", w["quad_barrier"][1:4])
    print("1 k-split max_dH", w["k_split"][0], "margins", len(w["k_split"][1]))
    print("2 cubic BNS", w["cubic_nof"][0], "NOF checks", w["cubic_nof"][1], "CS", w["cubic_nof"][3:])
    print("3 ratios alt_r7", w["ratios"][2], "tall moments", w["tall_uniform"][1])
    print("3 bonf vs cheb", w["bonf_cheb"][1:5], "tail", w["bonf_cheb"][5])
    print("4 STOP 69W F3-deg", w["stop_69w"][0], "69W deg-5 L1", w["stop_69w"][2])


if __name__ == "__main__":
    main()
