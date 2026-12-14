#!/usr/bin/env python3
"""
Track 32 Executable Mathematical & Numerical Verification Script
================================================================
Independently verifies (using floating-point numerical corroboration alongside
exact integer arithmetic for Muroga certificates; formal proofs live in Lean 4):
  1. Front A (Small-Prime Sharp Weil, Numerical Check): |S_r| <= (4 m_y + 3 m_x) sqrt(p)
     (active-pole exclusion) and <= (4 m_y + 3 m_x) sqrt(p) + (r - m_y - m_x) (all-r exclusion)
     across p in {13, 43, 61, 67, 79, 97, 127}, for r = 2, 3, 4 (genuine pure-y with xi = 0,
     pure-x with eta = 0, mixed, and inactive-shift cases), over ALL Lang twists alpha in Z/nZ.
  2. Front A (Numerical r-Pole L-Polynomial Degree & Newton Vanishing): Computes S_1..S_8 over
     F_{5^m} on E: y^2 = x^3 + x + 1 (#E(F_5) = 9) for r=2 x-only (D0=6), mixed (D0=7), and
     genuine y-only (xi=0, D0=8), checking numerically c_7 = c_8 = 0 for D0=6, c_8 = 0 and
     |c_7| = 5^{7/2} for D0=7, |c_8| = 5^4 for D0=8, and Durand-Kerner root moduli = sqrt(5).
  3. Front B (Multi-Child BIP-32 Product-Expansion, Oscillatory Subset-Sum, & Small-Curve XOR
     Bias Checks): Directly tests and asserts (a) the 2^r-term product-sine expansion identity
     and exact coefficient-mass = 1, (b) the oscillatory subset-sum identity for
     prod_j (mu - delta_j) - mu^r and sum_{J != empty} |J| = r 2^{r-1}, (c) the smooth
     product-sine spectral bound <= 4 r sqrt(p) and oscillatory minorant bound <= mu^r r 2^{r-1}
     (4 sqrt(p) + 1) on small curves, and (d) the raw unweighted XOR bound (explicitly reporting
     its nontriviality threshold r <= 17 on secp256k1 and r <= 32 on NIST P-521).
  4. Front B (Concrete secp256k1 & NIST P-521 Certificates): Exact integer Muroga certificates,
     conservatively rounded Forster sign-rank / UPP / THR_W / MAJ / THR_s o THR lower bounds for
     r in {2, 3, 4, 8, 16, 32} on BOTH literal secp256k1 and literal NIST P-521 (y_parity &
     LSB(x)), plus asserted pairwise correlation ceilings (< 2^-124 on secp256k1, < 2^-257 on P-521).
"""

import cmath
import itertools
import math

SECP_P = 2**256 - 2**32 - 977
SECP_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
P521_P = 2**521 - 1
P521_N = 0x01FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFA51868783BF2F966B7FCC0148F709A5D03BB5C9B8899C47AEBB6FB71E91386409


def floor2(x: float) -> float:
    """Conservative downward truncation to 2 decimal places (for lower bounds)."""
    return math.floor(x * 100.0) / 100.0


def ceil2(x: float) -> float:
    """Conservative upward truncation to 2 decimal places (for upper bounds)."""
    return math.ceil(x * 100.0) / 100.0


def ec_add_fp(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_points_fp(a, b, p):
    pts = [None]
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        for y in range(p):
            if (y * y) % p == rhs:
                pts.append((x, y))
    return pts


def verify_part1_small_prime_weil():
    print("=== PART 1: Small-Prime r-Pole Sharp Weil Numerical Check (p = 13..127) ===")
    primes = [13, 43, 61, 67, 79, 97, 127]
    for p in primes:
        pts = ec_points_fp(0, 7, p)
        n = len(pts)
        # Find a generator of the cyclic group E(F_p)
        G = None
        for cand in pts[1:]:
            kG = [None]
            cur = None
            for _ in range(n - 1):
                cur = ec_add_fp(cur, cand, 0, p)
                if cur is None:
                    break
                kG.append(cur)
            if len(kG) == n and ec_add_fp(kG[-1], cand, 0, p) is None:
                G = cand
                break
        assert G is not None, f"Curve y^2 = x^3 + 7 over F_{p} not cyclic"
        sp = math.sqrt(p)

        def max_over_alpha(shifts, xis, etas, exclude_all=False):
            m_y = sum(1 for e in etas if e % p != 0)
            m_x = sum(1 for x, e in zip(xis, etas) if e % p == 0 and x % p != 0)
            best = 0.0
            for alpha in range(n):
                tot = 0j
                for k in range(n):
                    skip = False
                    val = 0
                    for s, xi, eta in zip(shifts, xis, etas):
                        kk = (k + s) % n
                        act = (xi % p != 0) or (eta % p != 0)
                        if kk == 0:
                            if exclude_all or act:
                                skip = True
                                break
                        elif act:
                            x, y = kG[kk]
                            val = (val + xi * x + eta * y) % p
                    if not skip:
                        tot += cmath.exp(2j * math.pi * ((alpha * k) % n) / n) * cmath.exp(
                            2j * math.pi * val / p
                        )
                best = max(best, abs(tot))
            return best, m_y, m_x

        cases = [
            ("r=2 pure-yy(D0=8)", [0, 1], [0, 0], [1, 3], False),
            ("r=2 xy(D0=7)", [0, 2], [1, 3], [1, 0], False),
            ("r=2 pure-xx(D0=6)", [1, 3], [2, 5], [0, 0], False),
            ("r=3 pure-yyy(D0=12)", [0, 1, 2], [0, 0, 0], [1, 2, 1], False),
            ("r=3 yxx(D0=10)", [0, 1, 3], [1, 2, 4], [2, 0, 0], False),
            ("r=4 mix(D0=14)", [0, 1, 2, 3], [1, 2, 3, 4], [1, 2, 0, 0], False),
            ("r=3 inact-pole(D0=3)", [0, 1, 2], [2, 0, 0], [0, 0, 0], False),
            ("r=3 inact-all(D0=3+2)", [0, 1, 2], [2, 0, 0], [0, 0, 0], True),
        ]
        ratios = []
        for label, sh, xis, etas, ex_all in cases:
            val, my, mx = max_over_alpha(sh, xis, etas, ex_all)
            r = len(sh)
            bound = (4 * my + 3 * mx) * sp + ((r - my - mx) if ex_all else 0)
            assert val <= bound + 1e-9, f"FAILED {label} at p={p}: {val} > {bound}"
            ratios.append(f"{label.split()[1]}={val/sp:.2f}")
        print(f"  p={p:3d}, n={n:3d}: " + ", ".join(ratios) + "  [ALL OK]")


def poly_mul(a, b, p):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                res[i + j] = (res[i + j] + x * y) % p
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_mod(a, m, p):
    a = list(a)
    dm = len(m) - 1
    while len(a) - 1 >= dm:
        if a[-1] != 0:
            c = a[-1]
            sh = len(a) - 1 - dm
            for i in range(dm + 1):
                a[sh + i] = (a[sh + i] - c * m[i]) % p
        a.pop()
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a if a else [0]


def poly_pow_mod(base, exp, m, p):
    res = [1]
    b = poly_mod(base, m, p)
    while exp > 0:
        if exp & 1:
            res = poly_mod(poly_mul(res, b, p), m, p)
        b = poly_mod(poly_mul(b, b, p), m, p)
        exp >>= 1
    return res


def find_prim_poly(p, deg):
    q = p**deg
    n = q - 1
    pf = []
    d = 2
    tmp = n
    while d * d <= tmp:
        if tmp % d == 0:
            pf.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1:
        pf.append(tmp)
    for coeffs in itertools.product(range(p), repeat=deg):
        f = list(coeffs) + [1]
        if f[0] == 0:
            continue
        if poly_pow_mod([0, 1], q - 1, f, p) != [1]:
            continue
        if all(poly_pow_mod([0, 1], (q - 1) // pr, f, p) != [1] for pr in pf):
            return f
    raise RuntimeError("primitive polynomial not found")


def verify_part2_numerical_Lpoly():
    print("\n=== PART 2: Numerical r-Pole L-Polynomial Degree & Newton Vanishing (F_{5^m}, m=1..8) ===")
    p, a0, b0 = 5, 1, 1  # E: y^2 = x^3 + x + 1, #E(F_5) = 9, cyclic with G = (0, 1)
    G = (0, 1)
    kG = [None]
    cur = None
    for _ in range(8):
        cur = ec_add_fp(cur, G, a0, p)
        kG.append(cur)
    assert ec_add_fp(kG[-1], G, a0, p) is None
    pt2k = {P: k for k, P in enumerate(kG)}

    configs = [
        ("r=2 pure-x (D0=6)", [(0, 1, 0), (1, 2, 0)], 1, 6),
        ("r=2 mixed  (D0=7)", [(0, 1, 1), (1, 2, 0)], 2, 7),
        ("r=2 pure-y (D0=8)", [(0, 0, 1), (1, 0, 3)], 1, 8),
    ]
    S_vals = {name: [] for name, _, _, _ in configs}
    w9 = [cmath.exp(2j * math.pi * k / 9) for k in range(9)]
    w5 = [cmath.exp(2j * math.pi * k / 5) for k in range(5)]

    for m in range(1, 9):
        q = p**m
        if m == 1:
            for name, poles, alpha, _ in configs:
                tot = 0j
                for k in range(9):
                    P = kG[k]
                    if any(ec_add_fp(P, kG[s], a0, p) is None for s, _, _ in poles):
                        continue
                    val = 0
                    for s, xi, eta in poles:
                        Q = ec_add_fp(P, kG[s], a0, p)
                        val = (val + xi * Q[0] + eta * Q[1]) % p
                    tot += w9[(alpha * k) % 9] * w5[val]
                S_vals[name].append(tot)
            continue

        f = find_prim_poly(p, m)
        exp_t = [0] * (2 * (q - 1))
        log_t = [-1] * q
        vec = [1] + [0] * (m - 1)
        for i in range(q - 1):
            val = 0
            pw = 1
            for c in vec:
                val += c * pw
                pw *= p
            exp_t[i] = val
            exp_t[i + q - 1] = val
            log_t[val] = i
            top = vec[-1]
            vec = [0] + vec[:-1]
            if top:
                for j in range(m):
                    vec[j] = (vec[j] - top * f[j]) % p

        def add_one(v):
            d = v % p
            return v - d + ((d + 1) % p)

        zech = [log_t[add_one(exp_t[i])] for i in range(q - 1)]
        half = (q - 1) // 2

        def mul(u, v):
            return 0 if (u == 0 or v == 0) else exp_t[log_t[u] + log_t[v]]

        def add(u, v):
            if u == 0:
                return v
            if v == 0:
                return u
            lu, lv = log_t[u], log_t[v]
            z = zech[(lv - lu) % (q - 1)]
            return 0 if z == -1 else exp_t[lu + z]

        def neg(u):
            return 0 if u == 0 else exp_t[log_t[u] + half]

        def sub(u, v):
            return add(u, neg(v))

        def inv(u):
            return exp_t[(q - 1) - log_t[u]]

        def frob(u):
            return 0 if u == 0 else exp_t[(log_t[u] * p) % (q - 1)]

        basis_tr = []
        pw = 1
        for _ in range(m):
            s_acc, cur_v = 0, pw
            for _ in range(m):
                s_acc = add(s_acc, cur_v)
                cur_v = frob(cur_v)
            assert s_acc < p
            basis_tr.append(s_acc)
            pw *= p
        tr_t = [0] * q
        for v in range(1, q):
            t_v, tmp, idx = 0, v, 0
            while tmp:
                t_v += (tmp % p) * basis_tr[idx]
                tmp //= p
                idx += 1
            tr_t[v] = t_v % p

        def ec_add_fq(P, Q):
            if P is None:
                return Q
            if Q is None:
                return P
            x1, y1 = P
            x2, y2 = Q
            if x1 == x2:
                if add(y1, y2) == 0:
                    return None
                lam = mul(add(mul(3, mul(x1, x1)), 1), inv(mul(2, y1)))
            else:
                lam = mul(sub(y2, y1), inv(sub(x2, x1)))
            x3 = sub(sub(mul(lam, lam), x1), x2)
            y3 = sub(mul(lam, sub(x1, x3)), y1)
            return (x3, y3)

        acc = [0j] * len(configs)
        S_G = (0, 1)
        for x in range(q):
            x2 = mul(x, x)
            rhs = add(add(mul(x2, x), x), 1)
            if rhs == 0:
                ys = [0]
            else:
                lr = log_t[rhs]
                if lr & 1:
                    continue
                y0 = exp_t[lr >> 1]
                ys = [y0, neg(y0)]
            for y in ys:
                P = (x, y)
                if P == (0, 4):
                    continue
                T = P
                fx, fy = x, y
                for _ in range(m - 1):
                    fx, fy = frob(fx), frob(fy)
                    T = ec_add_fq(T, (fx, fy))
                tk = pt2k[T]
                PG = ec_add_fq(P, S_G)
                tx0, ty0 = tr_t[x], tr_t[y]
                tx1, ty1 = tr_t[PG[0]], tr_t[PG[1]]
                for ci, (_, poles, alpha, _) in enumerate(configs):
                    val = (
                        poles[0][1] * tx0
                        + poles[0][2] * ty0
                        + poles[1][1] * tx1
                        + poles[1][2] * ty1
                    ) % p
                    acc[ci] += w9[(alpha * tk) % 9] * w5[val]
        for ci, (name, _, _, _) in enumerate(configs):
            S_vals[name].append(acc[ci])

    def check_roots_numerical(c, deg, p_val):
        roots = [cmath.rect(math.sqrt(p_val) * 0.98, 2 * math.pi * i / deg + 0.13) for i in range(deg)]
        for _ in range(300):
            for i in range(deg):
                z = roots[i]
                pz = sum(c[d] * (z ** (deg - d)) for d in range(deg + 1))
                denom = 1.0 + 0j
                for j in range(deg):
                    if i != j:
                        denom *= z - roots[j]
                roots[i] = z - pz / denom
        return max(abs(abs(r) - math.sqrt(p_val)) for r in roots)

    for name, _, _, D0 in configs:
        S = [None] + S_vals[name]
        c = [1.0 + 0j]
        for d in range(1, 9):
            c.append(sum(S[k] * c[d - k] for k in range(1, d + 1)) / d)
            assert abs(S[d]) <= D0 * (p ** (d / 2)) + 1e-7
        if D0 == 6:
            assert abs(abs(c[6]) - p**3) < 1e-6, f"|c_6| = {abs(c[6])}"
            assert abs(c[7]) < 1e-7 and abs(c[8]) < 1e-6, f"c_7={c[7]}, c_8={c[8]}"
            max_err = check_roots_numerical(c, 6, p)
            assert max_err < 1e-7, f"Root modulus error {max_err}"
            print(
                f"  {name}: |c_6|={abs(c[6]):.4f} (~5^3), |c_7|={abs(c[7]):.2e}, "
                f"|c_8|={abs(c[8]):.2e}, max||omega|-sqrt(5)|={max_err:.2e}  [NUMERICAL OK]"
            )
        elif D0 == 7:
            assert abs(abs(c[7]) - p**3.5) < 1e-5, f"|c_7| = {abs(c[7])}"
            assert abs(c[8]) < 1e-6, f"c_8 != 0: {c[8]}"
            max_err = check_roots_numerical(c, 7, p)
            assert max_err < 1e-7, f"Root modulus error {max_err}"
            print(
                f"  {name}: |c_7|={abs(c[7]):.4f} (~5^(7/2)), |c_8|={abs(c[8]):.2e}, "
                f"max||omega|-sqrt(5)|={max_err:.2e}  [NUMERICAL OK]"
            )
        else:
            assert abs(abs(c[8]) - p**4) < 1e-4, f"|c_8| = {abs(c[8])}"
            max_err = check_roots_numerical(c, 8, p)
            assert max_err < 1e-6, f"Root modulus error {max_err}"
            print(
                f"  {name}: |c_8|={abs(c[8]):.4f} (~5^4={p**4}), "
                f"max||omega|-sqrt(5)|={max_err:.2e}  [NUMERICAL OK]"
            )


def verify_part3_product_identities_and_small_curves():
    print("\n=== PART 3: Product-Expansion, Oscillatory Subset-Sum, & Small-Curve XOR Bias ===")
    # 1. Algebraic combinatorial identity sum_{J != empty} |J| = r * 2^{r-1} & product-sine coeff mass = 1
    for r in [1, 2, 3, 4, 5, 8]:
        mass = sum(abs(math.prod(0.5j * eps for eps in signs)) for signs in itertools.product((-1, 1), repeat=r))
        assert abs(mass - 1.0) < 1e-12, f"Product-sine coeff mass != 1 for r={r}: {mass}"
        subset_sum = sum(
            k * math.comb(r, k) for k in range(1, r + 1)
        )
        assert subset_sum == r * (2 ** (r - 1))
    print("  Verified product-sine expansion coeff mass = 1 and sum_{J!=empty} |J| = r*2^{r-1} (r=1..8)  [OK]")

    # 2. Small-curve numerical verification of smooth witness, pointwise 2^r-term expansion,
    #    oscillatory minorant subset-sum decomposition, and raw XOR spectrum
    M0 = 5
    mu = (2.0 / math.pi) * (1.0 - 1.0 / (2 * M0 + 1))

    def abs_sin_osc(theta):
        return (4.0 / math.pi) * sum(math.cos(2 * m * theta) / (4 * m * m - 1) for m in range(1, M0 + 1))

    for p in [43, 61, 67, 97, 127]:
        pts = ec_points_fp(0, 7, p)
        n = len(pts)
        G = pts[1]
        kG = [None]
        cur = None
        for _ in range(n - 1):
            cur = ec_add_fp(cur, G, 0, p)
            kG.append(cur)
        assert len(kG) == n and ec_add_fp(kG[-1], G, 0, p) is None
        sp = math.sqrt(p)
        L1_odd = (2 / math.pi) * math.log(p) + 1.0
        half_p = (p - 1) // 2

        def sinemask(v):
            return -math.sin(2 * math.pi * half_p * v / p)

        for r in [2, 3]:
            shifts = list(range(r))
            # Check pointwise 2^r-term exponential expansion of W(k) and subset-sum expansion of m(k) - mu^r
            W_vals = []
            m_err_vals = []
            raw_vals = []
            for k in range(n):
                ys = [0 if kG[(k + s) % n] is None else kG[(k + s) % n][1] for s in shifts]
                # Pointwise 2^r-term sineMask expansion check
                W_k = math.prod(sinemask(y) for y in ys)
                W_exp = sum(
                    math.prod(
                        (0.5j * eps) * cmath.exp(2j * math.pi * ((eps * half_p * y) % p) / p)
                        for eps, y in zip(signs, ys)
                    )
                    for signs in itertools.product((-1, 1), repeat=r)
                )
                assert abs(W_k - W_exp) < 1e-11, f"W expansion mismatch at p={p}, r={r}, k={k}"
                W_vals.append(W_k)

                # Pointwise oscillatory subset-sum decomposition check:
                # prod_j (mu - delta_j) - mu^r == sum_{empty != J} mu^{r-|J|} prod_{j in J} (-delta_j)
                deltas = [abs_sin_osc(math.pi * y / p) for y in ys]
                m_k = math.prod(mu - d for d in deltas)
                sub_rhs = 0.0
                for t in range(1, r + 1):
                    for J in itertools.combinations(range(r), t):
                        sub_rhs += (mu ** (r - t)) * math.prod(-deltas[j] for j in J)
                assert abs((m_k - mu**r) - sub_rhs) < 1e-12, f"Subset-sum mismatch at p={p}, r={r}, k={k}"
                m_err_vals.append(m_k - mu**r)
                raw_vals.append(math.prod(-1 if (y % 2 == 1) else 1 for y in ys))

            max_smooth = 0.0
            max_m_err = 0.0
            max_raw = 0.0
            for alpha in range(n):
                s_sm = 0j
                s_me = 0j
                s_rw = 0j
                for k in range(n):
                    ph = cmath.exp(2j * math.pi * ((alpha * k) % n) / n)
                    s_sm += ph * W_vals[k]
                    s_me += ph * m_err_vals[k]
                    s_rw += ph * raw_vals[k]
                max_smooth = max(max_smooth, abs(s_sm))
                max_m_err = max(max_m_err, abs(s_me))
                max_raw = max(max_raw, abs(s_rw))

            B_M = 4 * r * sp
            B_E = (mu**r) * r * (2 ** (r - 1)) * (4 * sp + 1.0)
            B_raw = r + 4 * r * sp * (L1_odd**r)
            assert max_smooth <= B_M + 1e-8
            assert max_m_err <= B_E + 1e-8
            assert max_raw <= B_raw + 1e-8
            # Verify raw bound exceeds n on these tiny curves (explicitly noted as diagnostic)
            assert B_raw > n
        print(
            f"  p={p:3d}, n={n:3d}: r=2,3 pointwise W & subset-sum identities, "
            f"|W^|<=4r*sqrt(p), |m_err^|<=B_E verified (note: B_raw > n on tiny curves)  [OK]"
        )

    # 3. Exact nontriviality window of raw unweighted y-parity HasOpNormLe on secp256k1 & NIST P-521
    for name, p, n, max_nontriv_r in [("secp256k1", SECP_P, SECP_N, 17), ("NIST P-521", P521_P, P521_N, 32)]:
        sp = math.sqrt(p)
        L1 = (2 / math.pi) * math.log(p) + 1.0
        b_ok = max_nontriv_r + 4 * max_nontriv_r * sp * (L1**max_nontriv_r)
        b_triv = (max_nontriv_r + 1) + 4 * (max_nontriv_r + 1) * sp * (L1 ** (max_nontriv_r + 1))
        assert b_ok < n, f"Expected raw y-parity nontrivial at r={max_nontriv_r} on {name}"
        assert b_triv >= n, f"Expected raw y-parity trivial at r={max_nontriv_r+1} on {name}"
        print(
            f"  Raw y-parity HasOpNormLe nontriviality window ({name}): "
            f"nontrivial for r <= {max_nontriv_r}, trivial (>= n) by r = {max_nontriv_r + 1}  [OK]"
        )


def verify_part4_secp_and_p521_concrete():
    print("\n=== PART 4: Concrete secp256k1 & NIST P-521 Multi-Child BIP-32 Certificates ===")
    # 1. Exact integer Muroga certificates: (s+1)^(s+1) < ((K+1) * 2^s)^2, s * K == B < 2^exp
    muroga_certs = [
        (46, 27984648796847587866306344, 1287293844654989041850091824, 91),
        (51, 183466660386537233316799232018, 9356799679713398899156760832918, 103),
        (53, 6607569578931298404160881498741, 350201187683358815420526719433273, 109),
        (55, 246953391382495871652459563712512, 13582436526037272940885276004188160, 114),
        (56, 1530219138803337497677950289376964, 85692271772986899869965216205109984, 117),
        (93, 55108618304650017061400265364374188762018674500271315503743005988,
             5125101502332451586710224678886799554867736728525232341848099556884, 222),
        (97, 234513651826587302351499608542339713502212120698964061939812319353980,
             22747824227178968328095462028606952209714575707799514008161794977336060, 234),
        (99, 15777218104420236108234571305655724593464128702180460095405578613281250,
             1561944592337603374715222559259916734752948741515865549445152282714843750, 240),
        (100, 130385653973521410255862957586946152912605885438734345794440482965483792,
              13038565397352141025586295758694615291260588543873434579444048296548379200, 243),
        (101, 1082877170239492130108865703406564615345410545005374129691676033079871947,
              109370594194188705140995436044063026149886465045542787098859279341067066647, 246),
    ]
    for s, K, B, exp in muroga_certs:
        assert (s + 1) ** (s + 1) < ((K + 1) * (2**s)) ** 2
        assert s * K == B
        assert B < 2**exp
    print(f"  Verified all {len(muroga_certs)} exact integer Muroga certificates  [OK]")

    # 2. Verify concrete secp256k1 & P-521 floors (M0 = 1000) matching Lean theorems
    M0 = 1000
    mu = (2 / math.pi) * (1 - 1 / (2 * M0 + 1))

    def stair_ub(b):
        return (4 / math.pi) * (1 + 0.5 * (b - 1) * math.log(2)) + math.pi / 14

    targets = [
        # (name, p, n, b, C, [(r, sr_full_exp, sr_cube_exp, thrW_exp, thr_gates)])
        ("secp256k1 y_parity", SECP_P, SECP_N, 255, 4, [
            (2, 122, 121, 115, 56),
            (3, 121, 120, 114, 56),
            (4, 120, 119, 113, 56),
            (8, 115, 114, 109, 54),
            (16, 106, 105, 103, 52),
            (32, 89, 88, 92, 47),
        ]),
        ("secp256k1 LSB(x)", SECP_P, SECP_N, 255, 3, [
            (2, 123, 122, 116, 57),
            (3, 121, 120, 115, 56),
            (4, 120, 119, 113, 56),
            (8, 116, 115, 110, 54),
            (16, 107, 106, 104, 52),
            (32, 90, 89, 92, 47),
        ]),
        ("NIST P-521 y_parity", P521_P, P521_N, 520, 4, [
            (2, 255, 254, 247, 102),
            (3, 253, 252, 246, 102),
            (4, 252, 251, 245, 101),
            (8, 248, 247, 241, 100),
            (16, 239, 238, 235, 98),
            (32, 222, 221, 223, 94),
        ]),
        ("NIST P-521 LSB(x)", P521_P, P521_N, 520, 3, [
            (2, 255, 254, 247, 102),
            (3, 254, 253, 246, 102),
            (4, 253, 252, 245, 101),
            (8, 248, 247, 241, 100),
            (16, 239, 238, 235, 98),
            (32, 222, 221, 223, 94),
        ]),
    ]

    muroga_by_s = {s: B for s, _, B, _ in muroga_certs}
    for name, p, n, b, C, rows in targets:
        sp = math.sqrt(p)
        sc = stair_ub(b) + 1.0
        print(f"  {name} (conservatively floor-truncated log2 lower bounds):")
        for r, sr_f, sr_c, tw_e, gates in rows:
            mu_r = mu**r
            B_M = C * r * sp
            B_E = mu_r * r * (2 ** (r - 1)) * (C * sp + 1.0)
            assert B_M + B_E < mu_r * (2**b), f"{name} r={r} gap failed"
            lhs_sr_f = mu_r * n / (B_M + B_E)
            lhs_sr_c = mu_r * (2**b) / (B_M + B_E)
            lhs_tw = (mu_r * (2**b) - B_E) / (sc * B_M)
            assert lhs_sr_f > 2**sr_f, f"{name} r={r} sr_f failed"
            assert lhs_sr_c > 2**sr_c, f"{name} r={r} sr_c failed"
            assert lhs_tw > 2**tw_e, f"{name} r={r} tw failed"
            assert lhs_tw > muroga_by_s[gates - 1], f"{name} r={r} muroga failed"
            print(
                f"    r={r:2d}: sr_full > 2^{sr_f} (>=2^{floor2(math.log2(lhs_sr_f)):.2f}), "
                f"sr_cube > 2^{sr_c} (>=2^{floor2(math.log2(lhs_sr_c)):.2f}), "
                f"THR_W > 2^{tw_e} (>=2^{floor2(math.log2(lhs_tw)):.2f}), "
                f"THR_s o THR >= {gates}  [OK]"
            )

    # 3. Asserted pairwise (r = 2) quantitative correlation ceilings on literal secp256k1 & P-521
    #    Use exact integer arithmetic + high-precision Decimal (never float64!) to avoid
    #    losing O(2^-128) / O(2^-260) excess between sqrt(p) and n.
    from decimal import Decimal, localcontext, ROUND_CEILING
    pairwise_targets = [
        ("secp256k1", SECP_P, SECP_N, 124, 111),
        ("NIST P-521", P521_P, P521_N, 257, 241),
    ]
    for name, p, n, smooth_exp, raw_exp in pairwise_targets:
        # Exact integer verification of 8 * sqrt(p) / n < 2^(-smooth_exp)  <=>  64 * p * 2^(2*smooth_exp) < n^2
        assert 64 * p * (1 << (2 * smooth_exp)) < n * n, f"{name} exact integer smooth corr >= 2^-{smooth_exp}"
        with localcontext() as ctx:
            ctx.prec = 200
            dp = Decimal(p)
            dn = Decimal(n)
            sp_dec = dp.sqrt()
            # Conservative upper bound on 8 * sqrt(p) / n (add 1e-180 ULP safety margin)
            smooth_dec = (Decimal(8) * sp_dec) / dn + Decimal("1e-180")
            smooth_log2_ub = (smooth_dec.ln() / Decimal(2).ln()).quantize(Decimal("0.01"), rounding=ROUND_CEILING)
            # Verify smooth_corr < 2^(smooth_log2_ub) in exact high precision
            assert smooth_dec < Decimal(2) ** smooth_log2_ub
            # Conservative upper bound on (2 + 8 * sqrt(p) * L1^2) / n
            pi_lb = Decimal("3.1415926535897932384626433832795028841971")
            L1_ub = (Decimal(2) / pi_lb) * dp.ln() + Decimal(1) + Decimal("1e-35")
            raw_dec = (Decimal(2) + Decimal(8) * sp_dec * (L1_ub ** 2)) / dn + Decimal("1e-180")
            assert raw_dec < Decimal(2) ** Decimal(-raw_exp), f"{name} pairwise raw corr >= 2^-{raw_exp}"
            raw_log2_ub = (raw_dec.ln() / Decimal(2).ln()).quantize(Decimal("0.01"), rounding=ROUND_CEILING)
            assert raw_dec < Decimal(2) ** raw_log2_ub
        print(
            f"  Pairwise y-parity correlation ({name}, exact-int / 200-digit ceil upper bounds): "
            f"smooth < 2^-{smooth_exp} (<= 2^{smooth_log2_ub}), "
            f"raw < 2^-{raw_exp} (<= 2^{raw_log2_ub})  [OK]"
        )


if __name__ == "__main__":
    verify_part1_small_prime_weil()
    verify_part2_numerical_Lpoly()
    verify_part3_product_identities_and_small_curves()
    verify_part4_secp_and_p521_concrete()
    print("\nALL TRACK 32 VERIFICATIONS PASSED.")
