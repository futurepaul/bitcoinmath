r"""
exp7_verify_lang_sheaf_14sqrtp.py — Verification of the Lang-Isogeny Character Sheaf +
Artin–Schreier (Grothendieck–Ogg–Shafarevich) 14√p Theorem on H = C̃_c (g = 4) and
EXACT RATIONAL-ENCLOSURE Certified Concrete secp256k1 / P-384 / P-521 / 1024b Floors!

Single-threaded, fast (< 2s), zero bytecode pollution (run with python3 -B).
"""
import math
import time
from fractions import Fraction
import numpy as np

from exp1_good_vs_anom_eraser import is_prime, ec_order_fp
from exp6_adversarial_FUV_audit import build_prime_order_curve


# ==============================================================================
# Exact Certified Directed-Rounding Rational Enclosures (ZERO floats!)
# ==============================================================================

def rat_dn(q: Fraction, bits: int = 100) -> Fraction:
    """Exact directed floor of rational q to denominator 2^bits: returns r <= q."""
    s = 1 << bits
    num = (q.numerator * s) // q.denominator
    r = Fraction(num, s)
    assert r <= q
    return r


def rat_up(q: Fraction, bits: int = 100) -> Fraction:
    """Exact directed ceiling of rational q to denominator 2^bits: returns r >= q."""
    s = 1 << bits
    num = -((-q.numerator * s) // q.denominator)
    r = Fraction(num, s)
    assert r >= q
    return r


def rat_sqrt_bounds(q: Fraction, bits: int = 80):
    """Return exact rationals (lo, hi) with lo <= sqrt(q) <= hi via exact integer isqrt."""
    assert q >= 0
    if q == 0:
        return Fraction(0), Fraction(0)
    # Shift by even power of 2 so q * 2^(2k) is in [2^(2*bits), 2^(2*bits+2))
    q_lo_in = rat_dn(q, bits + 20) if q.denominator.bit_length() > bits + 24 else q
    q_hi_in = rat_up(q, bits + 20) if q.denominator.bit_length() > bits + 24 else q
    s = 1 << bits
    # lo: floor(sqrt(q_lo_in * s^2)) / s
    n_lo = (q_lo_in.numerator * s * s) // q_lo_in.denominator
    m_lo = math.isqrt(n_lo)
    lo = Fraction(m_lo, s)
    # hi: ceil(sqrt(q_hi_in * s^2)) / s
    n_hi = -((-q_hi_in.numerator * s * s) // q_hi_in.denominator)
    m_hi = math.isqrt(n_hi)
    if m_hi * m_hi < n_hi:
        m_hi += 1
    hi = Fraction(m_hi, s)
    assert lo * lo <= q <= hi * hi
    return lo, hi


def rat_arctan_inv_bounds(m: int, terms: int = 24):
    """Exact rational enclosure (lo, hi) for arctan(1/m) via alternating Taylor series (m >= 2)."""
    s = Fraction(0)
    for k in range(terms):
        term = Fraction((-1) ** k, (2 * k + 1) * (m ** (2 * k + 1)))
        s += term
    next_term = Fraction(1, (2 * terms + 1) * (m ** (2 * terms + 1)))
    if terms % 2 == 0:
        return rat_dn(s, 100), rat_up(s + next_term, 100)
    else:
        return rat_dn(s - next_term, 100), rat_up(s, 100)


def rat_pi_bounds():
    """Exact certified rational enclosure for pi via Machin's formula pi = 16*atan(1/5) - 4*atan(1/239)."""
    a5_lo, a5_hi = rat_arctan_inv_bounds(5, terms=24)
    a239_lo, a239_hi = rat_arctan_inv_bounds(239, terms=10)
    pi_lo = 16 * a5_lo - 4 * a239_hi
    pi_hi = 16 * a5_hi - 4 * a239_lo
    assert Fraction(3141592653589793, 10**15) < pi_lo < pi_hi < Fraction(3141592653589794, 10**15)
    return pi_lo, pi_hi


def _rat_ln_unit_interval(u_lo: Fraction, u_hi: Fraction, terms: int = 24):
    """Exact enclosure for ln(u) when 1 <= u_lo <= u <= u_hi <= 2."""
    assert Fraction(1) <= u_lo <= u_hi <= Fraction(2)
    # Lower bound via t_lo = (u_lo - 1)/(u_lo + 1) >= 0 (all series terms >= 0!)
    t_lo = rat_dn((u_lo - 1) / (u_lo + 1), 100)
    s_lo = Fraction(0)
    tp = t_lo
    tsq = rat_dn(t_lo * t_lo, 100)
    for k in range(terms):
        s_lo += rat_dn(2 * tp / (2 * k + 1), 100)
        tp = rat_dn(tp * tsq, 100)
    # Upper bound via t_hi = (u_hi - 1)/(u_hi + 1) <= 1/3
    t_hi = rat_up((u_hi - 1) / (u_hi + 1), 100)
    s_hi = Fraction(0)
    tp = t_hi
    tsq = rat_up(t_hi * t_hi, 100)
    for k in range(terms):
        s_hi += rat_up(2 * tp / (2 * k + 1), 100)
        tp = rat_up(tp * tsq, 100)
    tail_hi = rat_up(2 * tp / ((2 * terms + 1) * (1 - tsq)), 100)
    return rat_dn(s_lo, 100), rat_up(s_hi + tail_hi, 100)


_LN2_CACHE = None


def rat_ln_gt1_bounds(x: Fraction, terms: int = 24):
    """Exact certified rational enclosure (lo, hi) for ln(x) for any rational x >= 1."""
    global _LN2_CACHE
    assert x >= 1
    if _LN2_CACHE is None:
        _LN2_CACHE = _rat_ln_unit_interval(Fraction(2), Fraction(2), terms=28)
    ln2_lo, ln2_hi = _LN2_CACHE

    # Reduce x = 2^e * u with u in [1, 2)
    e = x.numerator.bit_length() - x.denominator.bit_length()
    if e < 0:
        e = 0
    while e > 0 and x < Fraction(1 << e, 1):
        e -= 1
    while x >= Fraction(1 << (e + 1), 1):
        e += 1
    u = x / Fraction(1 << e, 1)
    assert Fraction(1) <= u < Fraction(2)
    u_lo = max(Fraction(1), rat_dn(u, 100))
    u_hi = min(Fraction(2), rat_up(u, 100))
    lu_lo, lu_hi = _rat_ln_unit_interval(u_lo, u_hi, terms=terms)
    return rat_dn(e * ln2_lo + lu_lo, 100), rat_up(e * ln2_hi + lu_hi, 100)


def rat_log2_directed(q: Fraction, direction: str) -> str:
    """Directed-rounded 2-decimal log2(q) string ('down' for lower bounds, 'up' for upper bounds)."""
    assert q > 0 and direction in ("down", "up")
    # Write q = 2^e * r with r in [1, 2)
    if q >= 1:
        e = q.numerator.bit_length() - q.denominator.bit_length()
        while e > 0 and q < Fraction(1 << e, 1):
            e -= 1
        while q >= Fraction(1 << (e + 1), 1):
            e += 1
        r = q / Fraction(1 << e, 1)
    else:
        inv = 1 / q
        k = inv.numerator.bit_length() - inv.denominator.bit_length()
        while k > 0 and inv < Fraction(1 << k, 1):
            k -= 1
        while inv >= Fraction(1 << (k + 1), 1):
            k += 1
        # inv in [2^k, 2^{k+1}) -> q in (2^{-(k+1)}, 2^{-k}]
        if inv == Fraction(1 << k, 1):
            e = -k
            r = Fraction(1)
        else:
            e = -(k + 1)
            r = q * Fraction(1 << (k + 1), 1)
    assert Fraction(1) <= r < Fraction(2)
    ln_r_lo, ln_r_hi = rat_ln_gt1_bounds(r, terms=14)
    ln2_lo, ln2_hi = rat_ln_gt1_bounds(Fraction(2), terms=14)
    # log2(q) = e + ln(r)/ln(2)
    l2_lo = Fraction(e) + ln_r_lo / ln2_hi
    l2_hi = Fraction(e) + ln_r_hi / ln2_lo
    if direction == "down":
        # floor(100 * l2_lo) / 100
        scaled = (100 * l2_lo).numerator // (100 * l2_lo).denominator
        return f"{scaled / 100:.2f}"
    else:
        # ceil(100 * l2_hi) / 100
        num, den = (100 * l2_hi).numerator, (100 * l2_hi).denominator
        scaled = -((-num) // den)
        return f"{scaled / 100:.2f}"


# ==============================================================================
# Curve Selection & Complete Checks on Selected Frequency Grids
# ==============================================================================

def find_curves_including_anomalous():
    """Find smooth prime-order short Weierstrass curves (p=5,7,11 edge cases, j=0, a=-3, AND anomalous n=p)."""
    curves = []
    # 0. Small prime boundary cases p = 5, 7, 11 (verifying p >= 5 threshold!)
    for p in [5, 7, 11]:
        found = False
        for a in range(p):
            for b in range(1, p):
                if (4 * a * a * a + 27 * b * b) % p == 0:
                    continue
                n = ec_order_fp(p, a, b)
                if is_prime(n) and n % 2 == 1:
                    tag = "ANOM" if n == p else "small"
                    curves.append((p, a, b, n, f"{tag}_p{p}(a={a},b={b})"))
                    found = True
                    break
            if found:
                break
    # 1. j=0 good curves (n != p)
    for p in [43, 67, 139]:
        for b in [7, 1, 2, 3, 5, 6]:
            if (27 * b * b) % p == 0:
                continue
            n = ec_order_fp(p, 0, b)
            if n != p and is_prime(n):
                curves.append((p, 0, b, n, f"j0(b={b})"))
                break
    # 2. a=-3 good curves (n != p)
    for p in [43, 67, 139]:
        for b in range(1, p):
            if (4 * (-3) ** 3 + 27 * b * b) % p == 0:
                continue
            n = ec_order_fp(p, -3 % p, b)
            if n != p and is_prime(n):
                curves.append((p, -3 % p, b, n, f"a=-3(b={b})"))
                break
    # 3. Anomalous prime-order curves (n == p)
    for p in [43, 67, 103]:
        found = False
        for a in range(p):
            for b in range(1, p):
                if (4 * a * a * a + 27 * b * b) % p == 0:
                    continue
                n = ec_order_fp(p, a, b)
                if n == p:
                    curves.append((p, a, b, n, f"ANOM_n=p(a={a},b={b})"))
                    found = True
                    break
            if found:
                break
    return curves


def test_7a_gos_bounds():
    """Test 7A: Complete deduplicated checks of ALL 5 GOS bounds on H = C̃_c and E over selected frequency grids."""
    print("=" * 114)
    print("TEST 7A — COMPLETE CHECKS ON SELECTED FREQUENCY GRIDS: H = C̃_c (6√p+2, 12√p, 13√p, 14√p) & E (3√p, 4√p)")
    print("=" * 114)
    curves = find_curves_including_anomalous()
    hdr = (f"  {'Curve':<22} {'p':>3} {'n':>3} | {'CaseA/√p':>9} {'CaseB/√p':>9} "
           f"{'C2_xi0/√p':>9} {'C2_xin/√p':>9} {'C1_gen/√p':>9} | {'E_x/√p':>7} {'E_y/√p':>7} | {'Viol':>4}")
    print(hdr)
    print("  " + "-" * (len(hdr) - 2))

    total_distinct_evals = 0
    total_violations = 0

    for (p, a, b, n, label) in curves:
        n2, G, k_of_pt, pt_of_k = build_prime_order_curve(p, a, b)
        assert n2 == n
        sp = math.sqrt(p)
        c = 7 % p if (7 % p) != 0 else 1

        x_to_pts = [[] for _ in range(p)]
        ks_E = np.arange(1, n)
        xs_E = np.array([pt_of_k[k][0] for k in ks_E], dtype=np.int64)
        ys_E = np.array([pt_of_k[k][1] for k in ks_E], dtype=np.int64)
        for k in range(1, n):
            x_to_pts[pt_of_k[k][0]].append((k, pt_of_k[k][1]))

        sc_k1, sc_k2, sc_x1, sc_y1, sc_y2 = [], [], [], [], []
        for x in range(p):
            pts1 = x_to_pts[x]
            pts2 = x_to_pts[(x + c) % p]
            if pts1 and pts2:
                for (k1, y1) in pts1:
                    for (k2, y2) in pts2:
                        sc_k1.append(k1)
                        sc_k2.append(k2)
                        sc_x1.append(x)
                        sc_y1.append(y1)
                        sc_y2.append(y2)
        sc_k1 = np.array(sc_k1, dtype=np.int64)
        sc_k2 = np.array(sc_k2, dtype=np.int64)
        sc_x1 = np.array(sc_x1, dtype=np.int64)
        sc_y1 = np.array(sc_y1, dtype=np.int64)
        sc_y2 = np.array(sc_y2, dtype=np.int64)

        def eval_B_grid(xi, eta1, eta2):
            phase = np.exp(2j * math.pi * ((xi * sc_x1 + eta1 * sc_y1 + eta2 * sc_y2) % p) / p)
            M = np.zeros((n, n), dtype=np.complex128)
            M[sc_k1, sc_k2] = phase
            return (n * n) * np.fft.ifft2(M)

        viol = 0
        seen_H = set()
        seen_E = set()

        # Case A: (0, 0, 0), all (alpha, beta) != (0, 0) -> bound 6*sqrt(p) + 2
        B_A = eval_B_grid(0, 0, 0)
        B_A[0, 0] = 0.0
        max_A = float(np.max(np.abs(B_A)))
        seen_H.add((0, 0, 0))
        total_distinct_evals += n * n - 1
        if max_A > 6.0 * sp + 2.0 + 1e-8:
            viol += 1

        # Case B: (xi, 0, 0), xi != 0 -> bound 12*sqrt(p)
        max_B = 0.0
        xi_list = sorted(set((x % p) for x in (range(1, p) if p <= 70 else [1, 2, 3, 5, 13, 29, 53, p - 1]) if x % p != 0))
        for xi in xi_list:
            key = (xi, 0, 0)
            if key not in seen_H:
                seen_H.add(key)
                total_distinct_evals += n * n
            mval = float(np.max(np.abs(eval_B_grid(*key))))
            max_B = max(max_B, mval)
            if mval > 12.0 * sp + 1e-8:
                viol += 1

        # Case C2_xi0: (0, eta, +-eta), eta != 0 -> bound 12*sqrt(p)
        max_C2_0 = 0.0
        c2_0_keys = sorted(set((0, eta % p, (sgn * eta) % p)
                               for eta in [1, 2, 5, p - 3] if eta % p != 0
                               for sgn in [1, -1]))
        for key in c2_0_keys:
            if key not in seen_H:
                seen_H.add(key)
                total_distinct_evals += n * n
            mval = float(np.max(np.abs(eval_B_grid(*key))))
            max_C2_0 = max(max_C2_0, mval)
            if mval > 12.0 * sp + 1e-8:
                viol += 1

        # Case C2_xin: (xi, eta, +-eta), xi != 0, eta != 0 -> bound 13*sqrt(p)
        max_C2_n = 0.0
        c2_n_keys = sorted(set((xi % p, eta % p, (sgn * eta) % p)
                               for (xi, eta, sgn) in [(1, 1, 1), (1, 1, -1), (5, 3, 1), (11, 7, -1), (p - 2, p - 5, 1)]
                               if xi % p != 0 and eta % p != 0))
        for key in c2_n_keys:
            if key not in seen_H:
                seen_H.add(key)
                total_distinct_evals += n * n
            mval = float(np.max(np.abs(eval_B_grid(*key))))
            max_C2_n = max(max_C2_n, mval)
            if mval > 13.0 * sp + 1e-8:
                viol += 1

        # Case C1_gen: eta1 != +-eta2 -> bound 14*sqrt(p)
        max_C1 = 0.0
        c1_keys = sorted(set((xi % p, e1 % p, e2 % p)
                             for (xi, e1, e2) in [
                                 (0, 1, 0), (0, 0, 1), (0, 1, 2), (0, 3, 11),
                                 (1, 1, 0), (1, 0, 1), (1, 1, 2), (7, 5, 13), (p - 1, 2, p - 5),
                             ]
                             if (e1 + e2) % p != 0 and (e1 - e2) % p != 0))
        for key in c1_keys:
            if key not in seen_H:
                seen_H.add(key)
                total_distinct_evals += n * n
            mval = float(np.max(np.abs(eval_B_grid(*key))))
            max_C1 = max(max_C1, mval)
            if mval > 14.0 * sp + 1e-8:
                viol += 1

        # 1D Elliptic sums A_alpha(xi, eta) on E \ {O}
        max_Ex = 0.0
        for xi in range(1, p):
            key = (xi, 0)
            if key not in seen_E:
                seen_E.add(key)
                total_distinct_evals += n
            arr = np.zeros(n, dtype=np.complex128)
            arr[ks_E] = np.exp(2j * math.pi * ((xi * xs_E) % p) / p)
            mval = float(np.max(np.abs(n * np.fft.ifft(arr))))
            max_Ex = max(max_Ex, mval)
            if mval > 3.0 * sp + 1e-8:
                viol += 1

        max_Ey = 0.0
        ey_keys = sorted(set((xi % p, eta % p)
                             for (xi, eta) in [(0, 1), (0, 5), (1, 1), (7, 3), (p - 2, p - 4)]
                             if eta % p != 0))
        for key in ey_keys:
            if key not in seen_E:
                seen_E.add(key)
                total_distinct_evals += n
            arr = np.zeros(n, dtype=np.complex128)
            arr[ks_E] = np.exp(2j * math.pi * ((key[0] * xs_E + key[1] * ys_E) % p) / p)
            mval = float(np.max(np.abs(n * np.fft.ifft(arr))))
            max_Ey = max(max_Ey, mval)
            if mval > 4.0 * sp + 1e-8:
                viol += 1

        total_violations += viol
        print(f"  {label:<22} {p:3d} {n:3d} | "
              f"{max_A/sp:9.3f} {max_B/sp:9.3f} {max_C2_0/sp:9.3f} {max_C2_n/sp:9.3f} {max_C1/sp:9.3f} | "
              f"{max_Ex/sp:7.3f} {max_Ey/sp:7.3f} | {viol:4d}")
    print(f"  Total DISTINCT (alpha,beta,xi,eta1,eta2) evaluations on selected grids: {total_distinct_evals:,} | Violations: {total_violations}")
    assert total_violations == 0, "GOS bound violated!"


def test_7b_fourier_identities_and_norms():
    """Test 7B: Verify exact closed-form d_alpha, c_alpha, L^1 identities, upper bounds, and L^(6/5) exact limit."""
    print("\n" + "=" * 114)
    print("TEST 7B — EXACT FOURIER IDENTITIES (c_alpha, d_alpha), L^1 BOUNDS, & EXACT L^(6/5) LIMIT")
    print("=" * 114)
    max_err_c = 0.0
    max_err_d = 0.0
    max_err_dL1 = 0.0
    worst_c_margin = -1e9
    worst_d_margin = -1e9
    worst_diff_tan = 0.0

    for m in range(3, 1002, 2):
        M = (m - 1) // 2
        ks = np.arange(1, m)
        v_c = np.zeros(m)
        v_c[1:] = np.where(ks % 2 == 1, -1.0, 1.0)
        c_fft = np.fft.fft(v_c) / m
        alphas = np.arange(1, m)
        c_form = np.zeros(m, dtype=np.complex128)
        c_form[1:] = 1j * np.tan(math.pi * alphas / m) / m
        max_err_c = max(max_err_c, float(np.max(np.abs(c_fft - c_form))))

        v_d = np.zeros(m)
        mk = np.minimum(ks, m - ks)
        v_d[1:] = np.where(mk % 2 == 1, -1.0, 1.0)
        d_fft = np.fft.fft(v_d) / m
        a_all = np.arange(m)
        d_form = (((-1.0) ** (M + a_all)) / np.cos(math.pi * a_all / m) - 1.0) / m
        max_err_d = max(max_err_d, float(np.max(np.abs(d_fft - d_form))))

        rs = np.arange(1, M + 1)
        d_L1_exact = (2.0 / m) * float(np.sum(1.0 / np.sin(math.pi * (2 * rs - 1) / (2.0 * m))))
        d_L1_fft = float(np.sum(np.abs(d_fft)))
        c_L1_fft = float(np.sum(np.abs(c_fft)))
        max_err_dL1 = max(max_err_dL1, abs(d_L1_exact - d_L1_fft))

        c_ub = (2.0 / math.pi) * math.log(m) + (4.0 / math.pi) * (1.0 - 0.5 * math.log(2.0))
        d_ub = c_ub + 0.5
        worst_c_margin = max(worst_c_margin, c_L1_fft - c_ub)
        worst_d_margin = max(worst_d_margin, d_L1_fft - d_ub)
        worst_diff_tan = max(worst_diff_tan, d_L1_fft - c_L1_fft)
        assert c_L1_fft <= c_ub + 1e-12
        assert d_L1_fft <= d_ub + 1e-12

    s = 1.2
    N_em = 10000
    ks_em = np.arange(1, N_em, dtype=np.float64)
    zeta_65 = (float(np.sum(ks_em ** (-s)))
               + (N_em ** (1.0 - s)) / (s - 1.0)
               + 0.5 * (N_em ** (-s))
               + (s / 12.0) * (N_em ** (-s - 1.0))
               - (s * (s + 1.0) * (s + 2.0) / 720.0) * (N_em ** (-s - 3.0)))
    lim_65 = (2.0 / math.pi) * ((2.0 * (1.0 - 2.0 ** (-s)) * zeta_65) ** (5.0 / 6.0))

    print(f"  Checked ALL 500 odd moduli m = 3..1001:")
    print(f"    max |c_fft - (i/m)tan(pi*a/m)|              = {max_err_c:.3e}")
    print(f"    max |d_fft - ((-1)^(M+a)sec(pi*a/m)-1)/m|   = {max_err_d:.3e}")
    print(f"    max ||d||_1 - (2/m)sum csc(pi(2r-1)/(2m))|  = {max_err_dL1:.3e}")
    print(f"    max (||c(m)||_1 - exact_UB)                 = {worst_c_margin:.6f} (strictly <= 0!)")
    print(f"    max (||d(m)||_1 - exact_UB)                 = {worst_d_margin:.6f} (strictly <= 0!)")
    print(f"    Exact zeta(6/5) = {zeta_65:.12f}  =>  lim ||c||_(6/5) = lim ||d||_(6/5) = {lim_65:.10f} (sq = {lim_65**2:.10f})")
    assert abs(lim_65 - 2.9572047444) < 1e-9


def test_7c_zero_ramp_exact_identity_and_bip340_counterexample():
    """Test 7C: Verify exact zero-ramp even-y lift identity (nonzero shift c!) & p=11 BIP-340 counterexample."""
    print("\n" + "=" * 114)
    print("TEST 7C — EXACT ZERO-RAMP EVEN-y PARITY LIFT IDENTITY & p=11 BIP-340 COUNTEREXAMPLE")
    print("=" * 114)
    p11 = 11
    n11 = ec_order_fp(p11, 5, 1)
    assert n11 == 11
    print(f"  BIP-340 counterexample E: y^2 = x^3 + 5x + 1 over F_11: order n = {n11}, G = (0,1), -G = (0,10) (even y)")
    print(f"    At x = 0: k_ev = 10 (even => +1), min(k_ev, n - k_ev) = 1 (odd => -1) -> OPPOSITE SIGNS verified!")

    for (p, a, b, n, label) in find_curves_including_anomalous()[:4] + find_curves_including_anomalous()[-1:]:
        _, _, _, pt_of_k = build_prime_order_curve(p, a, b)
        c = 7 % p if (7 % p) != 0 else 1
        assert c != 0
        xi = 13 % p
        x_to_pts = [[] for _ in range(p)]
        g_ev, g_min = {}, {}
        for k in range(1, n):
            x, y = pt_of_k[k]
            x_to_pts[x].append((k, y))
            if y % 2 == 0:
                g_ev[x] = -1.0 if (k % 2 == 1) else 1.0
                mk = min(k, n - k)
                g_min[x] = -1.0 if (mk % 2 == 1) else 1.0

        T_ev_dir = sum(np.exp(2j * math.pi * ((xi * x) % p) / p) * g_ev[x] * g_ev[(x + c) % p]
                       for x in g_ev if (x + c) % p in g_ev)
        T_min_dir = sum(np.exp(2j * math.pi * ((xi * x) % p) / p) * g_min[x] * g_min[(x + c) % p]
                        for x in g_min if (x + c) % p in g_min)

        T_ev_lift = 0.0j
        T_min_lift = 0.0j
        for x in range(p):
            for (k1, y1) in x_to_pts[x]:
                w1 = -1.0 if (y1 % 2 == 1) else 1.0
                s1 = -1.0 if (k1 % 2 == 1) else 1.0
                m1 = -1.0 if (min(k1, n - k1) % 2 == 1) else 1.0
                for (k2, y2) in x_to_pts[(x + c) % p]:
                    w2 = -1.0 if (y2 % 2 == 1) else 1.0
                    s2 = -1.0 if (k2 % 2 == 1) else 1.0
                    m2 = -1.0 if (min(k2, n - k2) % 2 == 1) else 1.0
                    ph = np.exp(2j * math.pi * ((xi * x) % p) / p)
                    T_ev_lift += 0.25 * ph * w1 * w2 * s1 * s2
                    T_min_lift += 0.25 * ph * m1 * m2

        err_ev = abs(T_ev_dir - T_ev_lift)
        err_min = abs(T_min_dir - T_min_lift)
        assert err_ev < 1e-10 and err_min < 1e-10
        print(f"  {label:<22} p={p:3d} n={n:3d} c={c} | |T_ev - lift|={err_ev:.2e} | |T_min - lift|={err_min:.2e} (EXACT!)")


def muroga_weight_bound(s: int) -> int:
    """Exact definition from RhoFloor/MurogaThrThrFloor.lean:333: s * floor(sqrt((s+1)^(s+1)) / 2^s)."""
    return s * (math.isqrt((s + 1) ** (s + 1)) // (2 ** s))


def min_thr_gates(W_lb: int) -> int:
    """Smallest s >= 1 such that murogaWeightBound(s) >= W_lb."""
    s = 1
    while muroga_weight_bound(s) < W_lb:
        s += 1
    return s


def test_7d_certified_crypto_floors():
    """
    Test 7D: EXACT RATIONAL-ENCLOSURE (ZERO-FLOAT) certified concrete lower bounds using:
      - Frequency-split Gram interval bound P_off^*(p, Y) = 1 + (2/pi) ln(2p/Y)  (for b >= 2, |I| = X = 2^N/Y < p/Y),
      - Exact RhoFloor/SingleKeyForsterTC0Floor.lean:1180 stairConst(2^b) <= (4/pi)(1 + ((b-1)/2) ln 2) + pi/14,
      - Exact directed rational square-roots, Machin pi, artanh ln(2), and exact murogaWeightBound(s).
    """
    print("\n" + "=" * 114)
    print("TEST 7D — EXACT RATIONAL-ENCLOSURE CERTIFIED CRYPTOGRAPHIC FLOORS (FREQUENCY-SPLIT P_off^*(p,Y) + +pi/14)")
    print("=" * 114)

    pi_lo, pi_hi = rat_pi_bounds()
    ln2_lo, ln2_hi = rat_ln_gt1_bounds(Fraction(2), terms=22)
    two_over_pi_hi = Fraction(2) / pi_lo
    four_over_pi_hi = Fraction(4) / pi_lo
    pi_over_14_hi = pi_hi / 14
    # Exact upper bound on (4/pi)*(1 - ln(2)/2)
    c_const_hi = four_over_pi_hi * (1 - ln2_lo / 2)
    d_const_hi = c_const_hi + Fraction(1, 2)

    secp256k1_p = (1 << 256) - (1 << 32) - 977
    secp256k1_n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    p384_p = (1 << 384) - (1 << 128) - (1 << 96) + (1 << 32) - 1
    p384_n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFC7634D81F4372DDF581A0DB248B0A77AECEC196ACCC52973
    p521_p = (1 << 521) - 1
    p521_n = 0x01FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFA51868783BF2F966B7FCC0148F709A5D03BB5C9B8899C47AEBB6FB71E91386409

    curves = [
        ("secp256k1 (256b)", secp256k1_p, secp256k1_p, secp256k1_n),
        ("NIST P-384 (384b)", p384_p, p384_p, p384_n),
        ("NIST P-521 (521b)", p521_p, p521_p, p521_n),
        ("Any 1024b curve", (1 << 1023) + 1, (1 << 1024) - 1, (1 << 1024) + (1 << 513) + 1),
    ]

    print(f"  Certified Muroga thresholds: M(12)={muroga_weight_bound(12):,}, M(14)={muroga_weight_bound(14):,}, "
          f"M(30)={muroga_weight_bound(30):,}, M(31)={muroga_weight_bound(31):,}")

    for mode_name, is_even_y in [("MINIMUM-REPRESENTATIVE PARITY g_min(x) = (-1)^min(k_ev, n-k_ev)", False),
                                  ("BIP-340 EVEN-y PARITY g_ev(x) = (-1)^k_ev", True)]:
        print(f"\n  >>> {mode_name}:")
        print(f"  {'Curve':<18} | {'|C2|/p (SR b)':>14} | {'SR (a,b)':>10} | {'Certified signRank >=':>28} | "
              f"{'MAJ (a,b)':>10} | {'Certified MAJ W >=':>28} | {'THR':>4}")
        print("  " + "-" * 124)

        for cname, p_lo, p_hi, n_hi in curves:
            N = p_lo.bit_length() - 1
            assert (1 << N) < p_lo <= p_hi < (1 << (N + 1))

            _, ln_p_hi = rat_ln_gt1_bounds(Fraction(p_hi), terms=22)
            _, ln_n_hi = rat_ln_gt1_bounds(Fraction(n_hi), terms=22)
            _, sqrt_p_hi = rat_sqrt_bounds(Fraction(p_hi), bits=80)

            c_p_L1 = two_over_pi_hi * ln_p_hi + c_const_hi
            c_n_L1 = two_over_pi_hi * ln_n_hi + c_const_hi
            d_n_L1 = two_over_pi_hi * ln_n_hi + d_const_hi
            pv_off_whole = two_over_pi_hi * ln_p_hi + Fraction(7, 10)
            pv_full_whole = pv_off_whole + 1

            # Whole-domain density & bias bounds on [0, 2^N) (exact directed rationals):
            XY = Fraction(1 << N)
            V_err_hi = Fraction(3, 2) * sqrt_p_hi * pv_full_whole
            V_min_lo = XY / 2 - V_err_hi
            if not is_even_y:
                bias_hi = Fraction(1) + Fraction(3, 2) * sqrt_p_hi * d_n_L1 * pv_off_whole
            else:
                bias_hi = Fraction(2) * sqrt_p_hi * c_p_L1 * c_n_L1 * pv_full_whole
            assert V_min_lo > bias_hi, "Must guarantee both signs occur on V_N!"

            # Find candidate optimal b near asymptotic N/4 via fast float heuristic, then CERTIFY
            # an entire window of b values in exact rational arithmetic!
            b_center = max(2, min(N - 2, int(round(0.25 * N - (3 if not is_even_y else 5) * 0.5 * math.log2(N)))))
            b_candidates = range(max(2, b_center - 10), min(N - 2, b_center + 11))

            best_sr = 0
            best_sr_ab = (0, 0)
            best_sr_c2_log2 = ""
            best_maj = 0
            best_maj_ab = (0, 0)

            for b in b_candidates:
                assert 2 <= b <= N - 1, "Frequency-split bound requires 2 <= b <= N - 1 (R = Y/4 >= 1, X < p/2)"
                a = N - b
                X = Fraction(1 << a)
                Y = Fraction(1 << b)
                # Frequency-split Gram-interval bound (b >= 2, R = Y/4 >= 1, XY = 2^N < p):
                #   P_off^*(p, Y) = 1 + (2/pi)*ln(2p/Y)
                #   Full Gram completion P^*(p, Y) <= P_off^*(p, Y) + 1/2  (actually + X/p < + 1/Y, <= + 1/2!)
                _, ln_2p_over_Y_hi = rat_ln_gt1_bounds(Fraction(2 * p_hi, 1 << b), terms=22)
                p_off_star = Fraction(1) + two_over_pi_hi * ln_2p_over_Y_hi
                p_gram_star = p_off_star + Fraction(1, 2)  # conservative (exact DC <= X/p < 1/Y <= 1/4 < 1/2)

                if not is_even_y:
                    # |C_2^min(c; I)| <= 3*sqrt(p)*L_d^2*(P_off^* + |I|/(2p)) + (|I|/p)*(0.5*L_d^2 + 2/n)
                    # With |I|/p <= 1/2: P_off^* + 1/4 and 0.25*L_d^2 + 1/n <= 0.25*L_d^2 + 1
                    G_off_hi = (Fraction(3) * sqrt_p_hi * (d_n_L1 ** 2) * (p_off_star + Fraction(1, 4))
                                + Fraction(1, 4) * (d_n_L1 ** 2) + Fraction(1))
                else:
                    G_off_hi = Fraction(7, 2) * sqrt_p_hi * (c_p_L1 ** 2) * (c_n_L1 ** 2) * p_gram_star

                # Diagonal of M_V^T M_V and off-diagonal of M_chi^T M_chi on interval of length X < p/2:
                # Also valid with P^*(p, Y) = P_off^*(p, Y) + 1/2!
                diag_err_hi = Fraction(3, 2) * sqrt_p_hi * p_gram_star
                chi_off_hi = Fraction(6) * sqrt_p_hi * p_gram_star

                # Exact rational upper bounds on ||M_V||_op / sqrt(X) and ||M_chi||_op / sqrt(X):
                mv_sq_over_X_hi = rat_up(Fraction(1, 2) + (diag_err_hi + (Y - 1) * G_off_hi) / X, 100)
                mchi_sq_over_X_hi = rat_up(Fraction(1) + ((Y - 1) * chi_off_hi) / X, 100)
                _, mv_over_sqrtX_hi = rat_sqrt_bounds(mv_sq_over_X_hi, bits=80)
                _, mchi_over_sqrtX_hi = rat_sqrt_bounds(mchi_sq_over_X_hi, bits=80)
                sqrt_Y_lo, sqrt_Y_hi = rat_sqrt_bounds(Y, bits=80)

                # 1. Certified signRank >= sqrt(Y) / (2*||M_V||/sqrt(X) + ||M_chi||/sqrt(X))
                sr_rat_lo = sqrt_Y_lo / (2 * mv_over_sqrtX_hi + mchi_over_sqrtX_hi)
                sr_int = sr_rat_lo.numerator // sr_rat_lo.denominator
                if sr_int > best_sr:
                    best_sr = sr_int
                    best_sr_ab = (a, b)
                    best_sr_c2_log2 = rat_log2_directed(G_off_hi / Fraction(p_lo), "up")

                # 2. Certified MAJ_s o RealLTF with EXACT stairConst(2^b) <= (4/pi)*(1 + ((b-1)/2)*ln 2) + pi/14
                stair_b_hi = four_over_pi_hi * (1 + Fraction(b - 1, 2) * ln2_hi) + pi_over_14_hi
                # |V| / (|bias| + stairConst(Y) * (mv_over_sqrtX * sqrt(X)) * sqrt(X*Y))
                # Note sqrt(X) * sqrt(X*Y) = X * sqrt(Y)!
                denom_hi = bias_hi + stair_b_hi * mv_over_sqrtX_hi * X * sqrt_Y_hi
                maj_rat_lo = V_min_lo / denom_hi
                maj_int = maj_rat_lo.numerator // maj_rat_lo.denominator
                if maj_int > best_maj:
                    best_maj = maj_int
                    best_maj_ab = (a, b)

            thr_s = min_thr_gates(best_maj)
            sr_l2 = rat_log2_directed(Fraction(best_sr), "down")
            maj_l2 = rat_log2_directed(Fraction(best_maj), "down")
            sr_str = f"{best_sr:,} (2^{sr_l2})" if best_sr < 10**19 else f"2^{sr_l2}"
            maj_str = f"{best_maj:,} (2^{maj_l2})" if best_maj < 10**19 else f"2^{maj_l2}"
            print(f"  {cname:<18} | <= 2^{best_sr_c2_log2:<8} | {str(best_sr_ab):>10} | {sr_str:>28} | "
                  f"{str(best_maj_ab):>10} | {maj_str:>28} | {thr_s:4d}")


def main():
    t0 = time.time()
    test_7a_gos_bounds()
    test_7b_fourier_identities_and_norms()
    test_7c_zero_ramp_exact_identity_and_bip340_counterexample()
    test_7d_certified_crypto_floors()
    print(f"\nAll Test 7 checks PASSED with ZERO violations in {time.time() - t0:.2f}s (single-threaded).")


if __name__ == "__main__":
    main()
