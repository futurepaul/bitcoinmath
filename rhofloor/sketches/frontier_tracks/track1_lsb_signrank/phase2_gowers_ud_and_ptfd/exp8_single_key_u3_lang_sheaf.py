r"""
exp8_single_key_u3_lang_sheaf.py — Phase 2 Verification Suite:
Single-Key Gowers U^d Uniformity & d-Way Box Norm via Multi-Shift Lang Character Sheaves
on H_S : y_i^2 = f(x + s_i) (g(H_S) = 1 + 3(m-1)2^{m-2}, r = 2^{m-1}).

Tests:
  8A: Complete 4D-FFT checks on selected twists for small curves (reporting exact 1,542,260
      nonempty-curve modes separately from empty (13,7)/(19,13) cases), ALL 4,156 distinct
      H_{a,b} Hasse–Weil counts on p = 29, 43, 67, AND a NON-VACUOUS large-prime test on
      p = 65537, E : y^2 = x^3 - 3x + 4, n = 65851, G = (0, 2) (~66,000 affine points,
      including full principal-part cancellation twist eta = (1, -1, -1, 1), xi = 0!).
  8B: Exact single-key Gowers ||g_min||_{U^3} and ||g_ev||_{U^3} on F_p (with fixed
      distinct-shift mask excluding b = 0, a, -a mod p!).
  8C: EXACT DIRECTED-ROUNDING RATIONAL-ENCLOSURE (fractions.Fraction, zero floats!)
      certified single-key 3-way (PTF_2 / 3-NOF) & 4-way (PTF_3 / 4-NOF) tables across
      256b, 384b, 521b, 768b, 1024b, 1536b, 2048b, 4096b — including exact density rho_N,
      majority bias delta, frequency-split P_off^*(p, Y^{d-1}), ceiling integer floors,
      downward-rounded lower-bound exponents, upward-rounded upper-bound exponents,
      and exact RealPTF_2 crossover bit-lengths!

Single-threaded, lightweight (< 3s), run with python3 -B.
"""
import math
import sys
import time
from fractions import Fraction
import numpy as np

sys.path.insert(0, "/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track1_lsb_signrank")
from exp1_good_vs_anom_eraser import is_prime, ec_order_fp, ec_add_mod
from exp6_adversarial_FUV_audit import build_prime_order_curve


# ==============================================================================
# Exact Certified Directed-Rounding Rational Enclosures (ZERO floats!)
# ==============================================================================

def rat_dn(q: Fraction, bits: int = 100) -> Fraction:
    s = 1 << bits
    r = Fraction((q.numerator * s) // q.denominator, s)
    assert r <= q
    return r


def rat_up(q: Fraction, bits: int = 100) -> Fraction:
    s = 1 << bits
    r = Fraction(-((-q.numerator * s) // q.denominator), s)
    assert r >= q
    return r


def _pow2_frac(k: int) -> Fraction:
    return Fraction(1 << k, 1) if k >= 0 else Fraction(1, 1 << (-k))


def rat_up_rel(q: Fraction, sig_bits: int = 100) -> Fraction:
    """Exact directed ceiling of positive rational q with sig_bits of RELATIVE precision (works at 2^{-1000}!)."""
    assert q > 0
    # q in [2^e, 2^{e+1}) -> round up to grid 2^{e - sig_bits}
    e = q.numerator.bit_length() - q.denominator.bit_length()
    while q < _pow2_frac(e):
        e -= 1
    while q >= _pow2_frac(e + 1):
        e += 1
    shift = sig_bits - e  # grid spacing = 2^{-shift}
    if shift >= 0:
        s = 1 << shift
        r = Fraction(-((-q.numerator * s) // q.denominator), s)
    else:
        s = 1 << (-shift)
        r = Fraction(-((-q.numerator) // (q.denominator * s)) * s, 1)
    assert r >= q
    return r


def rat_sqrt_bounds(q: Fraction, bits: int = 80):
    """Exact relative-precision rational enclosure lo <= sqrt(q) <= hi for ANY positive rational q."""
    assert q >= 0
    if q == 0:
        return Fraction(0), Fraction(0)
    # Shift q by an even power 2^(2k) so q_scaled in [1, 4)!
    e = q.numerator.bit_length() - q.denominator.bit_length()
    k = -(e // 2)  # so 2k + e in {0, 1}
    if k >= 0:
        qs = q * Fraction(1 << (2 * k), 1)
    else:
        qs = q / Fraction(1 << (-2 * k), 1)
    while qs < 1:
        qs *= 4
        k += 1
    while qs >= 4:
        qs /= 4
        k -= 1
    assert Fraction(1) <= qs < Fraction(4)
    # Now qs is O(1), so fixed denominator 2^bits gives full bits of relative precision!
    qs_lo = rat_dn(qs, bits + 20) if qs.denominator.bit_length() > bits + 24 else qs
    qs_hi = rat_up(qs, bits + 20) if qs.denominator.bit_length() > bits + 24 else qs
    s = 1 << bits
    n_lo = (qs_lo.numerator * s * s) // qs_lo.denominator
    m_lo = math.isqrt(n_lo)
    lo_s = Fraction(m_lo, s)
    n_hi = -((-qs_hi.numerator * s * s) // qs_hi.denominator)
    m_hi = math.isqrt(n_hi)
    if m_hi * m_hi < n_hi:
        m_hi += 1
    hi_s = Fraction(m_hi, s)
    # Undo shift by 2^k
    if k >= 0:
        lo, hi = lo_s / Fraction(1 << k, 1), hi_s / Fraction(1 << k, 1)
    else:
        lo, hi = lo_s * Fraction(1 << (-k), 1), hi_s * Fraction(1 << (-k), 1)
    assert lo * lo <= q <= hi * hi
    return lo, hi


def rat_pow2root_hi(q: Fraction, steps: int, bits: int = 80) -> Fraction:
    """Exact certified rational upper bound on q^(1 / 2^steps)."""
    cur = q
    for _ in range(steps):
        _, cur = rat_sqrt_bounds(cur, bits=bits)
    return cur


def rat_arctan_inv_bounds(m: int, terms: int = 24):
    s = Fraction(0)
    for k in range(terms):
        s += Fraction((-1) ** k, (2 * k + 1) * (m ** (2 * k + 1)))
    nxt = Fraction(1, (2 * terms + 1) * (m ** (2 * terms + 1)))
    if terms % 2 == 0:
        return rat_dn(s, 100), rat_up(s + nxt, 100)
    return rat_dn(s - nxt, 100), rat_up(s, 100)


def rat_pi_bounds():
    a5_lo, a5_hi = rat_arctan_inv_bounds(5, terms=24)
    a239_lo, a239_hi = rat_arctan_inv_bounds(239, terms=10)
    pi_lo = 16 * a5_lo - 4 * a239_hi
    pi_hi = 16 * a5_hi - 4 * a239_lo
    assert Fraction(3141592653589793, 10**15) < pi_lo < pi_hi < Fraction(3141592653589794, 10**15)
    return pi_lo, pi_hi


def _rat_ln_unit(u_lo: Fraction, u_hi: Fraction, terms: int = 24):
    assert Fraction(1) <= u_lo <= u_hi <= Fraction(2)
    t_lo = rat_dn((u_lo - 1) / (u_lo + 1), 100)
    s_lo, tp, tsq = Fraction(0), t_lo, rat_dn(t_lo * t_lo, 100)
    for k in range(terms):
        s_lo += rat_dn(2 * tp / (2 * k + 1), 100)
        tp = rat_dn(tp * tsq, 100)
    t_hi = rat_up((u_hi - 1) / (u_hi + 1), 100)
    s_hi, tp, tsq = Fraction(0), t_hi, rat_up(t_hi * t_hi, 100)
    for k in range(terms):
        s_hi += rat_up(2 * tp / (2 * k + 1), 100)
        tp = rat_up(tp * tsq, 100)
    tail_hi = rat_up(2 * tp / ((2 * terms + 1) * (1 - tsq)), 100)
    return rat_dn(s_lo, 100), rat_up(s_hi + tail_hi, 100)


_LN2_CACHE = None


def rat_ln_gt1_bounds(x: Fraction, terms: int = 24):
    global _LN2_CACHE
    assert x >= 1
    if _LN2_CACHE is None:
        _LN2_CACHE = _rat_ln_unit(Fraction(2), Fraction(2), terms=28)
    ln2_lo, ln2_hi = _LN2_CACHE
    e = max(0, x.numerator.bit_length() - x.denominator.bit_length())
    while e > 0 and x < Fraction(1 << e, 1):
        e -= 1
    while x >= Fraction(1 << (e + 1), 1):
        e += 1
    u = x / Fraction(1 << e, 1)
    u_lo = max(Fraction(1), rat_dn(u, 100))
    u_hi = min(Fraction(2), rat_up(u, 100))
    lu_lo, lu_hi = _rat_ln_unit(u_lo, u_hi, terms=terms)
    return rat_dn(e * ln2_lo + lu_lo, 100), rat_up(e * ln2_hi + lu_hi, 100)


def rat_log2_directed(q: Fraction, direction: str) -> str:
    assert q > 0 and direction in ("down", "up")
    if q >= 1:
        e = max(0, q.numerator.bit_length() - q.denominator.bit_length())
        while e > 0 and q < Fraction(1 << e, 1):
            e -= 1
        while q >= Fraction(1 << (e + 1), 1):
            e += 1
        r = q / Fraction(1 << e, 1)
    else:
        inv = 1 / q
        k = max(0, inv.numerator.bit_length() - inv.denominator.bit_length())
        while k > 0 and inv < Fraction(1 << k, 1):
            k -= 1
        while inv >= Fraction(1 << (k + 1), 1):
            k += 1
        if inv == Fraction(1 << k, 1):
            e, r = -k, Fraction(1)
        else:
            e, r = -(k + 1), q * Fraction(1 << (k + 1), 1)
    ln_r_lo, ln_r_hi = rat_ln_gt1_bounds(r, terms=16)
    ln2_lo, ln2_hi = rat_ln_gt1_bounds(Fraction(2), terms=16)
    l2_lo = Fraction(e) + ln_r_lo / ln2_hi
    l2_hi = Fraction(e) + ln_r_hi / ln2_lo
    if direction == "down":
        sc = (100 * l2_lo).numerator // (100 * l2_lo).denominator
        return f"{sc / 100:.2f}"
    num, den = (100 * l2_hi).numerator, (100 * l2_hi).denominator
    sc = -((-num) // den)
    return f"{sc / 100:.2f}"


def rat_ceil_int(q: Fraction) -> int:
    return -((-q.numerator) // q.denominator)


def min_pow2_ge(q: Fraction) -> int:
    """Smallest integer c >= 0 with 2^c >= q."""
    if q <= 1:
        return 0
    c = max(0, q.numerator.bit_length() - q.denominator.bit_length())
    while c > 0 and Fraction(1 << (c - 1)) >= q:
        c -= 1
    while Fraction(1 << c) < q:
        c += 1
    assert Fraction(1 << c) >= q and (c == 0 or Fraction(1 << (c - 1)) < q)
    return c


# ==============================================================================
# Curve Selection & Test 8A (Small 4D-FFT + Hasse-Weil + Non-Vacuous p=65537!)
# ==============================================================================

def find_phase2_curves(primes):
    curves = []
    for p in primes:
        found = None
        for b in [7, 1, 2, 3, 5, 6]:
            if (27 * b * b) % p == 0:
                continue
            n = ec_order_fp(p, 0, b)
            if is_prime(n) and n % 2 == 1:
                tag = "ANOM_j0" if n == p else f"j0(b={b})"
                found = (p, 0, b, n, tag)
                break
        if found is None:
            for a in range(p):
                for b in range(1, p):
                    if (4 * a * a * a + 27 * b * b) % p == 0:
                        continue
                    n = ec_order_fp(p, a, b)
                    if is_prime(n) and n % 2 == 1:
                        tag = f"ANOM(a={a},b={b})" if n == p else f"sw(a={a},b={b})"
                        found = (p, a, b, n, tag)
                        break
                if found is not None:
                    break
        assert found is not None
        curves.append(found)
        if p in [11, 19, 43] and found[3] != p:
            for a in range(p):
                for b in range(1, p):
                    if (4 * a * a * a + 27 * b * b) % p == 0:
                        continue
                    if ec_order_fp(p, a, b) == p:
                        curves.append((p, a, b, p, f"ANOM_n=p(a={a},b={b})"))
                        break
                else:
                    continue
                break
    return curves


def test_8a_4shift_curve_gos():
    """Test 8A: 4D-FFT checks on small curves + Hasse-Weil on p=29,43,67 + NON-VACUOUS p=65537 check!"""
    print("=" * 116)
    print("TEST 8A — 4D-FFT CHECKS ON H_{a,b} (m=4, g=37) + HASSE–WEIL + NON-VACUOUS p = 65537 (a=-3, b=4, n=65851)")
    print("=" * 116)
    curves = find_phase2_curves([7, 11, 13, 17, 19])
    hdr = (f"  {'Curve':<22} {'p':>3} {'n':>3} | {'#Aff':>4} {'#H_ab':>5} {'|dev|/√p':>8} | "
           f"{'CaseA/√p':>9} {'CaseB/√p':>9} {'CaseC/√p':>9} | {'Modes':>10} {'Viol':>4}")
    print(hdr)
    print("  " + "-" * (len(hdr) - 2))

    nonempty_modes = 0
    total_modes = 0
    total_viol = 0

    for (p, a_c, b_c, n, label) in curves:
        _, _, _, pt_of_k = build_prime_order_curve(p, a_c, b_c)
        sp = math.sqrt(p)
        x_to_pts = [[] for _ in range(p)]
        for k in range(1, n):
            x_to_pts[pt_of_k[k][0]].append((k, pt_of_k[k][1]))

        best_pts = []
        for h1 in range(1, p):
            for h2 in range(h1 + 1, p):
                if (h1 + h2) % p == 0:
                    continue
                sh = [0, h1, h2, (h1 + h2) % p]
                cur = []
                for x in range(p):
                    lists = [x_to_pts[(x + s) % p] for s in sh]
                    if all(lists):
                        for (k1, y1) in lists[0]:
                            for (k2, y2) in lists[1]:
                                for (k3, y3) in lists[2]:
                                    for (k4, y4) in lists[3]:
                                        cur.append((x, k1, k2, k3, k4, y1, y2, y3, y4))
                if len(cur) > len(best_pts):
                    best_pts = cur
        pts = best_pts
        proj_cnt = len(pts) + 8
        hw_dev = abs(proj_cnt - (p + 1)) / sp

        def eval_4d_grid(xi, e1, e2, e3, e4):
            M = np.zeros((n, n, n, n), dtype=np.complex128)
            for (x, k1, k2, k3, k4, y1, y2, y3, y4) in pts:
                ang = (xi * x + e1 * y1 + e2 * y2 + e3 * y3 + e4 * y4) % p
                M[k1, k2, k3, k4] += np.exp(2j * math.pi * ang / p)
            return (n ** 4) * np.fft.ifftn(M)

        viol = 0
        modes_here = 0

        B_A = eval_4d_grid(0, 0, 0, 0, 0)
        B_A[0, 0, 0, 0] = 0.0
        max_A = float(np.max(np.abs(B_A)))
        modes_here += n ** 4 - 1
        if max_A > 72.0 * sp + 8.0 + 1e-7:
            viol += 1

        max_B = 0.0
        for xi in [1, 3 % p or 1]:
            mval = float(np.max(np.abs(eval_4d_grid(xi, 0, 0, 0, 0))))
            modes_here += n ** 4
            max_B = max(max_B, mval)
            if mval > 96.0 * sp + 1e-7:
                viol += 1

        max_C = 0.0
        for (xi, e1, e2, e3, e4) in [
            (0, 1, 1, 1, 1),
            (0, 1, p - 1, p - 1, 1),  # full principal-part cancellation at all-+ infinity!
            (1, 1, 2 % p, 3 % p, 4 % p),
        ]:
            mval = float(np.max(np.abs(eval_4d_grid(xi, e1, e2, e3, e4))))
            modes_here += n ** 4
            max_C = max(max_C, mval)
            if mval > 104.0 * sp + 1e-7:
                viol += 1

        if hw_dev > 74.0 + 1e-7:
            viol += 1

        total_modes += modes_here
        if len(pts) > 0:
            nonempty_modes += modes_here
        total_viol += viol
        print(f"  {label:<22} {p:3d} {n:3d} | {len(pts):4d} {proj_cnt:5d} {hw_dev:8.3f} | "
              f"{max_A/sp:9.3f} {max_B/sp:9.3f} {max_C/sp:9.3f} | {modes_here:10,d} {viol:4d}")

    print(f"  Small-curve 4D-FFT modes: {nonempty_modes:,} on NONEMPTY H_{{a,b}} ({total_modes:,} incl. empty (13,7)/(19,13)) | Viol: {total_viol}")
    assert nonempty_modes == 1_542_260 and total_viol == 0

    # Hasse-Weil check across ALL distinct H_{a,b} on p = 29, 43, 67
    print("\n  Hasse-Weil check on ALL distinct-shift curves H_{a,b} (g=37 => bound 74√p) for p = 29, 43, 67:")
    for (p, a_c, b_c, n, label) in find_phase2_curves([29, 43, 67]):
        _, _, _, pt_of_k = build_prime_order_curve(p, a_c, b_c)
        valid_x = np.zeros(p, dtype=np.int64)
        for k in range(1, n):
            valid_x[pt_of_k[k][0]] = 1
        max_hw = 0.0
        n_curves = 0
        for h1 in range(1, p):
            v1 = valid_x * np.roll(valid_x, -h1)
            for h2 in range(h1 + 1, p):
                if (h1 + h2) % p == 0:
                    continue
                cnt_x = int(np.sum(v1 * np.roll(v1, -h2)))
                dev = abs((16 * cnt_x + 8) - (p + 1)) / math.sqrt(p)
                max_hw = max(max_hw, dev)
                n_curves += 1
        assert max_hw <= 74.0 + 1e-8
        print(f"    {label:<22} p={p:3d} n={n:3d}: ALL {n_curves:4d} distinct H_{{a,b}} | max |#H-(p+1)|/√p = {max_hw:6.3f} (<= 74, 0 viol!)")

    # NON-VACUOUS large-prime test: p = 65537, E : y^2 = x^3 - 3x + 4, n = 65851, G = (0, 2)!
    p_big, a_big, b_big, n_big = 65537, (-3) % 65537, 4, 65851
    G_big = (0, 2)
    assert is_prime(p_big) and is_prime(n_big)
    assert (G_big[1] * G_big[1] - (G_big[0] ** 3 + a_big * G_big[0] + b_big)) % p_big == 0
    # Compute discrete logs for all points by walking k*G_big for k=1..n_big-1 (fast: ~0.07s!)
    # Store for each x in [0, p_big): y_even (smallest y) and k_even!
    y_ev_arr = np.full(p_big, -1, dtype=np.int64)
    k_ev_arr = np.full(p_big, -1, dtype=np.int64)
    cur = G_big
    for k in range(1, n_big):
        x, y = cur
        if (y & 1) == 0:
            y_ev_arr[x] = y
            k_ev_arr[x] = k
        cur = ec_add_mod(cur, G_big, a_big, p_big)
    assert cur is None, "G=(0,2) must have exact order n=65851!"
    valid_big = (y_ev_arr >= 0)

    # Test 3 distinct shift configurations (h1, h2) with ~66,000 affine points each (trivially ~258*sqrt(p) >> 104*sqrt(p)!)
    rng = np.random.default_rng(20261213)
    alpha_pool = [(1, 0, 0, 0), (1, 1, 0, 0), (1, 1, 1, 1), (1, n_big - 1, n_big - 1, 1),
                  (12345, 23456, 34567, 45678), (32925, 32925, 32925, 32925)]
    for _ in range(24):
        alpha_pool.append(tuple(int(v) for v in rng.integers(0, n_big, size=4)))
    twist_pool = [
        ("CaseA", 0, 0, 0, 0, 0, 72.0 + 8.0 / math.sqrt(p_big)),
        ("CaseB", 1, 0, 0, 0, 0, 96.0),
        ("CaseB", 1337, 0, 0, 0, 0, 96.0),
        ("CaseC_cancel", 0, 1, p_big - 1, p_big - 1, 1, 104.0),  # FULL principal-part cancellation at inf_(+,+,+,+)!
        ("CaseC_cancel2", 0, 7, p_big - 7, p_big - 7, 7, 104.0),
        ("CaseC_gen", 0, 1, 1, 1, 1, 104.0),
        ("CaseC_gen", 5, 1, 2, 3, 4, 104.0),
        ("CaseC_gen", 42, 101, 202, 303, 404, 104.0),
    ]
    print(f"\n  NON-VACUOUS large-prime GOS test on p = {p_big}, E : y^2 = x^3 - 3x + 4, n = {n_big}, G = (0, 2):")
    sp_big = math.sqrt(p_big)
    big_modes = 0
    big_max_norm = 0.0
    for (h1, h2) in [(1, 2), (7, 19), (101, 257)]:
        sh = [0, h1, h2, (h1 + h2) % p_big]
        xs_idx = np.arange(p_big)
        m_valid = valid_big & valid_big[(xs_idx + sh[1]) % p_big] & valid_big[(xs_idx + sh[2]) % p_big] & valid_big[(xs_idx + sh[3]) % p_big]
        xs = xs_idx[m_valid]
        aff_cnt = 16 * len(xs)  # 16 sign lifts per valid x!
        # Factor over independent sign lifts s_j in {+1, -1} for each j=0..3:
        # For each x, sum_{s_j in {+-1}} exp(2pi i (eta_j * s_j * y_j / p + alpha_j * s_j * k_j / n))
        # = prod_{j=0}^3 [2 * cos(2pi * (eta_j * y_j / p + alpha_j * k_j / n))]!!
        # Exact factorization makes 720 non-vacuous modes run in < 0.05s!!
        ys = np.stack([y_ev_arr[(xs + s) % p_big] for s in sh], axis=0)  # (4, M)
        ks = np.stack([k_ev_arr[(xs + s) % p_big] for s in sh], axis=0)  # (4, M)
        hw_big = abs((aff_cnt + 8) - (p_big + 1)) / sp_big
        assert hw_big <= 74.0
        cfg_max = 0.0
        for (tname, xi, e1, e2, e3, e4, bound_sp) in twist_pool:
            es = np.array([e1, e2, e3, e4], dtype=np.int64)[:, None]
            x_ph = np.exp(2j * math.pi * ((xi * xs) % p_big) / p_big)
            y_ang = (2.0 * math.pi / p_big) * ((es * ys) % p_big)
            for al in alpha_pool:
                if tname == "CaseA" and al == (0, 0, 0, 0):
                    continue
                als = np.array(al, dtype=np.int64)[:, None]
                k_ang = (2.0 * math.pi / n_big) * ((als * ks) % n_big)
                # Product over the 4 coordinates of 2*cos(y_ang + k_ang)
                prod_factor = np.prod(2.0 * np.cos(y_ang + k_ang), axis=0)
                val = abs(complex(np.sum(x_ph * prod_factor))) / sp_big
                assert val <= bound_sp + 1e-8, f"Violation on p=65537: {tname} {val} > {bound_sp}"
                cfg_max = max(cfg_max, val)
                big_max_norm = max(big_max_norm, val)
                big_modes += 1
        print(f"    shifts=(0,{h1},{h2},{h1+h2}): #Aff={aff_cnt:,} (triv={aff_cnt/sp_big:.1f}√p), "
              f"HW={hw_big:.3f}√p, max|B|/√p={cfg_max:.4f} (0 viol!)")
    print(f"    Total NON-VACUOUS p=65537 modes checked: {big_modes:,} | max |B|/√p = {big_max_norm:.4f} (triv ~260√p, GOS <= 104√p, 0 viol!)")


def test_8b_exact_gowers_u3():
    """Test 8B: Exact single-key Gowers ||g_min||_{U^3} and ||g_ev||_{U^3} on F_p (fixed mask excluding b=0,a,-a!)."""
    print("\n" + "=" * 116)
    print("TEST 8B — EXACT SINGLE-KEY GOWERS U^3 NORM ON F_p (FIXED DISTINCT-SHIFT MASK b != 0, a, -a)")
    print("=" * 116)
    curves = find_phase2_curves([17, 29, 43, 67, 139])
    hdr = (f"  {'Curve':<22} {'p':>3} {'n':>3} | {'||g_min||_U3':>12} {'*p^(1/8)':>9} {'max|T4_min|/√p':>14} | "
           f"{'||g_ev||_U3':>12} {'*p^(1/8)':>9} {'max|T4_ev|/√p':>13}")
    print(hdr)
    print("  " + "-" * (len(hdr) - 2))

    for (p, a_c, b_c, n, label) in curves:
        _, _, _, pt_of_k = build_prime_order_curve(p, a_c, b_c)
        g_min = np.zeros(p, dtype=np.float64)
        g_ev = np.zeros(p, dtype=np.float64)
        for k in range(1, n):
            x, y = pt_of_k[k]
            if y % 2 == 0:
                g_ev[x] = -1.0 if (k % 2 == 1) else 1.0
                mk = min(k, n - k)
                g_min[x] = -1.0 if (mk % 2 == 1) else 1.0

        def exact_u3_stats(g):
            u3_pow8 = 0.0
            max_T4_dist = 0.0
            for a in range(p):
                d_a = g * np.roll(g, -a)
                fd = np.fft.fft(d_a)
                corr = np.fft.ifft(np.abs(fd) ** 2).real
                u3_pow8 += float(np.sum((corr / p) ** 2)) / (p * p)
                if a != 0:
                    # Distinct 4 shifts {0, a, b, a+b} require b != 0, b != a, and b != -a mod p!
                    mask = np.ones(p, dtype=bool)
                    mask[0] = False
                    mask[a] = False
                    mask[(p - a) % p] = False
                    max_T4_dist = max(max_T4_dist, float(np.max(np.abs(corr[mask]))))
            return u3_pow8 ** 0.125, max_T4_dist / math.sqrt(p)

        u3_min, max4_min = exact_u3_stats(g_min)
        u3_ev, max4_ev = exact_u3_stats(g_ev)
        p18 = p ** 0.125
        print(f"  {label:<22} {p:3d} {n:3d} | {u3_min:12.5f} {u3_min*p18:9.3f} {max4_min:14.3f} | "
              f"{u3_ev:12.5f} {u3_ev*p18:9.3f} {max4_ev:13.3f}")


def certify_box3_row(bits: int, is_ev: bool, use_freq_split: bool, pi_lo, pi_hi, ln2_lo, ln2_hi):
    """Exact directed-rounding rational certification for ANY bits-bit odd-prime-order curve (2^{bits-1} < p < 2^{bits})."""
    N = bits - 1
    p_hi = (1 << bits) - 1
    # Hasse upper bound on n: p + 1 + 2*sqrt(p) < 2^bits + 2^(bits//2 + 2)
    n_hi = (1 << bits) + (1 << ((bits // 2) + 2))

    two_over_pi_hi = Fraction(2) / pi_lo
    four_over_pi_hi = Fraction(4) / pi_lo
    c_const_hi = four_over_pi_hi * (1 - ln2_lo / 2)
    d_const_hi = c_const_hi + Fraction(1, 2)

    _, ln_p_hi = rat_ln_gt1_bounds(Fraction(p_hi), terms=24)
    _, ln_n_hi = rat_ln_gt1_bounds(Fraction(n_hi), terms=24)
    _, sqrt_p_hi = rat_sqrt_bounds(Fraction(p_hi), bits=80)

    L_c = two_over_pi_hi * ln_p_hi + c_const_hi
    L_c_n = two_over_pi_hi * ln_n_hi + c_const_hi
    L_d = two_over_pi_hi * ln_n_hi + d_const_hi
    pv_off_whole = two_over_pi_hi * ln_p_hi + Fraction(7, 10)
    pv_full_whole = pv_off_whole + 1

    # Exact whole-domain density rho_N = |V_N| / 2^N and bias delta = |E[M_V]| on [0, 2^N):
    twoN = Fraction(1 << N)
    rho_lo = Fraction(1, 2) - Fraction(3, 2) * sqrt_p_hi * pv_full_whole / twoN
    if not is_ev:
        delta_hi = (Fraction(1) + Fraction(3, 2) * sqrt_p_hi * L_d * pv_off_whole) / twoN
    else:
        delta_hi = (Fraction(2) * sqrt_p_hi * L_c * L_c_n * pv_full_whole) / twoN
    assert rho_lo > delta_hi > 0

    # Heuristic center b near N/5 - const, then certify window in exact rational arithmetic
    b_est = max(2, int(round((N - 2 * ((5 if not is_ev else 9) * math.log2(bits * 0.7))) / 5.0)))
    b_range = range(max(2, b_est - 6), min(N // 3, b_est + 7))

    best_B = Fraction(1)
    best_split = (0, 0, 0)
    for b in b_range:
        b1 = N - 2 * b
        if b1 < 2:
            continue
        X1 = Fraction(1 << b1)
        Y = Fraction(1 << b)
        Z = Fraction(1 << (2 * b))  # Y^2 = X_2 * X_3 >= 16 and < 2^N < p!
        if use_freq_split:
            _, ln_2p_over_Z_hi = rat_ln_gt1_bounds(Fraction(2 * p_hi, 1 << (2 * b)), terms=24)
            p_off = Fraction(1) + two_over_pi_hi * ln_2p_over_Z_hi
            p_full = p_off + Fraction(1, 2)
        else:
            p_off = pv_off_whole
            p_full = pv_off_whole + Fraction(1, 2)

        if not is_ev:
            # Exact Theorem 2(2) for m = 4 with |I|/p = X1/p < 1/Z (Z = Y^2 >= 16):
            #   |C_4^min(S; I)| <= 6*sqrt(p)*L_d^4*(p_off + (3/4)/Z) + (1/Z)*(0.5*L_d^4 + (2/n)^3)
            C4_hi = (Fraction(6) * sqrt_p_hi * (L_d ** 4) * (p_off + Fraction(3, 4) / Z)
                     + (Fraction(1, 2) * (L_d ** 4) + Fraction(1)) / Z)
        else:
            p_full_exact = p_off + Fraction(1) / Z
            C4_hi = Fraction(13, 2) * sqrt_p_hi * (L_c ** 4) * (L_c_n ** 4) * p_full_exact

        # Exact diagonal probability 1 - (1 - 1/Y)^2 = 2/Y - 1/Y^2 <= 2/Y
        val8_hi = rat_up_rel(Fraction(2) / Y + (C4_hi / X1) ** 2, 100)
        B_hi = rat_pow2root_hi(val8_hi, steps=3, bits=80)
        if B_hi < best_B:
            best_B = B_hi
            best_split = (b1, b, b)

    # Certified circuit lower bounds (ceiling integers, using exact SecpU3Ptf2Floor.lean:7636 margin + bias!):
    # 1. Deterministic 3-NOF: rho_N <= 2^c * B
    nof3 = min_pow2_ge(rho_lo / best_B)
    # 2. MAJ_s o Poly_2: rho_N <= s*B + (s+1)*delta => s >= ceil((rho_N - delta)/(B + delta))
    maj_poly2_rat = (rho_lo - delta_hi) / (best_B + delta_hi)
    maj_poly2 = rat_ceil_int(maj_poly2_rat) if maj_poly2_rat > 0 else 0
    # 3. MAJ_s o IntPTF_2(W = N^2): K = (2/pi)*ln(4*N^2 + 1) + 3/2
    _, ln_4W_hi = rat_ln_gt1_bounds(Fraction(4 * N * N + 1), terms=24)
    K_int = two_over_pi_hi * ln_4W_hi + Fraction(3, 2)
    maj_int_rat = (rho_lo - delta_hi) / (K_int * best_B + delta_hi)
    maj_int = rat_ceil_int(maj_int_rat) if maj_int_rat > 0 else 0
    # 4. MAJ_s o RealPTF_2: D = N*(N+1)/2 non-constant monomials (SecpU3Ptf2Floor.lean:7664)
    #    murogaWeightBound(D) <= D * (D+1)^((D+1)/2) / 2^D
    #    => ln(4*W + 1) <= ln(5*D) + ((D+1)/2)*ln(D+1) - D*ln(2)
    D = (N * (N + 1)) // 2
    _, ln_5D_hi = rat_ln_gt1_bounds(Fraction(5 * D), terms=24)
    _, ln_D1_hi = rat_ln_gt1_bounds(Fraction(D + 1), terms=24)
    ln_4W_real_hi = ln_5D_hi + Fraction(D + 1, 2) * ln_D1_hi - D * ln2_lo
    K_real = two_over_pi_hi * ln_4W_real_hi + Fraction(3, 2)
    maj_real_rat = (rho_lo - delta_hi) / (K_real * best_B + delta_hi)
    maj_real = rat_ceil_int(maj_real_rat) if maj_real_rat > 1 else 0  # >= 2 for nontrivial MAJ_s
    return N, best_split, best_B, nof3, maj_poly2, maj_int, maj_real, maj_real_rat


def certify_box4_row(bits: int, use_freq_split: bool, pi_lo, pi_hi, ln2_lo, ln2_hi):
    """Exact directed-rounding rational certification for 4-way box norm ||M_V||_{□⁴} (g_min, m=8)."""
    N = bits - 1
    p_hi = (1 << bits) - 1
    n_hi = (1 << bits) + (1 << ((bits // 2) + 2))

    two_over_pi_hi = Fraction(2) / pi_lo
    four_over_pi_hi = Fraction(4) / pi_lo
    d_const_hi = four_over_pi_hi * (1 - ln2_lo / 2) + Fraction(1, 2)

    _, ln_p_hi = rat_ln_gt1_bounds(Fraction(p_hi), terms=24)
    _, ln_n_hi = rat_ln_gt1_bounds(Fraction(n_hi), terms=24)
    _, sqrt_p_hi = rat_sqrt_bounds(Fraction(p_hi), bits=80)

    L_d = two_over_pi_hi * ln_n_hi + d_const_hi
    pv_off_whole = two_over_pi_hi * ln_p_hi + Fraction(7, 10)
    pv_full_whole = pv_off_whole + 1

    twoN = Fraction(1 << N)
    rho_lo = Fraction(1, 2) - Fraction(3, 2) * sqrt_p_hi * pv_full_whole / twoN
    delta_hi = (Fraction(1) + Fraction(3, 2) * sqrt_p_hi * L_d * pv_off_whole) / twoN

    b_est = max(2, int(round((N - 2 * (9 * math.log2(bits * 0.7))) / 7.0)))
    b_range = range(max(2, b_est - 6), min(N // 4, b_est + 7))

    best_B = Fraction(1)
    best_sp = (0, 0, 0, 0)
    for b in b_range:
        b1 = N - 3 * b
        if b1 < 2:
            continue
        X1 = Fraction(1 << b1)
        Y = Fraction(1 << b)
        Z = Fraction(1 << (3 * b))  # Y^3 >= 64 and < 2^N < p
        if use_freq_split:
            _, ln_2p_over_Z_hi = rat_ln_gt1_bounds(Fraction(2 * p_hi, 1 << (3 * b)), terms=24)
            p_off = Fraction(1) + two_over_pi_hi * ln_2p_over_Z_hi
        else:
            p_off = pv_off_whole
        C8_hi = (Fraction(12) * sqrt_p_hi * (L_d ** 8) * (p_off + Fraction(7, 8) / Z)
                 + (Fraction(1, 2) * (L_d ** 8) + Fraction(1)) / Z)
        val16_hi = rat_up_rel(Fraction(3) / Y + (C8_hi / X1) ** 2, 100)
        B_hi = rat_pow2root_hi(val16_hi, steps=4, bits=80)
        if B_hi < best_B:
            best_B = B_hi
            best_sp = (b1, b, b, b)

    nof4 = min_pow2_ge(rho_lo / best_B)
    maj_p3_rat = (rho_lo - delta_hi) / (best_B + delta_hi)
    maj_p3 = rat_ceil_int(maj_p3_rat) if maj_p3_rat > 1 else 0
    return N, best_sp, best_B, nof4, maj_p3


def test_8c_certified_rational_tables():
    """Test 8C: Exact rational-enclosure certified 3-way & 4-way single-key tables + exact RealPTF_2 crossovers."""
    print("\n" + "=" * 116)
    print("TEST 8C — EXACT RATIONAL-ENCLOSURE CERTIFIED SINGLE-KEY ||M_V||_{□³} & ||M_V||_{□⁴} FLOORS (ZERO FLOATS!)")
    print("=" * 116)
    pi_lo, pi_hi = rat_pi_bounds()
    ln2_lo, ln2_hi = rat_ln_gt1_bounds(Fraction(2), terms=28)

    for mode_name, is_ev in [("MINIMUM-REPRESENTATIVE g_min (m=4: 6√p L_d^4 P^*)", False),
                             ("BIP-340 EVEN-y g_ev (m=4: 6.5√p L_c^8 P^*)", True)]:
        print(f"\n  >>> 3-WAY BOX NORM ||M_V||_{{□³}} (frequency-split P_off^*(p, Y^2)) — {mode_name}:")
        print(f"  {'Bits':>5} {'N':>5} | {'opt (b1,b2,b3)':>15} | {'||M_V||_□³ <=':>13} | {'3-NOF':>6} | "
              f"{'MAJ Poly2':>13} | {'MAJ IntPTF2':>13} | {'MAJ RealPTF2':>16}")
        print("  " + "-" * 105)
        for bits in [256, 384, 521, 768, 1024, 1536, 2048]:
            N, sp, B_hi, nof3, mp2, mi2, mr2, _ = certify_box3_row(bits, is_ev, True, pi_lo, pi_hi, ln2_lo, ln2_hi)
            b_str = f"2^{rat_log2_directed(B_hi, 'up')}"
            def fmt_int(v):
                if v <= 1:
                    return "—"
                if v < 10**8:
                    return f"{v:,}"
                return f"2^{rat_log2_directed(Fraction(v), 'down')}"
            print(f"  {bits:5d} {N:5d} | {str(sp):>15} | {b_str:>13} | {nof3:6d} | "
                  f"{fmt_int(mp2):>13} | {fmt_int(mi2):>13} | {fmt_int(mr2):>16}")

    # Binary search exact certified RealPTF_2 crossover bit-length (first bits with MAJ_s o RealPTF_2 >= 2!)
    for label, is_ev in [("g_min", False), ("g_ev", True)]:
        lo_b, hi_b = 800, 1200
        while lo_b < hi_b:
            mid = (lo_b + hi_b) // 2
            _, _, _, _, _, _, mr2, _ = certify_box3_row(mid, is_ev, True, pi_lo, pi_hi, ln2_lo, ln2_hi)
            if mr2 >= 2:
                hi_b = mid
            else:
                lo_b = mid + 1
        print(f"  Exact certified MAJ_s o RealPTF_2 (>= 2 gates) crossover (with P_off^*): {label} = {lo_b} bits (N = {lo_b - 1})")

    print("\n  >>> 4-WAY BOX NORM ||M_V||_{□⁴} (frequency-split P_off^*(p, Y^3)) — MINIMUM-REPRESENTATIVE g_min (m=8):")
    print(f"  {'Bits':>5} {'N':>5} | {'opt (b1,b2,b3,b4)':>19} | {'||M_V||_□⁴ <=':>13} | {'4-NOF':>6} | {'MAJ Poly3':>14}")
    print("  " + "-" * 78)
    for bits in [256, 521, 1024, 2048, 4096]:
        N, sp, B_hi, nof4, mp3 = certify_box4_row(bits, True, pi_lo, pi_hi, ln2_lo, ln2_hi)
        b_str = f"2^{rat_log2_directed(B_hi, 'up')}"
        m_str = "—" if mp3 <= 1 else (f"{mp3:,}" if mp3 < 10**8 else f"2^{rat_log2_directed(Fraction(mp3), 'down')}")
        print(f"  {bits:5d} {N:5d} | {str(sp):>19} | {b_str:>13} | {nof4:6d} | {m_str:>14}")


def main():
    t0 = time.time()
    test_8a_4shift_curve_gos()
    test_8b_exact_gowers_u3()
    test_8c_certified_rational_tables()
    print(f"\nPhase 2 full verification suite PASSED with ZERO violations in {time.time() - t0:.2f}s (single-threaded).")


if __name__ == "__main__":
    main()
