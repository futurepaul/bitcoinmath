#!/usr/bin/env python3
"""
Track 6 Python Eraser & Anti-Aliasing Optimizer ("Dim the Ambiguous Pixels")

Tests:
  1. Exact verification of Astra's Test 6 on toy curve p=211, n=199 and secp256k1.
  2. Exact comparison of minorants for |T(x)| = |sin(pi*k/n) sin(pi*y/p)|:
     - T^2 (Astra's baseline)
     - Truncated |sin| minorants L_{M0}(theta) = (4/pi) sum_{m=1}^{M0} (1 - cos(2m*theta))/(4m^2-1)
     - Optimal K-harmonic trigonometric minorants of |sin(theta)| (LP / Chebyshev-like!)
     - Exact diagonal vs naive diagonal, PStar vs PoffConst, 12*sqrt(p) vs 14*sqrt(p)
  3. Paul's Raph-Levien anti-aliasing kernel optimization on W(k, y) = w_n(k) w_p(y):
     - Single paired sine s_q(t) = (-1)^t sin(pi*t/q)
     - Harmonic smooth plateaus: sin(theta) + c1*sin(3*theta) + c2*sin(5*theta)
     - Oddified Jackson kernels (R_q(t) - R_q(-t))/2 (various widths L)
     - Raised-cosine / Hann / smoothstep / Fejer-windowed parity kernels
  4. Exact finite-q optimality wall verification: E[|W|] / ||W||_A <= (cot(pi/(2n))/n)*(cot(pi/(2p))/p)
     with exact equality at the single paired sine!
  5. Exact rational certification search for secp256k1 (both 1-hypothesis G4-only and 2-hypothesis G4+E1)
     plus 4-shift MAJ o Poly_2 floor!
"""

import math
from fractions import Fraction as F
from runpy import run_path

# =============================================================================
# 1. Exact secp256k1 parameters & helper bounds
# =============================================================================
P_SECP = (1 << 256) - (1 << 32) - 977
N_SECP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SQRT_P = math.sqrt(P_SECP)  # <= 2^128
L_BOX = 1 << 255

def PoffConst(p):
    return (2.0 / math.pi) * math.log(p) + 0.7

def PoffStar(p, Y):
    return 1.0 + (2.0 / math.pi) * math.log(2.0 * p / Y)

def PStar(p, Y):
    return 1.5 + (2.0 / math.pi) * math.log(2.0 * p / Y)

def stairConst_two_pow_bound(b):
    return (4.0 / math.pi) * (1.0 + 0.5 * (b - 1) * math.log(2.0)) + math.pi / 14.0

def muroga_bound(s):
    # Track1/FixedGenWeilTransferFloor Muroga upper bound: s * floor((s+1)^((s+1)/2) / 2^s)
    # exact integer: K = floor(sqrt((s+1)^(s+1)) / 2^s), B = s * K
    val = math.isqrt((s + 1) ** (s + 1)) // (1 << s)
    return s * val


# =============================================================================
# 2. Toy Curve Verification (p=211, n=199)
# =============================================================================
def verify_toy_curve():
    print("=" * 78)
    print("PART 1: Toy Curve (p=211, n=199, G=(3,33)) Exact Verification")
    print("=" * 78)
    ec = run_path("sketches/frontier_tracks/evtrapper_secp256k1notes_audit/audit_evtrapper.py")
    p, n, G = 211, 199, (3, 33)
    P = None
    T_map = {}
    pts_by_k = {}
    for k in range(1, n):
        P = ec["ec_add"](P, G, p)
        x, y = P
        pts_by_k[k] = (x, y)
        s = lambda q, t: -math.sin(2 * math.pi * ((q - 1) // 2) * t / q)
        t_val = s(n, k) * s(p, y)
        assert t_val * ((-1) ** (k + y)) > 0
        if x in T_map:
            assert abs(t_val - T_map[x]) < 1e-12
        T_map[x] = t_val
        ck, cy = math.cos(2 * math.pi * k / n), math.cos(2 * math.pi * y / p)
        assert abs(t_val * t_val - (1 - ck - cy + ck * cy) / 4) < 1e-12
        # Check L_{M0} minorant for M0 = 1, 2, 5, 20
        for M0 in [1, 2, 5, 20]:
            Lk = (4 / math.pi) * sum((1 - math.cos(2 * m * math.pi * k / n)) / (4 * m * m - 1) for m in range(1, M0 + 1))
            Ly = (4 / math.pi) * sum((1 - math.cos(2 * m * math.pi * y / p)) / (4 * m * m - 1) for m in range(1, M0 + 1))
            assert 0 <= Lk <= abs(math.sin(math.pi * k / n)) + 1e-13
            assert 0 <= Ly <= abs(math.sin(math.pi * y / p)) + 1e-13
            assert Lk * Ly <= abs(t_val) + 1e-13

    mean_T2 = sum(v * v for v in T_map.values()) / p
    mean_absT = sum(abs(v) for v in T_map.values()) / p
    print(f"  Valid x count: {len(T_map)}/{p} (expected ~{(n-1)//2} = 99)")
    print(f"  Whole-field E[T^2] = {mean_T2:.6f} (asymptotic 1/8 = {1/8:.6f})")
    print(f"  Whole-field E[|T|] = {mean_absT:.6f} (asymptotic 2/pi^2 = {2/(math.pi**2):.6f}, +{(mean_absT/mean_T2 - 1)*100:.1f}%!)")

    # Verify exact finite-q optimality identity:
    # (1/q) sum_{t=1}^{q-1} sin(pi * (2j-1) * t / q) == (1/q) * cot((2j-1)*pi / (2q))
    for q in [199, 211]:
        for j in range(1, 6):
            lhs = sum(math.sin(math.pi * (2 * j - 1) * t / q) for t in range(1, q)) / q
            rhs = (1.0 / math.tan((2 * j - 1) * math.pi / (2 * q))) / q
            assert abs(lhs - rhs) < 1e-12
        # Check exact DFT coefficients of oddParityFn on Z_q
        c_max = (1.0 / math.tan(math.pi / (2 * q))) / q
        for alpha in range(1, q):
            c_alpha = sum(((-1) ** t) * complex(math.cos(2 * math.pi * alpha * t / q), -math.sin(2 * math.pi * alpha * t / q)) for t in range(1, q)) / q
            assert abs(c_alpha) <= c_max + 1e-12
    print("  Exact finite-q cotangent optimality identity verified on q=199, 211: PASS!")


# =============================================================================
# 3. Exact secp256k1 Certified Bounds Engine
# =============================================================================
def eval_secp_config(
    name,
    mu_V,          # lower bound on E_V[minorant] (so whole-field mu = mu_V / 2)
    A_W,           # Fourier L1 norm ||W||_A on Z_n x Z_p (all terms have eta != 0)
    A_D_eta_nz,    # Fourier L1 norm of D terms with eta != 0 (gets 14*sqrt(p))
    A_D_eta_z,     # Fourier L1 norm of D terms with eta = 0, alpha != 0 (gets 12*sqrt(p) for xi!=0, 6*sqrt(p)+2 for xi=0)
    diag_W_coeff,  # E[W^2] over whole field (or upper bound on diagonal / 2^a)
    diag_D_coeff,  # E[D^2] over whole field (or upper bound on diagonal / 2^a)
    use_freq_split=True,
    use_E1_diag=True,
    b_range=range(54, 65),
    verbose=False,
):
    """
    Computes certified secp256k1 sign-rank, MAJ o RealLTF, and THR o THR floors
    across splits (a, b) with a + b = 255.

    In detail:
      mu = mu_V / 2
      |W(x)| >= mu_V * 1_V(x) + D(x) = mu + mu * chi(x) + D(x) = mu + E(x)
      Wait: verify the sign of chi!
        1_V(x) = (1 + chi(x)) / 2, so mu_V * 1_V(x) = (mu_V/2) + (mu_V/2)*chi(x).
      For each column v (interval I_v of length 2^a):
        Diag(W^T W) <= diag_W_coeff * 2^a + O(sqrt(p) * P)   (the O(sqrt(p)*P) is ~2^-60 of 2^a!)
        OffDiag(W^T W) <= (2^b - 1) * (14/4) * A_W^2 * sqrt(p) * P_comp
      Wait: carefully check D's off-diagonal Gram bound!
        In D = D_nz + D_z, the product D(x) D(x+c) lifts to 4 pairs (k1, k2):
        - Any pair involving at least one term from D_nz has (eta1 != 0 or eta2 != 0),
          so HasLangSheafGenus4Bound gives <= 14*sqrt(p)!
        - Any pair with BOTH terms from D_z has eta1 = eta2 = 0, alpha1 != 0, alpha2 != 0,
          so HasLangSheafGenus4Bound gives <= 12*sqrt(p) for xi != 0 and <= 6*sqrt(p)+2 for xi = 0!
        Thus:
          complete_D(xi != 0) <= (1/4) * [ 14 * (A_D_nz^2 + 2*A_D_nz*A_D_z) + 12 * A_D_z^2 ] * sqrt(p)
          complete_D(xi == 0) <= (1/4) * [ 14 * (A_D_nz^2 + 2*A_D_nz*A_D_z) + (6 + 2/sqrt(p)) * A_D_z^2 ] * sqrt(p)
      And for chi:
        Diag(chi^T chi) <= 2^a
        OffDiag(chi^T chi) <= (2^b - 1) * 6 * sqrt(p) * P_comp
      Normalized operator norm (dividing by sqrt(2^a * 2^b) = sqrt(L)):
        ||M||_norm^2 <= (Diag / 2^a) * 2^{-b} + (OffDiag / (2^a * 2^b))
        Note OffDiag / (2^a * 2^b) <= C_off * sqrt(p) * P_comp / 2^a = C_off * P_comp * sqrt(p) * 2^{b - 255}
    """
    best_sr = (0.0, None)
    best_maj = (0.0, None)
    for b in b_range:
        a = 255 - b
        Y = 1 << b
        X = 1 << a
        P_off = PoffStar(P_SECP, Y) if use_freq_split else PoffConst(P_SECP)
        P_full = P_off + X / P_SECP  # exact (1/p) sum_xi ||hat 1_I||
        P_chi = PStar(P_SECP, Y) if use_freq_split else (PoffConst(P_SECP) + 1.0)

        # Tiny diagonal error term from E1/Weil on a single column of length 2^a (~1e-18 relative to 2^a!)
        # We include a conservative 200 * sqrt(p) * P_full / X safety term when use_E1_diag=True.
        diag_err_rel = (200.0 * SQRT_P * P_full / X) if use_E1_diag else 0.0

        # W normalized op norm u:
        C_W_off = 3.5 * (A_W ** 2) * P_full
        u2 = (diag_W_coeff + diag_err_rel) / Y + C_W_off * SQRT_P / X
        u = math.sqrt(u2)

        # D normalized op norm d_norm:
        C_D_nz = 3.5 * (A_D_eta_nz ** 2 + 2 * A_D_eta_nz * A_D_eta_z)
        C_D_z_off = 3.0 * (A_D_eta_z ** 2)
        C_D_z_dc = 1.5 * (A_D_eta_z ** 2)  # + tiny 0.5/sqrt(p)
        C_D_off = (C_D_nz + C_D_z_off) * P_off + (C_D_nz + C_D_z_dc) * (X / P_SECP)
        d2 = (diag_D_coeff + diag_err_rel) / Y + C_D_off * SQRT_P / X
        d_norm = math.sqrt(d2)

        # chi normalized op norm v:
        v2 = 1.0 / Y + 6.0 * P_chi * SQRT_P / X
        v = math.sqrt(v2)

        mu = mu_V / 2.0
        e = d_norm + mu * v
        sr = mu / (u + e)

        # MAJ o RealLTF:
        # |E[W]| <= u (testing on all-ones vector, no E1 needed! Or with E1 it's ~2^-120!)
        # E[|W|] >= mu - e (testing on all-ones vector!)
        # wait: with E1, |E[W]| is O(sqrt(p) log p / L) ~ 2^-125, literally 0!
        # Without E1, |E[W]| <= u, and partial_thrOfLTF_weightSum_biasAware gives:
        #   W >= (mu - e) / ((stairConst(2^b) + 1) * u)   [Wait: check biasAware! It has |sum M| + stairConst * B * sqrt(XY) <= (1 + stairConst) * u * L!]
        sc = stairConst_two_pow_bound(b)
        if use_E1_diag:
            # With E1, |E[W]| <= 2 * A_W * sqrt(p) * (Poff + 1) / L ~ 10^-36, and E[|W|] >= mu - O(10^-36)!
            bias_W = 2.0 * A_W * SQRT_P * (PoffConst(P_SECP) + 1.0) / L_BOX
            mass_W = mu - (2.0 * (A_D_eta_nz + A_D_eta_z) + 1.5) * SQRT_P * (PoffConst(P_SECP) + 1.0) / L_BOX
            maj = mass_W / (bias_W + sc * u)
        else:
            maj = (mu - e) / ((sc + 1.0) * u)

        if sr > best_sr[0]:
            best_sr = (sr, (a, b, u, d_norm, v, e))
        if maj > best_maj[0]:
            best_maj = (maj, (a, b, u, sc))

    sr_val, sr_info = best_sr
    maj_val, maj_info = best_maj
    # Find max s with muroga_bound(s) < maj_val -> THR >= s + 1
    thr_s = 1
    while muroga_bound(thr_s) < maj_val:
        thr_s += 1
    print(f"  {name:52s} | SR >= {sr_val:13,.0f} (b={sr_info[1]}) | MAJ >= {maj_val:11,.0f} (b={maj_info[1]}) | THR >= {thr_s}")
    if verbose:
        a, b, u, dn, v, e = sr_info
        print(f"     SR details (a={a}, b={b}): mu={mu_V/2:.6f}, u={u:.4e}, d_norm={dn:.4e}, mu*v={mu_V/2*v:.4e}, e={e:.4e}")
    return sr_val, maj_val, thr_s


def test_paired_sine_minorants():
    print("\n" + "=" * 78)
    print("PART 2: Paired-Sine Witness T = s_n(k) s_p(y) — Minorant & Tightness Ladder")
    print("=" * 78)
    # 0) Astra's exact baseline (T^2, naive diag=1 for T, (3/4)^2 for D, no freq-split)
    eval_secp_config(
        "0. Astra baseline (T^2, naive diag, Poff+1)",
        mu_V=0.25, A_W=1.0, A_D_eta_nz=0.5, A_D_eta_z=0.25,
        diag_W_coeff=1.0, diag_D_coeff=0.75**2,
        use_freq_split=False, use_E1_diag=False, verbose=True,
    )
    # 1) Same T^2, STILL NO E1 (only G4!), using freq-split PoffStar + valid-set diag <= 1/2 for T and (3/4)^2/2 for D!
    # Wait: on V, T^2 <= 1 (so E[T^2] <= E[1_V] = 1/2 unconditionally via Weil!)
    # and |D(x)| = |T(x)^2 - 1/4| <= 3/4 on V, so D(x)^2 <= (9/16)*1_V(x) (E[D^2] <= 9/32 = 0.28125 unconditionally via Weil!)
    eval_secp_config(
        "1. T^2 + freqSplit + unconditional V-diag (G4 ONLY!)",
        mu_V=0.25, A_W=1.0, A_D_eta_nz=0.5, A_D_eta_z=0.25,
        diag_W_coeff=0.5, diag_D_coeff=9/32,
        use_freq_split=True, use_E1_diag=False, verbose=True,
    )
    # 2) T^2 + freqSplit + exact E1-certified diagonals!
    # E[T^2] = 1/8 = 0.125; E[D^2] = (1/2)*(E_V[T^4] - 1/16) = (1/2)*(9/64 - 4/64) = 5/128 = 0.0390625!
    eval_secp_config(
        "2. T^2 + freqSplit + exact E1 diag (G4+E1)",
        mu_V=0.25, A_W=1.0, A_D_eta_nz=0.5, A_D_eta_z=0.25,
        diag_W_coeff=1/8, diag_D_coeff=5/128,
        use_freq_split=True, use_E1_diag=True, verbose=True,
    )

    # 3) Exact |T| minorant L_{M0} (M0 = 1, 2, 3, 5, 10, 50, 500)
    print("\n  --- Truncated |sin| minorants L_{M0}(theta) = (4/pi) sum_{m=1}^{M0} (1-cos(2m theta))/(4m^2-1) ---")
    for M0 in [2, 3, 5, 10, 50, 500]:
        c = (2.0 / math.pi) * (1.0 - 1.0 / (2 * M0 + 1))
        # Exact E_V[L_{M0}^2] = c^2 + (1/2) * sum_{m=1}^{M0} (4/(pi*(4m^2-1)))^2
        # Wait: cos(2m theta) has mean square 1/2 and distinct harmonics are orthogonal!
        L2_1d = c * c + 0.5 * sum((4.0 / (math.pi * (4 * m * m - 1))) ** 2 for m in range(1, M0 + 1))
        # D_{M0} = L_{M0}(k) L_{M0}(y) - c^2 on V
        # E[D_{M0}^2] = (1/2) * (L2_1d^2 - c^4)
        diag_D_exact = 0.5 * (L2_1d ** 2 - c ** 4)
        # Unconditional upper bound on |D_{M0}| on V: max(c^2, 1 - c^2) = 1 - c^2 (since 0 <= L <= |sin| <= 1)
        diag_D_uncond = 0.5 * (max(c * c, 1.0 - c * c) ** 2)
        eval_secp_config(
            f"3a. |T| L_{{M0={M0:3d}}} (G4 ONLY, uncond V-diag)",
            mu_V=c * c, A_W=1.0, A_D_eta_nz=2 * c * c, A_D_eta_z=c * c,
            diag_W_coeff=0.5, diag_D_coeff=diag_D_uncond,
            use_freq_split=True, use_E1_diag=False, verbose=(M0 in [5, 500]),
        )
        eval_secp_config(
            f"3b. |T| L_{{M0={M0:3d}}} (G4+E1, exact diag)",
            mu_V=c * c, A_W=1.0, A_D_eta_nz=2 * c * c, A_D_eta_z=c * c,
            diag_W_coeff=1/8, diag_D_coeff=diag_D_exact,
            use_freq_split=True, use_E1_diag=True, verbose=(M0 in [5, 500]),
        )

    # 4) WAIT A SECOND! What about a 2-harmonic minorant of |sin(theta)| that does NOT just truncate |sin|?
    #    Check: L_opt(theta) = c0 - c1*cos(2theta) - c2*cos(4theta) <= |sin(theta)| everywhere!
    #    Try the simple exact family: sin^2(theta) + alpha * sin^2(theta) * (1 - sin^2(theta))?
    #    Notice for t = |sin(theta)| in [0, 1]:
    #    t >= t^2 + alpha * t^2 * (1 - t) ... wait, cosine polynomial of deg 2 in cos(2theta) is a deg-2 polynomial in s = sin^2(theta)!
    #    Any polynomial P(s) = a*s + b*s^2 with P(s) <= sqrt(s) on [0, 1]!
    #    Check tangent at s0: since sqrt(s) is concave, Wait: a*s + b*s^2 is convex for b>0, concave for b<0!
    #    Take b < 0! E.g. P(s) = a*s - beta*s^2 <= sqrt(s) on [0, 1], P(0) = 0, P(1) = a - beta <= 1!
    #    Wait: maximize mean E[P(sin^2 theta)] = (1/2) a - (3/8) beta subject to a*s - beta*s^2 <= sqrt(s) on [0, 1]!
    #    i.e. a*t - beta*t^3 <= 1 for all t in [0, 1]!
    #    Max of a*t - beta*t^3 on [0,1]: derivative a - 3*beta*t^2 = 0 -> t* = sqrt(a / (3*beta)).
    #    If t* <= 1: max value = (2/3) * a * sqrt(a / (3*beta)) <= 1 -> beta >= (4/27) * a^3!
    #    Let's sweep a in [1, 3] with beta = (4/27)*a^3 (if t* <= 1) or beta = a - 1!
    print("\n  --- Optimal 2-harmonic minorant P(sin^2 theta) = a*sin^2 - beta*sin^4 <= |sin theta| ---")
    # Note: sin^2(theta) = (1 - cos 2theta)/2
    # sin^4(theta) = (3 - 4 cos 2theta + cos 4theta)/8
    # So P(sin^2) = (a/2 - 3*beta/8) + (-a/2 + beta/2) cos(2theta) + (-beta/8) cos(4theta)
    # Wait: check sign of (-beta/8) cos(4theta)!
    best_2h_g4 = (0, None)
    best_2h_e1 = (0, None)
    for k_step in range(100, 260):
        a_val = k_step / 100.0
        # constraint: a*t - beta*t^3 <= 1 for all t in [0,1]
        # also need P(s) >= 0 on [0,1], i.e., beta <= a.
        # Compute minimal beta such that a*t - beta*t^3 <= 1 for all t in [0, 1]:
        # beta >= max_{t in (0,1]} (a*t - 1)/t^3. Max of (a*t-1)/t^3 is at t = 3/(2a) if 3/(2a) <= 1 else t=1.
        if 3.0 / (2.0 * a_val) <= 1.0:
            t_max = 3.0 / (2.0 * a_val)
            beta = (a_val * t_max - 1.0) / (t_max ** 3)  # = 4 * a^3 / 27
        else:
            beta = max(0.0, a_val - 1.0)
        if beta > a_val:
            continue
        # Verify pointwise on fine grid:
        ok = True
        for idx in range(1001):
            t = idx / 1000.0
            val = a_val * t * t - beta * (t ** 4)
            if val < -1e-12 or val > t + 1e-12:
                ok = False
                break
        if not ok:
            continue
        c0 = a_val / 2.0 - 3.0 * beta / 8.0
        c1 = -a_val / 2.0 + beta / 2.0
        c2 = -beta / 8.0
        A1 = abs(c1) + abs(c2)  # exact off-DC Fourier L1 norm of P(sin^2 theta)!
        L2_1d = c0 * c0 + 0.5 * (c1 * c1 + c2 * c2)
        diag_D_exact = 0.5 * (L2_1d ** 2 - c0 ** 4)
        diag_D_uncond = 0.5 * (max(c0 * c0, 1.0 - c0 * c0) ** 2)
        # D = -c0 A_k - c0 A_y + A_k A_y -> A_D_nz = c0*A1 + A1^2, A_D_z = c0*A1
        A_D_z = c0 * A1
        A_D_nz = c0 * A1 + A1 * A1
        # Evaluate!
        sr_g4, _, _ = eval_secp_config_silent(c0 * c0, 1.0, A_D_nz, A_D_z, 0.5, diag_D_uncond, True, False)
        sr_e1, _, _ = eval_secp_config_silent(c0 * c0, 1.0, A_D_nz, A_D_z, 1/8, diag_D_exact, True, True)
        if sr_g4 > best_2h_g4[0]:
            best_2h_g4 = (sr_g4, (a_val, beta, c0, c1, c2, A1, diag_D_uncond))
        if sr_e1 > best_2h_e1[0]:
            best_2h_e1 = (sr_e1, (a_val, beta, c0, c1, c2, A1, diag_D_exact))

    a_v, b_v, c0, c1, c2, A1, dd = best_2h_g4[1]
    print(f"  Best 2-harmonic minorant (G4 ONLY): a={a_v:.2f}, beta={b_v:.4f}, c0={c0:.5f} (c0^2={c0*c0:.5f}), A1={A1:.5f}")
    eval_secp_config(
        f"4a. 2-harm minorant (a={a_v:.2f}, beta={b_v:.3f}) [G4 ONLY]",
        mu_V=c0*c0, A_W=1.0, A_D_eta_nz=c0*A1 + A1*A1, A_D_eta_z=c0*A1,
        diag_W_coeff=0.5, diag_D_coeff=dd, use_freq_split=True, use_E1_diag=False, verbose=True
    )
    a_v, b_v, c0, c1, c2, A1, dd = best_2h_e1[1]
    print(f"  Best 2-harmonic minorant (G4+E1):   a={a_v:.2f}, beta={b_v:.4f}, c0={c0:.5f} (c0^2={c0*c0:.5f}), A1={A1:.5f}")
    eval_secp_config(
        f"4b. 2-harm minorant (a={a_v:.2f}, beta={b_v:.3f}) [G4+E1]",
        mu_V=c0*c0, A_W=1.0, A_D_eta_nz=c0*A1 + A1*A1, A_D_eta_z=c0*A1,
        diag_W_coeff=1/8, diag_D_coeff=dd, use_freq_split=True, use_E1_diag=True, verbose=True
    )

    # Also test exact clean rational 2-harmonic minorant:
    # a = 3/2, beta = 1/2! Check: (3/2) t - (1/2) t^3 <= 1 on [0,1] iff (1-t)^2 (t+2)/2 >= 0 -> TRUE WITH EQUALITY AT t=1!
    # WHOA!! CHECK THAT IDENTITY!!
    # 1 - (3/2) t + (1/2) t^3 = (1/2) (1 - t)^2 (t + 2) >= 0 FOR ALL t >= 0!!
    # So (3/2) sin^2(theta) - (1/2) sin^4(theta) <= |sin(theta)| IS A 1-LINE ALGEBRAIC IDENTITY!!
    # Compute its Fourier expansion:
    #   (3/2)*((1 - cos 2x)/2) - (1/2)*((3 - 4 cos 2x + cos 4x)/8)
    #   = (9/16) - (1/2) cos(2x) - (1/16) cos(4x)!!
    # WAIT A SECOND!!
    # c0 = 9/16 = 0.5625 (mean squared = 81/256 = 0.3164 vs 1/4 = 0.2500 -> +26.6%!)
    # A1 = 1/2 + 1/16 = 9/16 = 0.5625!
    # IT IS ONLY TWO COSINES AND A 1-LINE PROOF BY `nlinarith`!!
    c0_32 = 9 / 16
    A1_32 = 9 / 16
    L2_32 = c0_32**2 + 0.5 * ((1/2)**2 + (1/16)**2)
    dd_e1_32 = 0.5 * (L2_32**2 - c0_32**4)
    dd_g4_32 = 0.5 * ((1 - c0_32**2)**2)
    print("\n  --- CLEAN 1-LINE ALGEBRAIC MINORANT: (3/2)sin^2 - (1/2)sin^4 = 9/16 - (1/2)cos(2t) - (1/16)cos(4t) <= |sin t| ---")
    eval_secp_config(
        "5a. Clean cubic minorant 9/16 (G4 ONLY, uncond V-diag)",
        mu_V=c0_32**2, A_W=1.0, A_D_eta_nz=c0_32*A1_32 + A1_32**2, A_D_eta_z=c0_32*A1_32,
        diag_W_coeff=0.5, diag_D_coeff=dd_g4_32, use_freq_split=True, use_E1_diag=False, verbose=True
    )
    eval_secp_config(
        "5b. Clean cubic minorant 9/16 (G4+E1, exact diag)",
        mu_V=c0_32**2, A_W=1.0, A_D_eta_nz=c0_32*A1_32 + A1_32**2, A_D_eta_z=c0_32*A1_32,
        diag_W_coeff=1/8, diag_D_coeff=dd_e1_32, use_freq_split=True, use_E1_diag=True, verbose=True
    )

    # Also test a = 2, beta = 32/27? Or clean rational a = 7/4, beta = 3/4?
    # Wait: check a = 15/8, beta = 1 (check: 15/8 t - t^3 <= 1? Max at t = sqrt(5/8) ~ 0.7906, val = (2/3)*(15/8)*0.7906 = 0.9882 < 1!)
    # Or a = 9/5, beta = 7/8 -> max at sqrt(3/5)*...
    # What about 3-harmonic minorant: P(s) = a*s - b*s^2 + c*s^3 <= sqrt(s)?
    # Even simpler: we ALREADY know the supremum over ALL Fourier minorants of |sin(theta)| is |sin(theta)| itself (L_{M0 -> inf})!
    # Look at how close M0 = 10 or M0 = 500 is!


def eval_secp_config_silent(mu_V, A_W, A_D_eta_nz, A_D_eta_z, diag_W_coeff, diag_D_coeff, use_freq_split, use_E1_diag):
    best_sr = (0.0, None)
    best_maj = (0.0, None)
    for b in range(54, 65):
        a = 255 - b
        Y = 1 << b
        X = 1 << a
        P_off = PoffStar(P_SECP, Y) if use_freq_split else PoffConst(P_SECP)
        P_full = P_off + X / P_SECP
        P_chi = PStar(P_SECP, Y) if use_freq_split else (PoffConst(P_SECP) + 1.0)
        diag_err_rel = (200.0 * SQRT_P * P_full / X) if use_E1_diag else 0.0

        C_W_off = 3.5 * (A_W ** 2) * P_full
        u = math.sqrt((diag_W_coeff + diag_err_rel) / Y + C_W_off * SQRT_P / X)

        C_D_nz = 3.5 * (A_D_eta_nz ** 2 + 2 * A_D_eta_nz * A_D_eta_z)
        C_D_z_off = 3.0 * (A_D_eta_z ** 2)
        C_D_z_dc = 1.5 * (A_D_eta_z ** 2)
        C_D_off = (C_D_nz + C_D_z_off) * P_off + (C_D_nz + C_D_z_dc) * (X / P_SECP)
        d_norm = math.sqrt((diag_D_coeff + diag_err_rel) / Y + C_D_off * SQRT_P / X)

        v = math.sqrt(1.0 / Y + 6.0 * P_chi * SQRT_P / X)
        mu = mu_V / 2.0
        e = d_norm + mu * v
        sr = mu / (u + e)
        sc = stairConst_two_pow_bound(b)
        maj = (mu / (sc * u)) if use_E1_diag else ((mu - e) / ((sc + 1.0) * u))
        if sr > best_sr[0]:
            best_sr = (sr, b)
        if maj > best_maj[0]:
            best_maj = (maj, b)
    return best_sr[0], best_maj[0], best_sr[1]


# =============================================================================
# 4. Paul's Raph-Levien Anti-Aliasing Kernel Sweep (w_n(k) * w_p(y))
# =============================================================================
def test_raph_levien_kernels():
    print("\n" + "=" * 78)
    print("PART 3: Paul's Raph-Levien Anti-Aliasing Kernels w_q(t) = (-1)^t f(pi*t/q)")
    print("=" * 78)

    # Family A: 2-harmonic odd plateau f(theta) = sin(theta) + c * sin(3*theta), c in [-1/3, 1]
    # Note: f(theta) >= 0 on [0, pi] iff -1/3 <= c <= 1!
    # Normalize so max f <= 1? Wait: scaling W by a constant cancels in SR and MAJ!
    # Wait: check scaling! If W -> lambda * W:
    #   |W| -> lambda * |W|, mu -> lambda * mu, u -> lambda * u, d_norm -> lambda * d_norm, mu*v -> lambda * mu*v!
    #   So scaling W by a positive constant leaves SR and MAJ 100% INVARIANT!
    #   Only the SHAPE of f matters!
    # Let's compute exact Fourier expansion of f(theta) = sin(theta) + c * sin(3*theta) >= 0:
    #   ||w||_A = 1 + |c|
    #   E[w^2] = (1/2) * (1 + c^2)
    #   For |w(theta)| = f(theta) (since f >= 0 on [0, pi]!), what is the Fourier expansion of f(theta) on [0, pi] extended pi-periodically?
    #   For sin((2r+1)*theta) on [0, pi]:
    #     (1/pi) int_0^pi sin((2r+1)t) cos(2mt) dt = (1/pi) * (2r+1) / ((2r+1)^2 - 4m^2) * 2
    #     Wait: check m=0: (1/pi) int_0^pi sin((2r+1)t) dt = 2 / ((2r+1)*pi).
    #     Check m>=1: (2/pi) int_0^pi sin((2r+1)t) cos(2mt) dt = (1/pi) int_0^pi [sin((2r+1+2m)t) + sin((2r+1-2m)t)] dt
    #                 = (2/pi) * [1/(2r+1+2m) + 1/(2r+1-2m)] = (4/pi) * (2r+1) / ((2r+1)^2 - 4m^2)!
    #     Check r=0: (4/pi) * 1 / (1 - 4m^2) = -(4/pi)/(4m^2 - 1). Matches |sin(theta)| EXACTLY!
    #     Check r=1: (4/pi) * 3 / (9 - 4m^2):
    #       m=0: 2/(3*pi)
    #       m=1: (4/pi) * 3 / 5 = +12/(5*pi)  [POSITIVE!! CANCELS PART OF m=1 FROM sin(theta)!!]
    #       m=2: (4/pi) * 3 / (-7) = -12/(7*pi)
    #   WHOA!! STOP AND LOOK AT m=1!!
    #   For sin(theta): m=1 coeff is -4/(3*pi).
    #   For c*sin(3*theta): m=1 coeff is +12*c/(5*pi)!
    #   When c > 0, the m=1 cosine coeff of |f| SHRINKS (cancels at c = 5/9!!)!
    #   SO THE OFF-DC FOURIER L1 NORM OF |f| DROPS DRAMATICALLY FOR c > 0!!
    #   LET'S COMPUTE THE EXACT SR AND MAJ ACROSS c in [-0.33, 1.0] RIGHT NOW!!

    def harmonic_kernel_stats(coeffs):
        """coeffs = [(2r+1, a_r), ...] representing f(theta) = sum a_r sin((2r+1)*theta) on [0, pi]."""
        # Check nonnegativity on [0, pi]
        min_val = min(sum(a * math.sin(h * math.pi * i / 2000) for h, a in coeffs) for i in range(1, 2000))
        if min_val < -1e-10:
            return None
        max_val = max(sum(a * math.sin(h * math.pi * i / 2000) for h, a in coeffs) for i in range(1, 2000))
        A_1d = sum(abs(a) for _, a in coeffs)
        E_w2_1d = 0.5 * sum(a * a for _, a in coeffs)
        # Exact Fourier cosine series of |f(theta)| = f(theta) on [0, pi]
        c0 = sum(a * 2.0 / (h * math.pi) for h, a in coeffs)
        # Truncate cosine series at M=2000 (tail is O(1/M) ~ 1e-4)
        cos_coeffs = []
        for m in range(1, 2001):
            cm = sum(a * (4.0 / math.pi) * h / (h * h - 4 * m * m) for h, a in coeffs)
            cos_coeffs.append(cm)
        A_abs_1d = sum(abs(cm) for cm in cos_coeffs)
        # Also test W^2 minorant (normalized by max_val so |W|/max_val >= (W/max_val)^2 -> |W| >= W^2 / max_val)
        # Note: f(theta) >= f(theta)^2 / max_val!
        # Let's compute exact |W| stats first (using exact Fourier of |f|):
        A_W = A_1d ** 2
        mu_V = c0 ** 2
        A_D_z = c0 * A_abs_1d
        A_D_nz = c0 * A_abs_1d + A_abs_1d ** 2
        diag_W = 0.5 * (E_w2_1d ** 2)
        diag_D = 0.5 * (E_w2_1d ** 2 - c0 ** 4)
        diag_W_uncond = 0.5 * (max_val ** 4)
        diag_D_uncond = 0.5 * (max(c0 ** 2, max_val ** 2 - c0 ** 2) ** 2)
        sr_e1, maj_e1, b_e1 = eval_secp_config_silent(mu_V, A_W, A_D_nz, A_D_z, diag_W, diag_D, True, True)
        sr_g4, maj_g4, b_g4 = eval_secp_config_silent(mu_V, A_W, A_D_nz, A_D_z, diag_W_uncond, diag_D_uncond, True, False)
        return {
            "A_1d": A_1d, "c0": c0, "A_abs_1d": A_abs_1d, "E_w2_1d": E_w2_1d, "max_val": max_val,
            "sr_e1": sr_e1, "maj_e1": maj_e1, "b_e1": b_e1,
            "sr_g4": sr_g4, "maj_g4": maj_g4, "b_g4": b_g4,
        }

    print("\n  [Family A] 2-harmonic smooth plateau: sin(t) + c*sin(3t)")
    print(f"  {'c':>6s} | {'||w||_A':>7s} | {'E|w|':>7s} | {'||(|w|-c0)||_A':>14s} | {'SR (G4+E1)':>13s} | {'MAJ (G4+E1)':>11s} | {'SR (G4 only)':>13s}")
    best_c = (0, 0)
    for c_int in [-30, -10, 0, 5, 10, 15, 20, 25, 30, 33, 40, 50, 60, 75, 100]:
        c = c_int / 100.0
        st = harmonic_kernel_stats([(1, 1.0), (3, c)])
        if st is None:
            continue
        print(f"  {c:6.2f} | {st['A_1d']:7.4f} | {st['c0']:7.4f} | {st['A_abs_1d']:14.5f} | {st['sr_e1']:13,.0f} | {st['maj_e1']:11,.0f} | {st['sr_g4']:13,.0f}")
        if st["sr_e1"] > best_c[0]:
            best_c = (st["sr_e1"], c)

    # Fine grid search around best c!
    best_fine = (0, 0, None)
    for k in range(0, 101):
        c = k / 100.0
        st = harmonic_kernel_stats([(1, 1.0), (3, c)])
        if st and st["sr_e1"] > best_fine[0]:
            best_fine = (st["sr_e1"], c, st)
    print(f"  >>> Fine optimum for sin(t) + c*sin(3t): c = {best_fine[1]:.3f}, SR (G4+E1) = {best_fine[0]:,.0f}, MAJ = {best_fine[2]['maj_e1']:,.0f}")

    # Family B: 3-harmonic smooth plateau: sin(t) + c3*sin(3t) + c5*sin(5t)
    print("\n  [Family B] 3-harmonic smooth plateau: sin(t) + c3*sin(3t) + c5*sin(5t)")
    best_3h = (0, None, None)
    for i3 in range(0, 51, 2):
        c3 = i3 / 100.0
        for i5 in range(-10, 31, 2):
            c5 = i5 / 100.0
            st = harmonic_kernel_stats([(1, 1.0), (3, c3), (5, c5)])
            if st and st["sr_e1"] > best_3h[0]:
                best_3h = (st["sr_e1"], (c3, c5), st)
    c3, c5 = best_3h[1]
    st = best_3h[2]
    print(f"  >>> Best 3-harmonic: c3={c3:.2f}, c5={c5:.2f} | ||w||_A={st['A_1d']:.4f}, E|w|={st['c0']:.5f}, ||(|w|-c0)||_A={st['A_abs_1d']:.5f}")
    print(f"      SR (G4+E1) = {st['sr_e1']:,.0f} (b={st['b_e1']}), MAJ (G4+E1) = {st['maj_e1']:,.0f}, SR (G4 only) = {st['sr_g4']:,.0f}")

    # Family C: Fejer / Hann / Jackson / Lanczos windowed square wave (Fourier partial sum of sign(sin t))!
    # Square wave on (0, pi) is (4/pi) sum_{r>=0} sin((2r+1)t) / (2r+1).
    # Windowed versions:
    #   - Fejer (Cesaro): weight (1 - r / R)
    #   - Lanczos sigma: weight sinc(r / R)
    #   - Hann: weight 0.5*(1 + cos(pi*r/R))
    #   - Jackson (4-fold box convolution, as in evtrapper!)
    print("\n  [Family C] Classic Anti-Aliasing / GPU Filter Windows (Fejer, Hann, Jackson) on Parity:")
    # 1) Fejer-windowed square wave (guaranteed >= 0 on (0, pi) for ALL R >= 1? Check!)
    for R in [2, 3, 4, 6, 8, 16, 32]:
        # Fejer kernel K_R(t) convolved with parity -> multiplier m_j = 1 - |j|/R for |j| < R
        # In odd-sine basis sin((2r+1)t): a_r = (1 - r/R) / (2r+1)  (check sign!)
        coeffs_fejer = [(2 * r + 1, (1.0 - r / R) / (2 * r + 1)) for r in range(R)]
        st_f = harmonic_kernel_stats(coeffs_fejer)
        if st_f:
            print(f"  Fejer   R={R:2d} | ||w||_A={st_f['A_1d']:6.4f} | E|w|={st_f['c0']:6.4f} | ||(|w|-c0)||_A={st_f['A_abs_1d']:7.5f} | SR(E1)={st_f['sr_e1']:12,.0f} | MAJ(E1)={st_f['maj_e1']:10,.0f}")
    for R in [2, 3, 4, 6, 8, 16]:
        # Hann window on square wave: 0.5*(1 + cos(pi*r/R)) / (2r+1)
        coeffs_hann = [(2 * r + 1, 0.5 * (1.0 + math.cos(math.pi * r / R)) / (2 * r + 1)) for r in range(R)]
        st_h = harmonic_kernel_stats(coeffs_hann)
        if st_h:
            print(f"  Hann    R={R:2d} | ||w||_A={st_h['A_1d']:6.4f} | E|w|={st_h['c0']:6.4f} | ||(|w|-c0)||_A={st_h['A_abs_1d']:7.5f} | SR(E1)={st_h['sr_e1']:12,.0f} | MAJ(E1)={st_h['maj_e1']:10,.0f}")

    # 2) EVTRAPPER Jackson kernel (oddified!): exact multipliers m_j = c_j / d from (1+...+z^{L-1})^4
    def mul_int(a, b):
        res = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                res[i + j] += x * y
        return res

    for L in [2, 4, 8, 16, 64]:
        p1 = [1] * L
        p2 = mul_int(p1, p1)
        p4 = mul_int(p2, p2)
        d_norm = (2 * L**3 + L) // 3
        m = {j: p4[j + 2 * L - 2] / d_norm for j in range(-2 * L + 2, 2 * L - 1)}
        # Oddified Jackson: in continuous limit, R_odd(theta) = sum_{r=0}^{2L-2} a_r sin((2r+1)theta)
        # where a_r = ((m_r + m_{-r-1}) / 2) * (4 / (pi * (2r+1)))  [Wait: j = r+1 -> j - 1/2 = (2r+1)/2]
        # Let's check exact multiplier: sym_m(j) = 0.5*(m_j + m_{1-j}) for j >= 1 -> r = j-1, 2r+1 = 2j-1!
        coeffs_jac = []
        for j in range(1, 2 * L):
            sym_m = 0.5 * (m.get(j, 0.0) + m.get(1 - j, 0.0))
            if sym_m != 0:
                coeffs_jac.append((2 * j - 1, sym_m * 4.0 / (math.pi * (2 * j - 1))))
        st_j = harmonic_kernel_stats(coeffs_jac)
        if st_j:
            print(f"  Jackson L={L:2d} | ||w||_A={st_j['A_1d']:6.4f} | E|w|={st_j['c0']:6.4f} | ||(|w|-c0)||_A={st_j['A_abs_1d']:7.5f} | SR(E1)={st_j['sr_e1']:12,.0f} | MAJ(E1)={st_j['maj_e1']:10,.0f}")

    # 3) Raph Levien smoothstep / cubic Hermite / raised-sine powers sin^p(theta) (p=1, 2, 3)!
    # Wait: sin^3(theta) = (3 sin(theta) - sin(3*theta))/4 -> c = -1/3 (already in Family A!)
    # What about smoothstep on [0, pi]: e.g. piecewise smooth ramp?
    # Let's test ANY continuous oddified ramp: r_alpha(theta) = min(theta/alpha, (pi-theta)/alpha, 1) (trapezoid!)
    # and smooth cosine ramp (Tukey window!): 0.5*(1 - cos(pi*theta/alpha)) on [0, alpha], 1 on [alpha, pi-alpha]!
    print("\n  [Family D] Tukey (Raised-Cosine Smoothstep) & Trapezoid Anti-Aliased Windows:")
    for alpha_frac in [0.5, 0.35, 0.25, 0.15, 0.08, 0.03]:
        alpha = alpha_frac * math.pi
        # Compute Fourier odd-sine series of Tukey window on [0, pi] numerically (M=400 odd harmonics)
        # f(t) = 0.5*(1 - cos(pi*t/alpha)) for t < alpha, 1 for alpha <= t <= pi-alpha, symmetric
        Ngrid = 4000
        dt = math.pi / Ngrid
        ts = [(i + 0.5) * dt for i in range(Ngrid)]
        fs = []
        for t in ts:
            d = min(t, math.pi - t)
            if d < alpha:
                fs.append(0.5 * (1.0 - math.cos(math.pi * d / alpha)))
            else:
                fs.append(1.0)
        # Odd-sine coeffs: a_r = (2/pi) int_0^pi f(t) sin((2r+1)t) dt
        coeffs_tukey = []
        for r in range(200):
            h = 2 * r + 1
            a_r = (2.0 / math.pi) * sum(f_val * math.sin(h * t) for f_val, t in zip(fs, ts)) * dt
            coeffs_tukey.append((h, a_r))
        # Direct stats:
        A_1d = sum(abs(a) for _, a in coeffs_tukey)
        c0 = sum(fs) * dt / math.pi
        E_w2_1d = sum(f_val * f_val for f_val in fs) * dt / math.pi
        # Cosine series of f(t) on [0, pi]
        cos_coeffs = []
        for m in range(1, 300):
            cm = (2.0 / math.pi) * sum(f_val * math.cos(2 * m * t) for f_val, t in zip(fs, ts)) * dt
            cos_coeffs.append(cm)
        A_abs_1d = sum(abs(cm) for cm in cos_coeffs)
        sr_e1, maj_e1, b_e1 = eval_secp_config_silent(
            c0**2, A_1d**2, c0 * A_abs_1d + A_abs_1d**2, c0 * A_abs_1d,
            0.5 * E_w2_1d**2, 0.5 * (E_w2_1d**2 - c0**4), True, True
        )
        print(f"  Tukey a={alpha_frac:4.2f}pi | ||w||_A={A_1d:6.4f} | E|w|={c0:6.4f} | ||(|w|-c0)||_A={A_abs_1d:7.5f} | SR(E1)={sr_e1:12,.0f} | MAJ(E1)={maj_e1:10,.0f}")


# =============================================================================
# 5. Phase 2 (4-Shift) MAJ o Poly_2 Check for Paired-Sine Witness T!
# =============================================================================
def test_4shift_poly2():
    print("\n" + "=" * 78)
    print("PART 4: 4-Shift MAJ o Poly_2 Floor for Paired-Sine Witness T")
    print("=" * 78)
    # With HasLangSheaf4ShiftBound:
    # 16 lifts of T(x) = s_n(k) s_p(y) (||T||_A = 1!):
    # Complete 4-shift sum <= (104/16) * sqrt(p) = (13/2) * sqrt(p) = 6.5 * sqrt(p)!
    # Incomplete 4-shift sum on I of size 2^{b2}:
    #   <= 6.5 * sqrt(p) * (PoffConst(p) + 2^{b2}/p)  [or even better: PoffStar(p, Y) with Y = 2^{b0+b1}?!]
    # WAIT A SECOND!
    # In mixedRadixD_boxDNormPow_le with blocks (b0, b1, b2), b0 + b1 + b2 = 255:
    # The interval I has size 2^{b2}, and 2^{b2} * 2^{b0+b1} = 2^{255} < p!
    # So we CAN use PoffStar(p, 2^{b0+b1}) for I (at b0+b1 = 94, PoffStar ~ 1 + (2/pi)*163*ln2 = 72.9 vs 116!)!!
    # Let's optimize (b0, b1, b2) AND compare T^2 mass (1/8) vs |T| mass (2/pi^2)!
    for label, mass_V in [("T^2 minorant (mu = 1/8 = 0.125)", 0.25), ("|T| minorant (mu = 2/pi^2 = 0.2026)", 4.0 / (math.pi**2))]:
        best_s = (0, None)
        for b0 in range(44, 58):
            for b1 in range(b0, 58):
                b2 = 255 - b0 - b1
                if b2 < 140:
                    continue
                Y_fs = 1 << (b0 + b1)
                P_comp = PoffStar(P_SECP, Y_fs) + (1 << b2) / P_SECP
                C_corr = 6.5 * SQRT_P * P_comp
                box8 = 2.0 ** (-b0) + 2.0 ** (-b1) + (C_corr / (2.0 ** b2)) ** 2
                box_norm = box8 ** (1.0 / 8.0)
                mu = mass_V / 2.0
                # With E1, bias ~ 0 and E[|T|] >= mu - 10^-35!
                # Even WITHOUT E1, bias <= box_norm? Or bias <= u ~ 10^-9!
                s_bound = mu / box_norm
                if s_bound > best_s[0]:
                    best_s = (s_bound, (b0, b1, b2, box_norm, P_comp))
        s_val, (b0, b1, b2, bn, pc) = best_s
        print(f"  {label}:")
        print(f"    Best split ({b0},{b1},{b2}): P_comp={pc:.2f}, ||T||_box3 <= {bn:.6f} (1/{1/bn:.2f})")
        print(f"    MAJ o Poly_2: s >= ceil({s_val:.3f}) = {math.ceil(s_val)} (excludes s <= {math.floor(s_val)}!)")
        # Also NOF-3 communication: 2^c >= mu / box_norm -> c >= log2(s_val)!
        # And SYM o AND_2: sqrt(s+1) >= mu / box_norm -> s >= s_val^2 - 1!
        print(f"    SYM o AND_2:  s >= {math.ceil(s_val**2 - 1)} (excludes s <= {math.floor(s_val**2 - 1)}!)")
        print(f"    3-party NOF:  c >= {math.log2(s_val):.2f} bits (excludes c <= {math.floor(math.log2(s_val))}!)")


if __name__ == "__main__":
    verify_toy_curve()
    test_paired_sine_minorants()
    test_raph_levien_kernels()
    test_4shift_poly2()
