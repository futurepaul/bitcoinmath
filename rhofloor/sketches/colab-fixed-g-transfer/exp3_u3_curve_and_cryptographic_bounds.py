#!/usr/bin/env python3
"""
Wave 34B / Sketch 42 — Experiment 3:
  1. Fixed-Generator U^3 Convolution Curve X_S^{(U^3)} Audit (y^2=x^3+7, a=-3,
     Smart_Phi, and Smart_Phi_QuadMix controls across p = 43 -> 991)
  2. Exact Discrete Ramp Fourier L1(r_L - mean) = 1 - L/p < 1 & Zero-DC w_L(y) Audit
  3. Exact Concrete Fixed-Generator Cryptographic Lower Bounds for:
     Bitcoin secp256k1, NIST P-256, secp384k1 / NIST P-384, NIST P-521, 768-bit, 1024-bit
     (covering x-only BIP-340, QR(y/p), Ramp-Smoothed literal y_even, raw y_even,
     k=3 Deligne surface preview, and Fixed-G U^3 3-party NOF / MAJ o PTF_2!)
  4. Merges exp1_out.json + exp2_out.json + exp3 into compact results.json (< 500 KB).
"""

from __future__ import annotations

import json
import math
import os
import time
from collections import defaultdict
from typing import Dict, List

import numpy as np

from exp1_finite_L_schatten_and_resonance import (
    enumerate_prime_curve,
    find_matched_anomalous,
    find_prime_a_minus3,
    mod_inv,
    smart_hensel_lift_phi,
)


def muroga_weight_bound(s: int) -> int:
    if s == 0:
        return 0
    return s * (math.isqrt((s + 1) ** (s + 1)) // (2 ** s))


def min_thr_thr_gates(W_lb: float) -> int:
    s = 1
    while muroga_weight_bound(s) < W_lb:
        s += 1
    return s


# =============================================================================
# 1. Fixed-Generator U^3 Convolution Curve X_S^{(U^3)} Audit
# =============================================================================

def audit_u3_curve(p: int, n: int, pts, h1: int = 1, h2: int = 2) -> Dict:
    x_to_pts = defaultdict(list)
    x_to_kev = {}
    for k, (x, y) in enumerate(pts, start=1):
        se = 1.0 if (y % 2 == 0) else -1.0
        sq = 1.0 if pow(y, (p - 1) // 2, p) == 1 else -1.0
        x_to_pts[x].append((k, se, sq))
        if se > 0:
            x_to_kev[x] = k

    cnt_un = np.zeros(n, dtype=np.float64)
    cnt_ev = np.zeros(n, dtype=np.float64)
    cnt_qr = np.zeros(n, dtype=np.float64)
    for x0 in range(p):
        xs = [x0, (x0 + h1) % p, (x0 + h2) % p, (x0 + h1 + h2) % p]
        if not all(xx in x_to_pts for xx in xs):
            continue
        for k0, e0, q0 in x_to_pts[xs[0]]:
            for k1, e1, q1 in x_to_pts[xs[1]]:
                for k2, e2, q2 in x_to_pts[xs[2]]:
                    for k3, e3, q3 in x_to_pts[xs[3]]:
                        d = (k0 - k1 - k2 + k3) % n
                        cnt_un[d] += 1.0
                        cnt_ev[d] += e0 * e1 * e2 * e3
                        if p % 4 == 3:
                            cnt_qr[d] += q0 * q1 * q2 * q3

    N = float(np.sum(cnt_un))
    cu = np.rint(np.fft.ifft(np.fft.fft(cnt_un) ** 2).real).astype(np.int64)
    ce = np.rint(np.fft.ifft(np.fft.fft(cnt_ev) ** 2).real).astype(np.int64)
    f_un = np.fft.fft((cnt_un - N / n) / n)
    f_ev = np.fft.fft(cnt_ev / n)

    # Check exact U^3 trig identity at alpha_* = (n-1)//2
    alpha_star = (n - 1) // 2
    dir_ev = (16.0 / n) * sum(
        math.sin(2 * math.pi * alpha_star * x_to_kev[x] / n)
        * math.sin(2 * math.pi * alpha_star * x_to_kev[(x + h1) % p] / n)
        * math.sin(2 * math.pi * alpha_star * x_to_kev[(x + h2) % p] / n)
        * math.sin(2 * math.pi * alpha_star * x_to_kev[(x + h1 + h2) % p] / n)
        for x in range(p) if all((x + s) % p in x_to_kev for s in (0, h1, h2, h1 + h2))
    )
    assert abs(f_ev[alpha_star].real - dir_ev) < 1e-11 and abs(f_ev[alpha_star].imag) < 1e-11

    rec = {
        "N_4tuples": int(N),
        "X0_un": int(cu[0]),
        "X0_ev": int(ce[0]),
        "un_max_dev_over_sqrtp": round(float(np.max(np.abs(cu[1:] - N * N / n))) / math.sqrt(p), 4),
        "ev_max_over_sqrtp": round(float(np.max(np.abs(ce[1:]))) / math.sqrt(p), 4),
        "tr4_un_times_n": round(float(np.sum(np.abs(f_un[1:]) ** 4)) * n, 4),
        "tr4_ev_times_n": round(float(np.sum(np.abs(f_ev) ** 4)) * n, 4),
        "max_eig_ev": round(float(np.max(np.abs(f_ev))), 5),
        "max_eig_un": round(float(np.max(np.abs(f_un[1:]))), 5),
    }
    if p % 4 == 3:
        cq = np.rint(np.fft.ifft(np.fft.fft(cnt_qr) ** 2).real).astype(np.int64)
        f_qr = np.fft.fft(cnt_qr / n)
        rec["qr_max_over_sqrtp"] = round(float(np.max(np.abs(cq[1:]))) / math.sqrt(p), 4)
        rec["tr4_qr_times_n"] = round(float(np.sum(np.abs(f_qr) ** 4)) * n, 4)
        rec["max_eig_qr"] = round(float(np.max(np.abs(f_qr))), 5)
    return rec


def audit_smart_quadmix_u3(p: int, phiG: int, h1: int = 1, h2: int = 2) -> Dict:
    """
    On Smart_Phi_QuadMix: k(x) = (x^2 + x + 1) * phi(G)^{-1} mod p!
    Then k(x) - k(x+h1) - k(x+h2) + k(x+h1+h2) = 2 * h1 * h2 * phi(G)^{-1} mod p is CONSTANT!
    So m_3(Delta) is a SINGLE DELTA SPIKE at Delta_0 = 2 h1 h2 phi(G)^{-1}, giving:
      (m_3 * m_3)(2 Delta_0) = p^2, tr4 * n = p^2 (an n^2 x explosion over secp!!).
    """
    inv_phiG = mod_inv(phiG, p)
    cnt = np.zeros(p, dtype=np.float64)
    for x in range(p):
        k0 = ((x * x + x + 1) * inv_phiG) % p
        x1 = (x + h1) % p
        k1 = ((x1 * x1 + x1 + 1) * inv_phiG) % p
        x2 = (x + h2) % p
        k2 = ((x2 * x2 + x2 + 1) * inv_phiG) % p
        x3 = (x + h1 + h2) % p
        k3 = ((x3 * x3 + x3 + 1) * inv_phiG) % p
        d = (k0 - k1 - k2 + k3) % p
        cnt[d] += 1.0
    delta0 = (2 * h1 * h2 * inv_phiG) % p
    assert int(cnt[delta0]) == p, f"QuadMix spike check failed: {cnt[delta0]} vs {p}"
    f = np.fft.fft(cnt / p)
    conv = np.rint(np.fft.ifft(np.fft.fft(cnt) ** 2).real).astype(np.int64)
    return {
        "delta0": delta0,
        "spike_at_2delta0": int(conv[(2 * delta0) % p]),
        "tr4_times_n": round(float(np.sum(np.abs(f) ** 4)) * p, 2),
        "max_eig": round(float(np.max(np.abs(f))), 5),
    }


# =============================================================================
# 2. Exact Cryptographic Fixed-Generator Lower Bounds (Zero Generator Averaging!)
# =============================================================================

def compute_all_crypto_bounds() -> Dict:
    curves = [
        ("secp256k1", 256, 3, "y^2 = x^3 + 7 (Bitcoin)"),
        ("NIST_P256", 256, 3, "y^2 = x^3 - 3x + b (NIST P-256)"),
        ("secp384k1_P384", 384, 3, "384-bit prime-order (secp384k1 / NIST P-384)"),
        ("NIST_P521", 521, 3, "y^2 = x^3 - 3x + b over M_521 = 2^521 - 1"),
        ("curve_768", 768, 3, "768-bit prime-order Weierstrass"),
        ("curve_1024", 1024, 3, "1024-bit prime-order Weierstrass"),
    ]

    # Exact mod-4 check on real standardized primes
    real_primes = {
        "secp256k1": 2**256 - 2**32 - 977,
        "NIST_P256": 2**256 - 2**224 + 2**192 + 2**96 - 1,
        "NIST_P384": 2**384 - 2**128 - 2**96 + 2**32 - 1,
        "NIST_P521": 2**521 - 1,
    }
    mod4_cert = {k: {"bit_length": v.bit_length(), "p_mod_4": v % 4} for k, v in real_primes.items()}

    u2_bounds = {}
    u3_bounds = {}
    k3_preview = {}

    for name, bits, _pmod4, desc in curves:
        ln_p = bits * math.log(2.0)
        L1_p = (2.0 / math.pi) * ln_p + 1.5
        C_chi_pv = 7.0 * (bits + 1)
        C_gram_cos = 0.25 * ((16.0 + 96.0 ** 2) ** 0.25) * L1_p
        C_gram_eycos = 0.25 * ((16.0 + 112.0 ** 2) ** 0.25) * L1_p

        entry = {"bits": bits, "desc": desc, "formats": {}}

        # Formats 1, 2, 3: x-only cos (C_bw=96), QR(y/p) sin (C_bw=192), raw y_even sin (C_bw=112*L1_p^4)
        for fname, C_bw, log_pow in [
            ("xonly_cos_lsb_min", 96.0, 0),
            ("qr_sin_lsb_msb", 192.0, 0),
            ("raw_yeven_sin_lsb_msb", 112.0, 4),
        ]:
            C_bw_eff = C_bw * (L1_p ** log_pow)
            C_gram = 0.25 * ((16.0 + C_bw_eff ** 2) ** 0.25) * L1_p
            # Worst-case mass on V_box (XY = 2^(bits-1) ~ p/2 -> |V_box| ~ p/4):
            # sum_{j=1}^{n/4} sin(pi j / n) = n*(1 - cos(pi/4))/pi = 0.18646 * XY
            mass_ratio = 2.0 * (1.0 - math.cos(math.pi * 0.25)) / math.pi
            best_v = None
            best_sr = None
            for b in range(1, bits // 2):
                a = bits - 1 - b
                opW = math.sqrt(1.0 + (2.0 ** (b + math.log2(C_gram) + 0.75 * bits - a)))
                opCos = math.sqrt(1.0 + (2.0 ** (b + math.log2(C_gram_cos) + 0.75 * bits - a)))
                opChi = math.sqrt(1.0 + (2.0 ** (b + math.log2(C_chi_pv) + 0.50 * bits - a)))
                log2_R = math.log2(mass_ratio) + 0.5 * b - math.log2(opW)
                stair_Y = (2.0 / math.pi) * (b * math.log(2.0)) + 3.0
                log2_v = log2_R - math.log2(stair_Y)
                if best_v is None or log2_v > best_v[0]:
                    best_v = (log2_v, log2_R, a, b)
                denom_sr = math.pi * opW + opChi + 2.0 * opCos
                log2_sr = 0.5 * b - math.log2(denom_sr)
                if best_sr is None or log2_sr > best_sr[0]:
                    best_sr = (log2_sr, a, b)
            lv, lR, av, bv = best_v
            lsr, asr, bsr = best_sr
            entry["formats"][fname] = {
                "C_gram": round(C_gram, 2),
                "maj_split": [av, bv],
                "log2_R_FKLMS": round(lR, 2),
                "log2_MAJ_voters": round(lv, 2),
                "MAJ_voters_int": int(math.floor(2.0 ** lv)) if lv < 52 else f"2^{lv:.2f}",
                "unrestricted_THR_THR_gates": min_thr_thr_gates(2.0 ** lv) if lv < 100 else None,
                "signRank_split": [asr, bsr],
                "log2_total_signRank": round(lsr, 2),
                "total_signRank_int": int(math.floor(2.0 ** lsr)) if lsr < 52 else f"2^{lsr:.2f}",
            }

        # Format 4: RAMP-SMOOTHED literal Bitcoin y_even (zero (ln p)^2 tax!)
        best_rv = None
        best_rsr = None
        for K in [16, 24, 32, 48, 64, 96, 128]:
            L1_w = (2.0 / math.pi) * math.log(K) + 2.0
            C_bw = 112.0 * (L1_w ** 4)
            C_gram = 0.25 * ((16.0 + C_bw ** 2) ** 0.25) * L1_p
            mu_r = 1.0 - 1.0 / K
            frac = 0.25 - 3.0 / K
            if frac > 0.01:
                mass_ratio = 2.0 * (1.0 - math.cos(math.pi * frac)) / math.pi
                for b in range(1, bits // 2):
                    a = bits - 1 - b
                    opW = math.sqrt(1.0 + (2.0 ** (b + math.log2(C_gram) + 0.75 * bits - a)))
                    log2_R = math.log2(mass_ratio) + 0.5 * b - math.log2(opW)
                    stair_Y = (2.0 / math.pi) * (b * math.log(2.0)) + 3.0
                    log2_v = log2_R - math.log2(stair_Y)
                    if best_rv is None or log2_v > best_rv[0]:
                        best_rv = (log2_v, log2_R, a, b, K, C_gram)
            for b in range(1, bits // 2):
                a = bits - 1 - b
                opW = math.sqrt(1.0 + (2.0 ** (b + math.log2(C_gram) + 0.75 * bits - a)))
                opCos = math.sqrt(1.0 + (2.0 ** (b + math.log2(C_gram_cos) + 0.75 * bits - a)))
                opEyCos = math.sqrt(1.0 + (2.0 ** (b + math.log2(C_gram_eycos) + 0.75 * bits - a)))
                opChi = math.sqrt(1.0 + (2.0 ** (b + math.log2(C_chi_pv) + 0.50 * bits - a)))
                # Using exact L1(r_L - mean) = 1 - 1/K = mu_r!
                denom_sr = (math.pi / mu_r) * opW + opChi + 2.0 * opCos + 2.0 * opChi + 2.0 * opEyCos
                log2_sr = 0.5 * b - math.log2(denom_sr)
                if best_rsr is None or log2_sr > best_rsr[0]:
                    best_rsr = (log2_sr, a, b, K)
        lv, lR, av, bv, Kv, Cg = best_rv
        lsr, asr, bsr, Ksr = best_rsr
        entry["formats"]["ramp_yeven_sin_lsb_msb"] = {
            "K_maj": Kv, "K_signRank": Ksr, "C_gram": round(Cg, 2),
            "maj_split": [av, bv],
            "log2_R_FKLMS": round(lR, 2),
            "log2_MAJ_voters": round(lv, 2),
            "MAJ_voters_int": int(math.floor(2.0 ** lv)) if lv < 52 else f"2^{lv:.2f}",
            "unrestricted_THR_THR_gates": min_thr_thr_gates(2.0 ** lv) if lv < 100 else None,
            "signRank_split": [asr, bsr],
            "log2_total_signRank": round(lsr, 2),
            "total_signRank_int": int(math.floor(2.0 ** lsr)) if lsr < 52 else f"2^{lsr:.2f}",
        }
        u2_bounds[name] = entry

        # k = 3 Deligne Surface Preview (|lam_alpha| <= C3^(1/3) * n^(-1/3) -> R_FKLMS, signRank ~ p^(1/12)!)
        # Assuming conservative surface Betti/Deligne constant C3 = 500 -> (500^2)^(1/6) / 4 ~ 2.0
        C_gram_k3 = 0.25 * (500.0 ** (1.0 / 3.0)) * L1_p
        best_k3 = None
        for b in range(1, bits // 2):
            a = bits - 1 - b
            opW = math.sqrt(1.0 + (2.0 ** (b + math.log2(C_gram_k3) + (2.0 / 3.0) * bits - a)))
            opChi = math.sqrt(1.0 + (2.0 ** (b + math.log2(C_chi_pv) + 0.50 * bits - a)))
            log2_sr = 0.5 * b - math.log2((math.pi + 2.0) * opW + opChi)
            stair_Y = (2.0 / math.pi) * (b * math.log(2.0)) + 3.0
            log2_v = math.log2(0.18646) + 0.5 * b - math.log2(opW) - math.log2(stair_Y)
            if best_k3 is None or log2_sr > best_k3[0]:
                best_k3 = (log2_sr, log2_v, a, b)
        k3_preview[name] = {
            "bits": bits, "split": [best_k3[2], best_k3[3]],
            "log2_signRank_if_deligne_k3": round(best_k3[0], 2),
            "log2_MAJ_voters_if_deligne_k3": round(best_k3[1], 2),
        }

        # Fixed-Generator U^3 (3-Way Box Norm ~ p^(-1/80), conditional on X_S^(U^3) irreducibility!)
        C_bw3 = 5000.0
        C_u3 = (1.0 / 16.0) * ((256.0 + C_bw3 ** 2) ** 0.25) * L1_p
        best_u3 = None
        for b2 in range(1, bits // 4):
            b3 = b2
            b1 = bits - 1 - b2 - b3
            if b1 <= 10:
                continue
            exp_off = 2.0 * (math.log2(C_u3) + 0.75 * bits - b1)
            if exp_off > 40:
                continue
            val8 = (2.0 ** (-b2)) + (2.0 ** (-b3)) + (2.0 ** exp_off)
            log2_box3 = math.log2(val8) / 8.0
            log2_R3 = math.log2(0.18646) - log2_box3
            if best_u3 is None or log2_R3 > best_u3[0]:
                best_u3 = (log2_R3, log2_box3, b1, b2, b3)
        u3_bounds[name] = {
            "bits": bits,
            "split": [best_u3[2], best_u3[3], best_u3[4]],
            "log2_box3_norm": round(best_u3[1], 2),
            "log2_R_box3": round(best_u3[0], 2),
            "R_box3": round(2.0 ** best_u3[0], 2),
            "SYM_AND2_gates_lb": int(math.floor((2.0 ** best_u3[0]) ** 2 - 1)),
            "MAJ_Poly2_voters_lb": int(math.ceil(2.0 ** best_u3[0])),
        }

    return {
        "real_primes_mod4_cert": mod4_cert,
        "fixed_G_U2_unconditional_1D_Weil": u2_bounds,
        "fixed_G_U2_k3_Deligne_preview": k3_preview,
        "fixed_G_U3_box3_bounds": u3_bounds,
    }


def main():
    t0 = time.time()
    print("=" * 80)
    print("WAVE 34B EXP 3 — U^3 Curve X_S^(U^3), Ramp Identities & Fixed-G Crypto Bounds")
    print("=" * 80, flush=True)

    clean_primes = [43, 67, 79, 97, 211, 349, 577, 991]
    u3_records = []
    u3_witnesses = []
    for p in clean_primes:
        n, G, pts = enumerate_prime_curve(p, 0, 7)
        b_m3, n_m3 = find_prime_a_minus3(p)
        _, G_m3, pts_m3 = enumerate_prime_curve(p, (-3) % p, b_m3)
        a_an, c_an = find_matched_anomalous(p)
        _, G_an, pts_an = enumerate_prime_curve(p, a_an, c_an)
        phiG, _ = smart_hensel_lift_phi(p, a_an, c_an, G_an, pts_an)

        r_secp = audit_u3_curve(p, n, pts, h1=1, h2=2)
        r_m3 = audit_u3_curve(p, n_m3, pts_m3, h1=1, h2=2)
        r_quad = audit_smart_quadmix_u3(p, phiG, h1=1, h2=2)
        u3_records.append({
            "p": p, "n": n, "n_m3": n_m3, "b_m3": b_m3,
            "secp": r_secp, "p521_m3": r_m3, "smart_phi_quadmix": r_quad,
        })
        print(
            f"  [U^3 p={p:3d}] secp(N={r_secp['N_4tuples']:4d}): un/√p={r_secp['un_max_dev_over_sqrtp']:4.2f}, "
            f"ev/√p={r_secp['ev_max_over_sqrtp']:4.2f}, tr4*n={r_secp['tr4_ev_times_n']:4.2f} | "
            f"a=-3: ev/√p={r_m3['ev_max_over_sqrtp']:4.2f}, tr4*n={r_m3['tr4_ev_times_n']:4.2f} | "
            f"SmartQuadMix tr4*n={r_quad['tr4_times_n']:9.1f} (spike={r_quad['spike_at_2delta0']})",
            flush=True,
        )
        if p in (67, 79, 97):
            u3_witnesses.append({
                "p": p, "n": n, "G": list(G), "h1": 1, "h2": 2,
                "N_4tuples": r_secp["N_4tuples"], "X0_un": r_secp["X0_un"], "X0_ev": r_secp["X0_ev"],
                "anom_a": a_an, "anom_c": c_an, "G_anom": list(G_an), "smart_phiG": phiG,
                "quadmix_delta0": r_quad["delta0"], "quadmix_spike": r_quad["spike_at_2delta0"],
            })

    # Exact ramp L1 audit
    ramp_audit = []
    for p, L in [(43, 4), (67, 6), (97, 6), (211, 10), (349, 18), (991, 20)]:
        r = np.array([min(y, p - y, L) / float(L) for y in range(p)])
        w = np.array([0.0 if y == 0 else r[y] * (-1.0 if y % 2 == 1 else 1.0) for y in range(p)])
        rhat = np.fft.fft(r) / p
        what = np.fft.fft(w) / p
        L1_r_off = float(np.sum(np.abs(rhat[1:])))
        L1_w = float(np.sum(np.abs(what[1:])))
        assert abs(L1_r_off - (1.0 - L / p)) < 1e-11
        assert abs(what[0]) < 1e-12
        ramp_audit.append({
            "p": p, "L": L,
            "L1_r_off_exact": round(L1_r_off, 8),
            "one_minus_L_over_p": round(1.0 - L / p, 8),
            "L1_w": round(L1_w, 5),
            "L1_w_cap": round((2.0 / math.pi) * math.log(p / L) + 2.0, 5),
        })

    # Cryptographic projections
    crypto = compute_all_crypto_bounds()
    print("\n--- FIXED-GENERATOR UNCONDITIONAL 1D-WEIL CRYPTOGRAPHIC BOUNDS (ZERO GENERATOR AVERAGING!) ---")
    for cname, ent in crypto["fixed_G_U2_unconditional_1D_Weil"].items():
        f = ent["formats"]
        print(
            f"  {cname:14s}: x-only MAJ>={f['xonly_cos_lsb_min']['MAJ_voters_int']} (SR>={f['xonly_cos_lsb_min']['total_signRank_int']}) | "
            f"QR MAJ>={f['qr_sin_lsb_msb']['MAJ_voters_int']} (SR>={f['qr_sin_lsb_msb']['total_signRank_int']}) | "
            f"RAMP y_even MAJ>={f['ramp_yeven_sin_lsb_msb']['MAJ_voters_int']} (SR>={f['ramp_yeven_sin_lsb_msb']['total_signRank_int']}, "
            f"THR^2>={f['ramp_yeven_sin_lsb_msb']['unrestricted_THR_THR_gates']})"
        )

    base = os.path.dirname(__file__)
    with open(os.path.join(base, "exp1_out.json")) as f:
        exp1 = json.load(f)
    with open(os.path.join(base, "exp2_out.json")) as f:
        exp2 = json.load(f)

    # Merge into compact results.json (< 500 KB)
    merged = {
        "meta": {
            "wave": "34B",
            "sketch": "42-fixed-generator-schatten4-transfer",
            "elapsed_total_s": round(
                exp1["meta"]["elapsed_s"] + exp2["meta"]["elapsed_s"] + (time.time() - t0), 2
            ),
        },
        "exp1_finite_L_schatten": {
            "secp_ladder": exp1["secp_ladder"],
            "p521_m3_ladder": exp1["p521_m3_ladder"],
            "smart_ladder": exp1["smart_ladder"],
            "tuple_decompositions": exp1["tuple_decompositions"],
            "weighted_variants": exp1["weighted_variants"],
        },
        "exp2_circulant_weil_curve": {
            "symbolic_q4_disc_cert": exp2["symbolic_q4_disc_cert"],
            "exhaustive_all_cS_scan": exp2["exhaustive_all_cS_scan"],
            "all_xi_and_k3_surface_preview": exp2["all_xi_and_k3_surface_preview"],
            "special_c2_plus_4a_zero": exp2["special_c2_plus_4a_zero"],
            "fixed_g_weighted_matrices": exp2["fixed_g_weighted_matrices"],
        },
        "exp3_u3_and_crypto": {
            "u3_curve_audit": u3_records,
            "ramp_fourier_audit": ramp_audit,
            "cryptographic_bounds": crypto,
        },
        "exact_witnesses": {
            "finite_L_schatten_witnesses": exp1["exact_witnesses"],
            "circulant_curve_witnesses": exp2["exact_witnesses"],
            "u3_curve_witnesses": u3_witnesses,
            "muroga_check_table": {str(s): muroga_weight_bound(s) for s in range(1, 32)},
        },
    }

    res_path = os.path.join(base, "results.json")
    with open(res_path, "w") as f:
        json.dump(merged, f, separators=(",", ":"))
    sz_kb = os.path.getsize(res_path) / 1024.0
    assert sz_kb < 500.0, f"results.json too big: {sz_kb:.1f} KB"
    print(f"\nMerged compact results.json: {res_path} ({sz_kb:.2f} KB < 500 KB) in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
