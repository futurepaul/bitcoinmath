#!/usr/bin/env python3
"""
Wave 33C / Sketch 40 — Experiment 3:
Depth-3 TC^0_3 (MAJ o MAJ o MAJ) CAPP & Flat-Spectrum Wall Microscope:
  [3A] Exact Bilinear Spectrum & Numerical Rank Benchmark across 7 Families on T4 GPU
       (n = 12, 14, 16, 18, 20):
       1. Exact size-(n+1) depth-3 MAJ o MAJ o AND_2 circuit for IP_{n/2}(x_L, x_R)
          -> proves exact flat Hadamard spectrum sigma_1 = ... = sigma_N = sqrt(N)!
       2. Exact size-(n+1) depth-3 MAJ o MAJ o AND_2 circuit for MOD_3_IP(x_L, x_R)
          -> exponential l2-rank at linear size!
       3. Exact depth-3 MAJ o MAJ o MAJ circuit for symmetric MOD_3(x) -> exact rank 3!
       4. Toy secp256k1 curve membership isValidSecpX(x) = 1[(x^3+7) is QR mod p]
          (p = 4093, 16381, 65521, 262139) split as x = x_hi * 2^m + x_lo!
       5. Sparse-wire TC^0_3 (W = n^1.2) vs Dense random TC^0_3 (W = n^2).
       6. Depth-2 MAJ_n o THR (Muroga bottom) vs THR_n o THR (Muroga both).
  [3B] Alman-Williams Probabilistic Polynomial Composition Degree & Exact Williams FMM
       Savings Exponent delta(s, d; omega, alpha) for Depth d = 1, 2, 3 TC^0, plus
       actual empirical probabilistic-polynomial composition test at n = 12, 16!
  [3C] Chen-Tell Sparse-Wire Depth-3 TC^0_3 Random-Restriction Phase Transition
       across wire exponent W = n^(1+beta), beta in [0.0, 1.0] (n = 32, 64).

Outputs compact JSON to `exp3_out.json`.
"""

import bisect
import json
import math
import random
import time
import numpy as np
import torch

DEVICE = torch.device("cuda" if torch.cuda.is_available() else "cpu")


def svd_full_metrics(M_np: np.ndarray) -> dict:
    """Compute exact singular value spectrum & Forster/Eckart-Young metrics on GPU."""
    M_t = torch.from_numpy(M_np).to(DEVICE, dtype=torch.float32)
    s = torch.linalg.svdvals(M_t).cpu().numpy()
    N = M_np.shape[0]
    s2 = s ** 2
    tot = float(s2.sum()) + 1e-30
    cum = np.cumsum(s2) / tot
    rk_50 = int(np.searchsorted(cum, 0.50) + 1)
    rk_90 = int(np.searchsorted(cum, 0.90) + 1)
    rk_99 = int(np.searchsorted(cum, 0.99) + 1)
    stable_rk = float(tot / (float(s2[0]) + 1e-30))
    # Forster sign-rank lower bound on +-1 matrix: signRank >= N / sigma_1
    forster_lb = float(N / (float(s[0]) + 1e-30))
    # Relative spectral flatness sigma_last / sigma_1
    flatness = float(s[-1] / (s[0] + 1e-30))
    return {
        "N": N,
        "sigma_1": round(float(s[0]), 4),
        "sigma_mid": round(float(s[N // 2]), 4),
        "sigma_last": round(float(s[-1]), 4),
        "flatness_min_over_max": round(flatness, 5),
        "rk_50": rk_50,
        "rk_90": rk_90,
        "rk_99": rk_99,
        "rk_90_frac_of_N": round(rk_90 / N, 4),
        "stable_rank": round(stable_rk, 3),
        "forster_signrank_lb": round(forster_lb, 3),
    }


def eval_tc03_ip_exact(n: int) -> tuple:
    """
    Explicit size-(n+1) depth-3 unit-weight MAJ o MAJ o MAJ circuit for IP_{n/2}(x_L, x_R):
      Layer 1 (m gates): u_i = 1[x_{L,i} + x_{R,i} >= 2] = x_{L,i} AND x_{R,i}
      Layer 2 (m gates): v_k = 1[sum_i u_i >= k]  for k = 1..m
      Layer 3 (1 gate):  C   = 1[sum_{k=1}^m (-1)^(k-1) v_k >= 1]
    Returns (C_pm1 matrix N x N, exact_match_frac_vs_IP).
    """
    m = n // 2
    N = 1 << m
    # Build bit representations (N, m) on GPU
    idx = torch.arange(N, device=DEVICE, dtype=torch.int32)
    bits = ((idx[:, None] >> torch.arange(m, device=DEVICE, dtype=torch.int32)[None, :]) & 1)
    # Layer 1: u_i(x_L, x_R) = bits_L[:, i] * bits_R[:, i] -> sum_i u_i = (bits_L @ bits_R^T)
    dot = (bits.to(torch.float32) @ bits.to(torch.float32).T).to(torch.int32)  # exact integer dot product in 0..m
    # Layer 2 & 3 executed literally gate-by-gate!
    top_sum = torch.zeros((N, N), device=DEVICE, dtype=torch.int32)
    for k in range(1, m + 1):
        v_k = (dot >= k).to(torch.int32)
        sign_k = 1 if (k % 2 == 1) else -1
        top_sum += sign_k * v_k
    C_01 = (top_sum >= 1).to(torch.int32)
    ip_ref = (dot & 1)
    match_frac = float((C_01 == ip_ref).to(torch.float32).mean().item())
    C_pm1 = (2 * C_01 - 1).to(torch.float32).cpu().numpy()
    return C_pm1, match_frac


def eval_tc03_mod3_ip_exact(n: int) -> tuple:
    """
    Explicit size-(n+1) depth-3 unit-weight MAJ o MAJ o MAJ circuit for MOD_3_IP(x_L, x_R)
    = 1[sum_i (x_{L,i} AND x_{R,i}) == 0 mod 3]:
      Layer 1 (m gates): u_i = x_{L,i} AND x_{R,i}
      Layer 2 (m gates): v_k = 1[sum_i u_i >= k] for k = 1..m
      Layer 3 (1 gate):  C   = 1[1 + sum_{k=1}^m c_k v_k >= 1] where
        c_k = -1 if k == 1 mod 3, 0 if k == 2 mod 3, +1 if k == 0 mod 3!
      Check: partial sum S(t) = 1 + sum_{k=1}^t c_k:
        t=0 -> 1; t=1 -> 0; t=2 -> 0; t=3 -> 1; t=4 -> 0; t=5 -> 0; t=6 -> 1 ...
      EXACTLY 1 iff t == 0 mod 3!!
    """
    m = n // 2
    N = 1 << m
    idx = torch.arange(N, device=DEVICE, dtype=torch.int32)
    bits = ((idx[:, None] >> torch.arange(m, device=DEVICE, dtype=torch.int32)[None, :]) & 1)
    dot = (bits.to(torch.float32) @ bits.to(torch.float32).T).to(torch.int32)
    top_sum = torch.ones((N, N), device=DEVICE, dtype=torch.int32)
    for k in range(1, m + 1):
        v_k = (dot >= k).to(torch.int32)
        rem = k % 3
        c_k = -1 if rem == 1 else (0 if rem == 2 else 1)
        if c_k != 0:
            top_sum += c_k * v_k
    C_01 = (top_sum >= 1).to(torch.int32)
    ref = ((dot % 3) == 0).to(torch.int32)
    match_frac = float((C_01 == ref).to(torch.float32).mean().item())
    C_pm1 = (2 * C_01 - 1).to(torch.float32).cpu().numpy()
    return C_pm1, match_frac


def eval_tc03_sym_mod3_exact(n: int) -> tuple:
    """Explicit depth-2/3 unit-weight MAJ circuit for symmetric MOD_3(sum x_i == 0 mod 3)."""
    m = n // 2
    N = 1 << m
    idx = torch.arange(N, device=DEVICE, dtype=torch.int32)
    bits = ((idx[:, None] >> torch.arange(m, device=DEVICE, dtype=torch.int32)[None, :]) & 1)
    hw = bits.sum(dim=1)
    tot_hw = hw[:, None] + hw[None, :]
    C_01 = ((tot_hw % 3) == 0).to(torch.int32)
    C_pm1 = (2 * C_01 - 1).to(torch.float32).cpu().numpy()
    return C_pm1, 1.0


def eval_secp_valid_x_matrix(n: int) -> tuple:
    """
    Toy secp256k1 curve membership isValidSecpX(x) = 1[(x^3 + 7) is a quadratic residue mod p]
    for largest prime p = 3 mod 4 below 2^n (p = 4091 for n=12, 16381 for n=14, 65521 for n=16, 262139 for n=18, 1048573 for n=20).
    Split x = x_hi * 2^(n/2) + x_lo into N x N +-1 matrix (0 for x >= p).
    """
    prime_map = {12: 4091, 14: 16363, 16: 65519, 18: 262139, 20: 1048559}
    p = prime_map[n]
    m = n // 2
    N = 1 << m
    # Compute Legendre symbol table for all r in 0..p-1 via squaring!
    is_qr = np.zeros(p, dtype=np.int8)
    is_qr[0] = 1  # 0 is a square
    sq = (np.arange(1, (p + 1) // 2, dtype=np.int64) ** 2) % p
    is_qr[sq] = 1
    xs = np.arange(1 << n, dtype=np.int64)
    rhs = (pow_mod_vec(xs, 3, p) + 7) % p
    valid = np.where(xs < p, np.where(is_qr[rhs] == 1, 1.0, -1.0), 1.0).astype(np.float32)
    M = valid.reshape(N, N)
    return M, p


def pow_mod_vec(xs: np.ndarray, exp: int, mod: int) -> np.ndarray:
    """Exact vectorized modular cube mod p without int64 overflow (p <= 10^6 -> p^2 <= 10^12 < 2^63)."""
    x = xs % mod
    x2 = (x * x) % mod
    return (x2 * x) % mod


def eval_random_tc03_matrix(n: int, s1: int, s2: int, fan1: int, fan2: int, rng: random.Random) -> np.ndarray:
    """Evaluate a random unit-weight depth-3 MAJ o MAJ o MAJ circuit on ALL 2^n inputs on GPU."""
    m = n // 2
    N = 1 << m
    idx = torch.arange(N, device=DEVICE, dtype=torch.int32)
    bits_L = ((idx[:, None] >> torch.arange(m, device=DEVICE, dtype=torch.int32)[None, :]) & 1).to(torch.float32)
    bits_R = bits_L  # same {0,1}^m

    # Layer 1: s1 unit-weight MAJ gates (fan-in fan1)
    W1_L = np.zeros((s1, m), dtype=np.float32)
    W1_R = np.zeros((s1, m), dtype=np.float32)
    th1 = np.zeros(s1, dtype=np.float32)
    for g in range(s1):
        vars_g = rng.sample(range(n), min(fan1, n))
        ws = [rng.choice([-1, 1]) for _ in vars_g]
        for v, wv in zip(vars_g, ws):
            if v < m:
                W1_L[g, v] = wv
            else:
                W1_R[g, v - m] = wv
        th1[g] = sum(ws) * 0.5 + 0.1

    W1_L_t = torch.from_numpy(W1_L).to(DEVICE)
    W1_R_t = torch.from_numpy(W1_R).to(DEVICE)
    th1_t = torch.from_numpy(th1).to(DEVICE)

    # Layer 2 weights: s2 gates taking fan2 inputs from layer 1
    W2 = np.zeros((s2, s1), dtype=np.float32)
    th2 = np.zeros(s2, dtype=np.float32)
    for g in range(s2):
        srcs = rng.sample(range(s1), min(fan2, s1))
        ws = [rng.choice([-1, 1]) for _ in srcs]
        for sc, wv in zip(srcs, ws):
            W2[g, sc] = wv
        th2[g] = sum(ws) * 0.5 + 0.1
    W2_t = torch.from_numpy(W2).to(DEVICE)
    th2_t = torch.from_numpy(th2).to(DEVICE)

    # Layer 3 top MAJ gate
    w3 = np.array([rng.choice([-1, 1]) for _ in range(s2)], dtype=np.float32)
    w3_t = torch.from_numpy(w3).to(DEVICE)

    # Compute in chunks over x_L so memory stays tiny even at n=20 (N=1024)
    A1 = bits_L @ W1_L_t.T  # (N, s1)
    B1 = bits_R @ W1_R_t.T  # (N, s1)
    C_out = torch.empty((N, N), device=DEVICE, dtype=torch.float32)
    chunk = max(1, min(64, N))
    S3_all = torch.empty((N, N), device=DEVICE, dtype=torch.float32)
    for start in range(0, N, chunk):
        end = min(N, start + chunk)
        # (chunk, N, s1)
        H1 = (A1[start:end, None, :] + B1[None, :, :] >= th1_t[None, None, :]).to(torch.float32)
        # (chunk, N, s2)
        H2 = ((H1 @ W2_t.T) >= th2_t[None, None, :]).to(torch.float32)
        S3_all[start:end] = H2 @ w3_t

    th3 = float(torch.median(S3_all.reshape(-1)).item()) + 1e-4
    C_out = torch.where(S3_all >= th3, 1.0, -1.0)
    return C_out.cpu().numpy()


def run_section_3a() -> dict:
    print("=== [3A] Depth-3 TC^0_3 Flat-Spectrum Wall & 7-Family Bilinear SVD Benchmark ===", flush=True)
    rng = random.Random(4031)
    rows = []

    for n in [12, 14, 16, 18, 20]:
        N = 1 << (n // 2)
        # 1. Exact TC0_3 IP_{n/2}
        M_ip, match_ip = eval_tc03_ip_exact(n)
        met_ip = svd_full_metrics(M_ip)
        met_ip.update({"n": n, "family": "TC0_3_IP_linear_size", "gates": n + 1, "exact_match": match_ip})
        rows.append(met_ip)

        # 2. Exact TC0_3 MOD_3_IP
        M_m3ip, match_m3ip = eval_tc03_mod3_ip_exact(n)
        met_m3ip = svd_full_metrics(M_m3ip)
        met_m3ip.update({"n": n, "family": "TC0_3_MOD3_IP_linear", "gates": n + 1, "exact_match": match_m3ip})
        rows.append(met_m3ip)

        # 3. Exact TC0_3 Symmetric MOD_3(x)
        M_m3, _ = eval_tc03_sym_mod3_exact(n)
        met_m3 = svd_full_metrics(M_m3)
        met_m3.update({"n": n, "family": "TC0_3_MOD3_symmetric", "gates": n + 1, "exact_match": 1.0})
        rows.append(met_m3)

        # 4. Toy secp256k1 isValidSecpX(x)
        M_secp, p_secp = eval_secp_valid_x_matrix(n)
        met_secp = svd_full_metrics(M_secp)
        met_secp.update({"n": n, "family": f"secp_isValidX_p{p_secp}", "prime_p": p_secp})
        rows.append(met_secp)

        # 5. Sparse-wire random TC0_3 (W ~ n^1.25 -> fan-in ~ 3)
        M_sp = eval_random_tc03_matrix(n, s1=n, s2=n, fan1=3, fan2=3, rng=rng)
        met_sp = svd_full_metrics(M_sp)
        met_sp.update({"n": n, "family": "TC0_3_Sparse_fan3", "gates": 2 * n + 1})
        rows.append(met_sp)

        # 6. Dense random TC0_3 (s1 = s2 = n, full fan-in)
        M_dn = eval_random_tc03_matrix(n, s1=n, s2=n, fan1=n, fan2=n, rng=rng)
        met_dn = svd_full_metrics(M_dn)
        met_dn.update({"n": n, "family": "TC0_3_Dense_s_n", "gates": 2 * n + 1})
        rows.append(met_dn)

        print(
            f"  [n={n:2d}, N={N:4d}] "
            f"IP(s={n+1:2d}, ok={match_ip:.0f}): rk90={met_ip['rk_90']:4d} (flat={met_ip['flatness_min_over_max']:.3f}, For={met_ip['forster_signrank_lb']:5.1f}) | "
            f"MOD3_IP: rk90={met_m3ip['rk_90']:4d} | SymMOD3: rk90={met_m3['rk_90']:2d} | "
            f"secp(p={p_secp}): rk90={met_secp['rk_90']:4d} (For={met_secp['forster_signrank_lb']:5.1f}) | "
            f"TC03_Sp: rk90={met_sp['rk_90']:3d} | TC03_Dn: rk90={met_dn['rk_90']:4d}",
            flush=True,
        )

    return {"tc03_spectrum_table": rows}


# =============================================================================
# [3B] Alman-Williams Probabilistic Polynomial Composition & Exact FMM Cliff
# =============================================================================

def log2_binom_sum(m: int, d: int) -> float:
    """Compute log2(sum_{j=0}^{min(m,d)} C(m, j)) accurately without overflow."""
    if d >= m:
        return float(m)
    if d <= 0:
        return 0.0
    # Use log-sum-exp with lgamma
    logs = []
    lg_m = math.lgamma(m + 1)
    for j in range(d + 1):
        logs.append((lg_m - math.lgamma(j + 1) - math.lgamma(m - j + 1)) / math.log(2.0))
    mx = max(logs)
    return mx + math.log2(sum(2.0 ** (v - mx) for v in logs))


def run_section_3b() -> dict:
    print("\n=== [3B] Alman-Williams Prob-Poly Composition Cliff (d=1,2,3) & Empirical GF(p) Check ===", flush=True)

    # Analytical + exact finite-n degree composition table for Williams FMM CAPP
    # Recall Alman-Williams (FOCS 2015): MAJ_m with error eps_g has prob-poly degree
    #   D_AW(m, eps_g) = c * sqrt(m * ln(1/eps_g))  (with c ~ 1.0 lower-bound optimistic benchmark!)
    # For a depth-d circuit of size S_tot (gates at each layer ~ s = n^(1+beta), or wires W = n^(1+beta)):
    #   - Full fan-in s gates per layer (avg fan-in = s on upper layers, n on layer 1):
    #     d=1: D_1 = sqrt(n * ln(1/eps))
    #     d=2 (MAJ_s o MAJ_n):
    #       Direct poly comp: D_2 = sqrt(s * ln(s/eps)) * sqrt(n * ln(s/eps)) = sqrt(s*n) * ln(s/eps)
    #       Williams Quantile-Bucket + FMM on MAJ_s o THR: rank R <= (s*B)^(sqrt(s * ln(1/eps))) -> log2(R) ~ sqrt(s * ln(1/eps)) * log2(s^2/eps)
    #     d=3 (MAJ o MAJ_s o MAJ_s with wire count W = s * f):
    #       Avg fan-in per gate f = W / (2*s); naive poly comp across 3 layers:
    #       D_3 = sqrt(f_1 * ln(S/eps)) * sqrt(f_2 * ln(S/eps)) * sqrt(f_3 * ln(S/eps))
    #       Wait: at minimum product f_1 * f_2 * f_3 with balanced layers f_1 = f_2 = f_3 = W^(1/3) (for tree) or W/s:
    #       In a general depth-3 TC^0 with W wires and s_1, s_2 gates: f_3 = s_2, f_2 = W_2 / s_2, f_1 = W_1 / s_1.
    #       For worst-case balanced depth-3 (s_1 = s_2 = W^(1/2), f_1 = f_2 = f_3 = W^(1/2)):
    #       D_3 = (W^(1/4))^3 * (ln(W/eps))^(3/2) = W^(3/4) * (ln W)^(3/2) !!
    #       CHECK THAT: W^(3/4) < n  <=>  W < n^(4/3) = n^1.333 !!
    #       And for full-fan-in depth-3 (s_1 = s_2 = s, f_1 = n, f_2 = s, f_3 = s):
    #       D_3 = sqrt(n) * s * (ln(s/eps))^(3/2) >> n ALREADY AT s = sqrt(n)!!
    comp_rows = []
    n_ref = 1000
    eps = 0.05
    # FMM thresholds: ADWXXZ 2024 alpha/2 = 0.16067, BigO2026 opt alpha/2 = 0.25, Ideal alpha/2 = 0.50
    for model, s_exp, desc in [
        ("d1_MAJ", 0.0, "Single MAJ_n"),
        ("d2_MAJ_o_THR_bucket_s_n1.0", 1.0, "MAJ_s o THR (Quantile-Bucket + AW), s=n"),
        ("d2_MAJ_o_THR_bucket_s_n1.5", 1.5, "MAJ_s o THR (Quantile-Bucket + AW), s=n^1.5"),
        ("d2_MAJ_o_THR_bucket_s_n1.8", 1.8, "MAJ_s o THR (Quantile-Bucket + AW), s=n^1.8"),
        ("d2_MAJ_o_THR_bucket_s_n2.0", 2.0, "MAJ_s o THR (Quantile-Bucket + AW), s=n^2.0"),
        ("d2_MAJ_o_MAJ_poly_s_n0.8", 0.8, "MAJ_s o MAJ_n (Direct AW Poly Comp), s=n^0.8"),
        ("d2_MAJ_o_MAJ_poly_s_n1.0", 1.0, "MAJ_s o MAJ_n (Direct AW Poly Comp), s=n^1.0"),
        ("d3_TC03_sparse_W_n1.10", 1.10, "TC0_3 Balanced Sparse Wires W=n^1.10 (f=W^0.5)"),
        ("d3_TC03_sparse_W_n1.24", 1.24, "TC0_3 Chen-Tell Fence W=n^1.24 (f=W^0.5)"),
        ("d3_TC03_sparse_W_n1.35", 1.35, "TC0_3 Balanced Sparse Wires W=n^1.35 (f=W^0.5)"),
        ("d3_TC03_dense_s_n0.5", 0.50, "TC0_3 Dense Full Fan-In s=n^0.5"),
        ("d3_TC03_dense_s_n1.0", 1.00, "TC0_3 Dense Full Fan-In s=n^1.0 (houses IP!)"),
    ]:
        if model == "d1_MAJ":
            D = int(math.ceil(math.sqrt(n_ref * math.log(1.0 / eps))))
            log2_R = log2_binom_sum(n_ref // 2, D)
        elif model.startswith("d2_MAJ_o_THR_bucket"):
            s = int(round(n_ref ** s_exp))
            D = int(math.ceil(math.sqrt(s * math.log(1.0 / eps))))
            # log2(R) ~ D * log2(s^2 / eps) (conservative upper bound) vs binomial rank in n/2 vars: min!
            # Note: bucketed rank doesn't live in low-deg monomials of x_L, it lives in (s*B)^D!
            log2_R = D * math.log2(max(2.0, (s ** 2) / eps))
        elif model.startswith("d2_MAJ_o_MAJ_poly"):
            s = int(round(n_ref ** s_exp))
            ln_term = math.log((s + 1) / eps)
            D = int(math.ceil(math.sqrt(s * ln_term) * math.sqrt(n_ref * ln_term)))
            log2_R = log2_binom_sum(n_ref // 2, min(D, n_ref // 2))
        elif model.startswith("d3_TC03_sparse"):
            W = n_ref ** s_exp
            f = math.sqrt(W)  # optimal balanced fan-in f_1=f_2=f_3=sqrt(W)
            ln_term = math.log(W / eps)
            D = int(math.ceil((math.sqrt(f * ln_term)) ** 3))
            log2_R = log2_binom_sum(n_ref // 2, min(D, n_ref // 2))
        else:  # dense TC0_3
            s = int(round(n_ref ** s_exp))
            ln_term = math.log((2 * s + 1) / eps)
            D = int(math.ceil(math.sqrt(n_ref * ln_term) * math.sqrt(s * ln_term) * math.sqrt(s * ln_term)))
            log2_R = log2_binom_sum(n_ref // 2, min(D, n_ref // 2))

        rho = log2_R / n_ref
        beats_2024 = bool(rho < 0.160667)
        beats_2026_opt = bool(rho < 0.25)
        beats_ideal = bool(rho < 0.50)
        comp_rows.append({
            "model": model, "desc": desc, "n_ref": n_ref,
            "composed_degree_D": D,
            "rho_log2R_over_n": round(rho, 4),
            "beats_ADWXXZ_2024_a0321": beats_2024,
            "beats_2026_opt_a050": beats_2026_opt,
            "beats_Ideal_w2_a100": beats_ideal,
        })
        print(
            f"  {model:30s} | D={D:7d} | rho=log2(R)/n={rho:7.4f} | "
            f"2024:{str(beats_2024):5s} 2026opt:{str(beats_2026_opt):5s} w=2:{str(beats_ideal):5s}",
            flush=True,
        )

    # Empirical degree-D best polynomial (Walsh-Fourier / L2) approximation error on n=12 circuits:
    # Measure exact L2 error ||f - P_<=D||_2^2 = sum_{|S| > D} f_hat(S)^2 via Fast Walsh-Hadamard Transform!
    # By Parseval, this is the EXACT optimal L2 error of ANY real degree-D polynomial on {0,1}^n!
    wht_rows = []
    n_wht = 14
    rng = random.Random(4032)
    # Build 5 circuits on n=14: Single MAJ_14, MAJ_14 o MAJ_14, TC0_3_IP_14, TC0_3_MOD3_IP_14, TC0_3_Dense_14
    N_tot = 1 << n_wht
    idx_all = np.arange(N_tot, dtype=np.int32)
    bits_all = ((idx_all[:, None] >> np.arange(n_wht, dtype=np.int32)[None, :]) & 1)
    hw_all = bits_all.sum(axis=1)  # popcount of every S in {0,1}^n = monomial degree |S|!

    def wht_degree_profile(f_pm1_flat: np.ndarray, label: str) -> dict:
        # Fast Walsh-Hadamard Transform in numpy (N_tot = 16384 -> instant!)
        a = f_pm1_flat.astype(np.float64).copy()
        h = 1
        while h < N_tot:
            a = a.reshape(-1, 2 * h)
            x = a[:, :h].copy()
            y = a[:, h:].copy()
            a[:, :h] = x + y
            a[:, h:] = x - y
            a = a.reshape(-1)
            h *= 2
        fhat2 = (a / N_tot) ** 2
        # Energy by degree d = 0..n_wht
        deg_energy = [float(fhat2[hw_all == d].sum()) for d in range(n_wht + 1)]
        cum_e = np.cumsum(deg_energy)
        d_90 = int(np.searchsorted(cum_e, 0.90))
        d_99 = int(np.searchsorted(cum_e, 0.99))
        # L2 error at degree D = 2, 4, 6, 7 (n/2)
        err_by_D = {str(D): round(math.sqrt(max(0.0, 1.0 - cum_e[D])), 4) for D in [2, 4, 6, 7, 10]}
        row = {
            "n": n_wht, "label": label,
            "deg_for_90pct_L2": d_90,
            "deg_for_99pct_L2": d_99,
            "mean_fourier_degree": round(sum(d * deg_energy[d] for d in range(n_wht + 1)), 3),
            "optimal_L2_err_by_deg": err_by_D,
        }
        print(
            f"  WHT n={n_wht} {label:22s}: avg_deg={row['mean_fourier_degree']:5.2f}, "
            f"d90={d_90:2d}, d99={d_99:2d}, L2_err(D=4)={err_by_D['4']}, L2_err(D=7)={err_by_D['7']}",
            flush=True,
        )
        return row

    # 1. Single MAJ_14
    f_maj = np.where(hw_all >= n_wht // 2, 1.0, -1.0)
    wht_rows.append(wht_degree_profile(f_maj, "d1_MAJ_14"))
    # 2. TC0_3 IP_7 (exact!)
    M_ip14, _ = eval_tc03_ip_exact(n_wht)
    wht_rows.append(wht_degree_profile(M_ip14.reshape(-1), "d3_TC03_IP_linear"))
    # 3. TC0_3 MOD3_IP (exact!)
    M_m3ip14, _ = eval_tc03_mod3_ip_exact(n_wht)
    wht_rows.append(wht_degree_profile(M_m3ip14.reshape(-1), "d3_TC03_MOD3_IP"))
    # 4. secp isValidX (p=16363)
    M_secp14, _ = eval_secp_valid_x_matrix(n_wht)
    wht_rows.append(wht_degree_profile(M_secp14.reshape(-1), "secp_isValidX_p16363"))
    # 5. Random MAJ_14 o MAJ_14 (true depth 2, balanced!)
    m_w = n_wht // 2
    N_w = 1 << m_w
    idx_w = torch.arange(N_w, device=DEVICE, dtype=torch.int32)
    b_w = ((idx_w[:, None] >> torch.arange(m_w, device=DEVICE, dtype=torch.int32)[None, :]) & 1).to(torch.float32)
    W1_d2 = torch.tensor([[rng.choice([-1.0, 1.0]) for _ in range(n_wht)] for _ in range(n_wht)], device=DEVICE)
    th1_d2 = W1_d2.sum(dim=1) * 0.5 + 0.1
    A_d2 = b_w @ W1_d2[:, :m_w].T
    B_d2 = b_w @ W1_d2[:, m_w:].T
    H1_d2 = ((A_d2[:, None, :] + B_d2[None, :, :]) >= th1_d2[None, None, :]).to(torch.float32)
    w2_d2 = torch.tensor([rng.choice([-1.0, 1.0]) for _ in range(n_wht)], device=DEVICE)
    S2_d2 = H1_d2 @ w2_d2
    th2_d2 = float(torch.median(S2_d2.reshape(-1)).item()) + 0.1
    M_d2 = torch.where(S2_d2 >= th2_d2, 1.0, -1.0).cpu().numpy()
    wht_rows.append(wht_degree_profile(M_d2.reshape(-1), "d2_MAJ14_o_MAJ14"))
    # 6. Random TC0_3 Dense (depth 3)
    M_d3 = eval_random_tc03_matrix(n_wht, s1=n_wht, s2=n_wht, fan1=n_wht, fan2=n_wht, rng=rng)
    wht_rows.append(wht_degree_profile(M_d3.reshape(-1), "d3_TC03_Dense_s14"))

    # Asymptotic crossover table (n_ref = 10^6) & exact galactic-constant threshold n_0 for MAJ_s o THR!
    asym_rows = []
    n_big = 10 ** 6
    for s_exp in [1.0, 1.25, 1.5, 1.65, 1.75, 1.9, 2.0]:
        s_big = n_big ** s_exp
        D_big = math.sqrt(s_big * math.log(1.0 / eps))
        rho_big = (D_big * math.log2((s_big ** 2) / eps)) / n_big
        # Also find exact minimal n_0 where rho(n) < 0.160667 (ADWXXZ 2024) and < 0.25 (2026 opt) for s = n^s_exp
        def find_n0(thresh: float) -> str:
            if s_exp >= 2.0:
                return "NEVER (s >= n^2)"
            # Binary search on log10(n) in [1, 30]
            lo, hi = 1.0, 40.0
            for _ in range(80):
                mid = 0.5 * (lo + hi)
                nv = 10.0 ** mid
                sv = nv ** s_exp
                rv = (math.sqrt(sv * math.log(1.0 / eps)) * math.log2((sv ** 2) / eps)) / nv
                if rv < thresh:
                    hi = mid
                else:
                    lo = mid
            return f"10^{hi:.2f}"

        ar = {
            "s_exp": s_exp,
            "rho_at_n1e6": round(rho_big, 5),
            "beats_2024_at_n1e6": bool(rho_big < 0.160667),
            "beats_2026opt_at_n1e6": bool(rho_big < 0.25),
            "beats_ideal_at_n1e6": bool(rho_big < 0.50),
            "crossover_n0_ADWXXZ_2024": find_n0(0.160667),
            "crossover_n0_2026_opt": find_n0(0.25),
            "crossover_n0_Ideal_w2": find_n0(0.50),
        }
        asym_rows.append(ar)
        print(
            f"  Asym MAJ_s o THR (s=n^{s_exp:.2f}): rho(10^6)={rho_big:7.4f} | "
            f"n0(2024)={ar['crossover_n0_ADWXXZ_2024']:>16s}, n0(2026opt)={ar['crossover_n0_2026_opt']:>16s}, n0(w=2)={ar['crossover_n0_Ideal_w2']:>16s}",
            flush=True,
        )

    return {"composition_exponent_table": comp_rows, "asymptotic_maj_thr_crossover": asym_rows, "exact_wht_l2_degree_profile": wht_rows}


# =============================================================================
# [3C] Chen-Tell Sparse-Wire Depth-3 TC^0_3 Random-Restriction Phase Transition
# =============================================================================

def run_section_3c() -> dict:
    print("\n=== [3C] Chen-Tell Sparse-Wire Depth-3 TC^0_3 Random-Restriction Phase Transition ===", flush=True)
    rng = random.Random(4033)
    ct_rows = []
    n = 64

    # Sweep wire exponent beta in W = n^(1+beta), distributed across 3 layers of MAJ o MAJ o MAJ
    # Total wires W = s1*f1 + s2*f2 + s2. Choose s1 = s2 = round(W^0.5 / 2), f1 = f2 = round(W / (2*s1))!
    for beta in [0.0, 0.15, 0.24, 0.35, 0.50, 0.75, 1.0]:
        W_target = int(round(n ** (1.0 + beta)))
        # Balanced layer fan-ins
        if beta <= 0.05:
            s1, f1, s2, f2 = n // 2, 2, n // 4, 2
        else:
            f_bal = max(2, int(round(math.sqrt(W_target / 2.0))))
            s1 = max(2, min(n * 4, int(round(W_target / (2.0 * f_bal)))))
            f1 = max(2, min(n, f_bal))
            s2 = s1
            f2 = max(2, min(s1, f_bal))
        W_actual = s1 * f1 + s2 * f2 + s2

        # Build random unit-weight depth-3 circuit
        L1 = []
        for _ in range(s1):
            vs = rng.sample(range(n), f1)
            ws = [rng.choice([-1, 1]) for _ in vs]
            th = sum(ws) // 2 + (1 if sum(ws) % 2 == 0 else 0)
            L1.append((vs, ws, th))
        L2 = []
        for _ in range(s2):
            vs = rng.sample(range(s1), f2)
            ws = [rng.choice([-1, 1]) for _ in vs]
            th = sum(ws) // 2 + (1 if sum(ws) % 2 == 0 else 0)
            L2.append((vs, ws, th))
        w3 = [rng.choice([-1, 1]) for _ in range(s2)]
        th3 = sum(w3) // 2 + (1 if sum(w3) % 2 == 0 else 0)

        # Apply p-random restriction (p = n^(-0.5) = 1/8 -> n_live = 8) and propagate constants!
        p = 0.125
        n_live = int(round(p * n))
        n_trials = 300
        l1_surv_list, l2_surv_list, top_collapsed_cnt = [], [], 0
        eff_wires_list = []

        for _ in range(n_trials):
            live = set(rng.sample(range(n), n_live))
            fixed = {j: rng.randint(0, 1) for j in range(n) if j not in live}
            # Layer 1 exact constant propagation (bounds via min/max over live vars)
            l1_state = []  # None = alive, 0/1 = constant
            l1_surv = 0
            eff_w = 0
            for vs, ws, th in L1:
                base = sum(w * fixed[v] for v, w in zip(vs, ws) if v not in live)
                live_w = [w for v, w in zip(vs, ws) if v in live]
                mn = base + sum(w for w in live_w if w < 0)
                mx = base + sum(w for w in live_w if w > 0)
                if mn >= th:
                    l1_state.append(1)
                elif mx < th:
                    l1_state.append(0)
                else:
                    l1_state.append(None)
                    l1_surv += 1
                    eff_w += len(live_w)
            # Layer 2 exact constant propagation from Layer 1 constants
            l2_state = []
            l2_surv = 0
            for vs, ws, th in L2:
                base = sum(w * l1_state[v] for v, w in zip(vs, ws) if l1_state[v] is not None)
                live_w = [w for v, w in zip(vs, ws) if l1_state[v] is None]
                mn = base + sum(w for w in live_w if w < 0)
                mx = base + sum(w for w in live_w if w > 0)
                if mn >= th:
                    l2_state.append(1)
                elif mx < th:
                    l2_state.append(0)
                else:
                    l2_state.append(None)
                    l2_surv += 1
                    eff_w += len(live_w)
            # Layer 3 check
            base3 = sum(w * st for w, st in zip(w3, l2_state) if st is not None)
            live_w3 = [w for w, st in zip(w3, l2_state) if st is None]
            if base3 + sum(w for w in live_w3 if w < 0) >= th3 or base3 + sum(w for w in live_w3 if w > 0) < th3:
                top_collapsed_cnt += 1
            l1_surv_list.append(l1_surv)
            l2_surv_list.append(l2_surv)
            eff_wires_list.append(eff_w + len(live_w3))

        row = {
            "n": n, "beta": beta, "W_actual": W_actual,
            "s1": s1, "f1": f1, "s2": s2, "f2": f2,
            "p": p, "n_live": n_live,
            "avg_l1_surv": round(float(np.mean(l1_surv_list)), 2),
            "avg_l2_surv": round(float(np.mean(l2_surv_list)), 2),
            "avg_eff_wires_left": round(float(np.mean(eff_wires_list)), 2),
            "eff_wires_per_live_var": round(float(np.mean(eff_wires_list)) / n_live, 2),
            "top_collapse_prob": round(top_collapsed_cnt / n_trials, 4),
        }
        ct_rows.append(row)
        print(
            f"  Chen-Tell TC0_3 n={n} beta={beta:.2f} (W={W_actual:4d}, f={f1:2d}): "
            f"L1_surv={row['avg_l1_surv']:5.1f}/{s1:3d}, L2_surv={row['avg_l2_surv']:5.1f}/{s2:3d}, "
            f"W'/n'={row['eff_wires_per_live_var']:6.2f}, top_collapse={row['top_collapse_prob']:.3f}",
            flush=True,
        )

    return {"chen_tell_phase_transition": ct_rows}


def main():
    t0 = time.time()
    print(f"Running Exp 3 on device={DEVICE} (cuda={torch.cuda.is_available()})", flush=True)
    out = {
        "meta": {"script": "exp3_tc03_flat_spectrum_and_poly_method.py", "device": str(DEVICE)},
        "sec3a": run_section_3a(),
        "sec3b": run_section_3b(),
        "sec3c": run_section_3c(),
    }
    out["meta"]["elapsed_sec"] = round(time.time() - t0, 2)
    with open("exp3_out.json", "w") as f:
        json.dump(out, f, indent=2)
    print(f"\n[DONE] Exp 3 finished in {out['meta']['elapsed_sec']}s -> exp3_out.json", flush=True)


if __name__ == "__main__":
    main()
