#!/usr/bin/env python3
"""
Floating-point numerical estimates for Astra's & Paul's c = 1/10 Raph-Levien plateau T_{1/10}
on secp256k1, using the exact Lean formula structure from RhoFloor/Frontier/Track6.lean.
NOTE: This script uses IEEE-754 floating-point arithmetic and heuristic tiny-error allowances
for exploration; all published integer floors are rigorously certified via exact rational
enclosures inside RhoFloor/Frontier/Track6.lean (zero floating-point arithmetic).
"""
import math

p = 2**256 - 2**32 - 977
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
pi = math.pi
sqrt_p = 2**128  # exact upper bound used in Lean: Real.sqrt p <= 2^128

def PoffStar(Y):
    return 1.0 + (2 / pi) * math.log(2 * p / Y)

def PStar(Y):
    return PoffStar(Y) + 0.5

def stairConst_two_pow(b):
    return (4 / pi) * (1 + ((b - 1) / 2) * math.log(2)) + pi / 14

M0 = 10000
a0 = (2 / pi) * (1 - 1 / (2 * M0 + 1))
a1 = (4 / pi) / 3
dc_Q = 1.1 * a0 - 0.1 * a1  # exact DC of Q(theta) = (1.1 + 0.2 cos 2theta) * L_{M0}(theta)
mu_Q = dc_Q**2 / 2          # whole-box mean >= 0.21635398...
B = 0.81                    # exact peak of T_{1/10} = (9/10)^2
A = 1.21                    # exact lifted Fourier L1 norm of T_{1/10} = (11/10)^2
# Oscillation L1 norm of Q_osc(theta) = Q(theta) - dc_Q:
# Remember EVERY cosine coeff c_k (k >= 1) of Q(theta) is <= 0!
# Proof:
#   Q(theta) = (1.1 + 0.2 cos 2t) * (a0 - sum_{m=1}^{M0} a_m cos(2mt))
#   c_0 = 1.1 a0 - 0.1 a1 = dc_Q
#   c_1 = 0.2 a0 - 1.1 a1 - 0.1 a2  (since 0.2*(2/pi) - 1.1*(4/(3pi)) = (0.4 - 4.4/3)/pi < 0!)
#   c_k = -1.1 a_k - 0.1 a_{k-1} - 0.1 a_{k+1} < 0 for 2 <= k <= M0 - 1
#   c_{M0} = -1.1 a_{M0} - 0.1 a_{M0-1} < 0
#   c_{M0+1} = -0.1 a_{M0} < 0
#   Sum of |c_k| for k >= 1 = -sum_{k=1}^{M0+1} c_k = dc_Q - Q(0) = dc_Q!!
# Wait: check 2-shift correlation bound for D_Q = Q(k) Q(y) - dc_Q^2 = dc_Q Q_osc(k) + dc_Q Q_osc(y) + Q_osc(k) Q_osc(y):
#   Exact same decomposition as pairedAbsDev!
#   D_z = dc_Q Q_osc(k) (eta = 0, L1 mass = dc_Q^2)
#   D_nz = dc_Q Q_osc(y) + Q_osc(k) Q_osc(y) (eta != 0, L1 mass = 2 * dc_Q^2)
#   Exact same complete 2-shift correlation bound:
#     (14 * 8 + 12 * 1) / 4 * dc_Q^4 * sqrt(p) = 31 * dc_Q^4 * sqrt(p)!!
#   AND pointwise bound on D_Q: since 0 <= Q(k) Q(y) <= |T_{1/10}| <= B = 0.81 and dc_Q^2 = 0.432708:
#     |D_Q(x)| <= max(dc_Q^2, B - dc_Q^2) = max(0.432708, 0.377292) = dc_Q^2!!
#     WHOA!! LOOK AT THAT!!
#     For pure sine: |D_{M0}| <= 1 - c^2 = 0.5947 (so (1 - c^2)^2 = 0.3537)!
#     For T_{1/10}:  |D_Q| <= dc_Q^2 = 0.4327 (so dc_Q^4 = 0.1872 — ALMOST HALF!!)!
#     EVEN ON THE DIAGONAL OF D_Q, B = 0.81 CUTS D_Q^2 BY 1.89x!!

print(f"dc_Q = {dc_Q:.10f}, dc_Q^2 = {dc_Q**2:.10f}, mu_Q = {mu_Q:.10f}")
print(f"B = {B}, B - dc_Q^2 = {B - dc_Q**2:.10f} < dc_Q^2 = {dc_Q**2:.10f} -> |D_Q| <= dc_Q^2!")
print(f"D_Q diag factor: dc_Q^4 = {dc_Q**4:.8f} (vs pure sine (1-c^2)^2 = {(1-a0**2)**2:.8f})")

print("\n=== 1. 4-SHIFT + G4 (ZERO E1!) NUMERICAL ESTIMATES FOR T_{1/10} ===")
# Note in Track6.lean `secp256k1_raphLevien_4shift_floors`:
#   interval_fin_pow_sum_abs_le uses PoffStar(2^{255-b2}) + 2^{b2}/p.
for b0, b1, b2 in [(47, 47, 161), (46, 46, 163), (46, 47, 162), (45, 46, 164), (45, 45, 165)]:
    Y_freq = 2**(255 - b2)
    P_eff = PoffStar(Y_freq) + (2**b2) / p
    # Complete 4-shift bound: (104/16) * A^4 * sqrt_p = (13/2) * 1.21^4 * 2^128
    C_4 = 6.5 * (A**4) * sqrt_p * P_eff
    box8 = (B**8) * (2**(-b0) + 2**(-b1)) + (C_4 / (2**b2))**2
    box = box8**(1/8)
    # Floating-point heuristic error allowances (exact rational bounds live in Track6.lean):
    E_abs = mu_Q - 1e-8
    bias = 2e-9
    # MAJ o Poly_2: s * box + (s+1) * bias >= E_abs -> s >= ceil((E_abs - bias)/(box + bias))
    s_poly2 = math.ceil((E_abs - bias) / (box + bias))
    # SYM o AND_2: sqrt(s+1) * box >= E_abs -> s >= ceil((E_abs/box)^2 - 1)
    s_sym = math.ceil((E_abs / box)**2 - 1)
    # 3-NOF: 2^c * box >= E_abs -> c >= ceil(log2(E_abs/box))
    c_nof = math.ceil(math.log2(E_abs / box))
    print(f"  ({b0},{b1},{b2}): P_eff={P_eff:.4f}, box={box:.8f} (1/box={1/box:.4f}), ratio={E_abs/box:.5f} -> MAJ o Poly2 >= {s_poly2}, SYM o AND2 >= {s_sym}, 3-NOF >= {c_nof}")

print("\n=== 2. G4-ONLY (ZERO E1!) 2-PARTY NUMERICAL ESTIMATES FOR T_{1/10} (LEAN CONSTANTS) ===")
# In Track6.lean `secp256k1_pairedSine_G4_only_floors`:
#   For signRank: weighted_partial_to_total_signRank_lower gives:
#     mu_Q <= signRank * (opT_coeff + opE_coeff)
#   where opE_coeff = mu_Q * opChi_coeff + opD_coeff!
#   For MAJ o RealLTF (G4-only, zero E1):
#     mu_Q - opE_coeff <= W * stairConst(2^b) * opT_coeff + (W + 1) * opT_coeff
#     (because |sum T| <= opT * sqrt(XY), and sum |T| >= (mu_Q - opE_coeff) * XY!)
#     Wait: verify! In `secp256k1_pairedSine_G4_only_floors`, check if `partial_thrOfLTF_weightSum_biasAware` gives:
#       (mu_Q - opE_coeff) <= W * stairConst(2^b) * opT_coeff + (W + 1) * opT_coeff
#       => W >= (mu_Q - opE_coeff - opT_coeff) / ((stairConst(2^b) + 1) * opT_coeff)!!
#   Let's compute opT_coeff, opD_coeff, opChi_coeff EXACTLY!
for a in range(194, 200):
    b = 255 - a
    X = 2**a
    Y = 2**b
    XY = X * Y
    P_full = PoffStar(Y) + X / p
    P_s = PStar(Y)
    diag_V = X / 2 + 1.5 * sqrt_p * P_s  # valid count per column

    # T_{1/10} op norm (G4-only): diag <= B^2 * diag_V, offdiag <= (7/2) * A^2 * sqrt_p * P_full
    opT_sq = (B**2) * diag_V + Y * (3.5 * (A**2) * sqrt_p * P_full)
    opT_c = math.sqrt(opT_sq / XY)

    # D_Q op norm (G4-only): diag <= dc_Q^4 * diag_V, offdiag <= 31 * dc_Q^4 * sqrt_p * P_full
    opD_sq = (dc_Q**4) * diag_V + Y * (31.0 * (dc_Q**4) * sqrt_p * P_full)
    opD_c = math.sqrt(opD_sq / XY)

    # chiMat op norm (Track6.lean chiMat_hasOpNormLe_freqSplit): diag = X, offdiag = (Y - 1) * 6 * sqrt_p * PStar(Y)
    opChi_sq = X + (Y - 1) * (6.0 * sqrt_p * P_s)
    opChi_c = math.sqrt(opChi_sq / XY)

    opE_c = mu_Q * opChi_c + opD_c
    sr = mu_Q / (opT_c + opE_c)
    ltf = (mu_Q - opE_c - opT_c) / ((stairConst_two_pow(b) + 1) * opT_c)
    print(f"  G4-only ({a},{b}): opT={opT_c*1e12:.2f}e-12, opD={opD_c*1e12:.2f}e-12, opChi={opChi_c*1e12:.2f}e-12 | signRank >= {sr:,.1f}, MAJ o RealLTF >= {ltf:,.1f}")

print("\n=== 3. G4 + E1 2-PARTY NUMERICAL ESTIMATES FOR T_{1/10} (COMPARISON WITH PURE SINE) ===")
# Under G4 + E1 (floating-point heuristic allowances for lower-order diagonal terms):
#   E_V[T_{1/10}^2] = ((1 + 0.1^2)/2)^2 = 0.505^2 = 0.255025 (whole box: 0.1275125)
#   E_V[D_Q^2] <= E_V[T_{1/10}^2] - dc_Q^4 = 0.255025 - 0.187236 = 0.067789 (whole box: 0.033894)
#   (vs pure sine: E_V[T^2] = 0.25, E_V[D^2] <= 0.25 - 0.16425 = 0.08575)
for a in range(195, 200):
    b = 255 - a
    X = 2**a
    Y = 2**b
    XY = X * Y
    P_full = PoffStar(Y) + X / p
    P_s = PStar(Y)
    # T op norm with E1 (heuristic 1e3*sqrt_p*P_s allowance for diagonal deviation):
    opT_sq = 0.5 * (0.505**2) * X + 1e3 * sqrt_p * P_s + Y * (3.5 * (A**2) * sqrt_p * P_full)
    opT_c = math.sqrt(opT_sq / XY)
    # D_Q op norm with E1 (using exact variance dominance D_Q^2 <= (0.255025 - dc_Q^4) 1_V + D_sq - 2 dc_Q^2 D_Q):
    opD_sq = 0.5 * (0.505**2 - dc_Q**4) * X + 1e3 * sqrt_p * P_s + Y * (31.0 * (dc_Q**4) * sqrt_p * P_full)
    opD_c = math.sqrt(opD_sq / XY)
    opChi_sq = X + (Y - 1) * (6.0 * sqrt_p * P_s)
    opChi_c = math.sqrt(opChi_sq / XY)
    opE_c = mu_Q * opChi_c + opD_c
    sr = mu_Q / (opT_c + opE_c)
    ltf = (mu_Q - 1e-8) / (stairConst_two_pow(b) * opT_c)
    print(f"  G4 + E1 ({a},{b}): opT={opT_c*1e12:.2f}e-12, opD={opD_c*1e12:.2f}e-12 | signRank >= {sr:,.1f}, MAJ o RealLTF >= {ltf:,.1f}")
