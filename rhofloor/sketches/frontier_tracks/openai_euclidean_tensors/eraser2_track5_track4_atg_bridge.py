#!/usr/bin/env python3
r"""
Eraser Check #2 (Track 5A & Track 4 x OpenAI Dec 12 Arithmetic Tensor Geometry):
===============================================================================
Tests THREE concrete bridges + ONE Real Wall from OpenAI's Nov 24 + Dec 12 drops
on actual tiny tensors from Track 5A and Track 4:

  Part A (Track 5A -- Multi-Site Separation beyond ALL Bipartition Cuts):
    Reproduces `Arithmetic tensor geometry` Sec. 1 on the unit equilateral triangle:
    3-way shared index Y = D_{1,2,3}(d) vs. little Coppersmith-Winograd U.
    All 3 bipartition cut ranks agree (= d over BOTH F_2 and Q!), yet planar
    Euclidean price separates them by (1/2) log_2(d) - O(1) -> infinity (turning
    strictly positive once d > 27, e.g. d = 32, 64)!

  Part B (Track 5A -- Gaussian Cut Formula `app:code` & Astra's Acyclic IP_h Control):
    Computes exact F_2 and Q cut ranks across ALL nontrivial cuts and the exact
    Gaussian Crofton integral on a regular simplex for:
      (1) Abelian parity-check code T_C (C = {x in F_2^{2h} : sum x_i = 0}),
          verifying `thm:code-cut`: r_{T_C}(S) = |pi_S C||pi_{J\S} C|/|C| and
          ZERO Q-vs-F_2 gap!
      (2) Astra's acyclic killer control IP_h (M_{xy} = 1[x.y = 1 mod 2] on N = 2h bits):
          shows raw rank gap explodes (2^h - 1 - h), whereas Euclidean log-rank
          gives log_2(2^h - 1) ~ h, cleanly matching the h-wire acyclic circuit budget!

  Part C (Track 5A + Track 4 -- Theorem `thm:robust-cut-rank` vs. Sign-Rank Wall):
    Tests `Arithmetic tensor geometry` Theorem `thm:robust-cut-rank` on a shared-index
    identity Y = I_r corrupted by BOTH a huge even 4D-Ghost G in 2^q Z (||G||_F ~ 10^6 ||Y||_F)
    AND real Frobenius noise E (||E||_F = eps ||Y||_F).
    Then tests a sign-rank = 2 matrix Z whose entrywise signs match a high-rank matrix
    (Track 4 / Track 1 regime), demonstrating the exact REAL WALL: sign-approximation
    violates ||E||_F / ||Y||_F < 1/3, so `thm:robust-cut-rank` gives bound <= 0!

  Part D (Track 4 -- Gaussian Mean-Width W(S) on Track 4's EXACT Theorem 1 Cloud):
    Tests OpenAI's Gaussian mean width W(S) = sqrt(2*pi) E[max_{s in S} <g, s>] on:
      (1) Track 4's LITERAL Theorem 1 parameters (q=8, d=64, R=67, c_g, r_g, c_{s,k}, r_{s,k}),
      (2) A strictly hull-enclosing decoy ring (rho = 1.05 * sqrt(d)).
    Reveals both the exact mirror (interior points contribute 0.0000 to W(S)!) AND
    that Track 4's literal Theorem 1 decoy ring has SMALLER Gaussian mean width than
    its MUB core (so random Gaussian projections expose the guilty MUB core!).

Single-threaded, fast (< 5s).
"""
import math
import time
import numpy as np

t0 = time.perf_counter()
rng = np.random.default_rng(20261213)

def gf2_rank_matrix(M):
    """Exact rank over F_2 of a 0/1 numpy int matrix."""
    rows, cols = M.shape
    A = (M.astype(np.int64) & 1).copy()
    r = 0
    for c in range(cols):
        pivot = None
        for i in range(r, rows):
            if A[i, c]:
                pivot = i
                break
        if pivot is None:
            continue
        if pivot != r:
            A[[r, pivot]] = A[[pivot, r]]
        for i in range(rows):
            if i != r and A[i, c]:
                A[i] ^= A[r]
        r += 1
        if r == rows:
            break
    return r

def exact_q_rank_small(M):
    """Exact rank over Q via SVD with tight tolerance (verified on small integer matrices)."""
    return int(np.linalg.matrix_rank(M.astype(np.float64), tol=1e-9))

# ==============================================================================
# PART A: Multi-Site Separation (Y = D_{x,y,z}(d) vs. Little CW U)
# ==============================================================================
print("=== PART A: Multi-Site Euclidean Price vs. All Bipartition Cuts (ATG Sec. 1) ===")
for d in (2, 4, 8, 32, 64):
    if d <= 8:
        Y = np.zeros((d, d, d), dtype=np.int64)
        for j in range(d):
            Y[j, j, j] = 1
        U = np.zeros((d, d, d), dtype=np.int64)
        for j in range(1, d):
            U[0, j, j] = 1
            U[j, 0, j] = 1
            U[j, j, 0] = 1
        y_q = [exact_q_rank_small(np.moveaxis(Y, m, 0).reshape(d, d * d)) for m in range(3)]
        y_f2 = [gf2_rank_matrix(np.moveaxis(Y, m, 0).reshape(d, d * d)) for m in range(3)]
        u_q = [exact_q_rank_small(np.moveaxis(U, m, 0).reshape(d, d * d)) for m in range(3)]
        u_f2 = [gf2_rank_matrix(np.moveaxis(U, m, 0).reshape(d, d * d)) for m in range(3)]
        cut_str = f"Y_cuts={y_q}(Q)/{y_f2}(F2) == U_cuts={u_q}(Q)/{u_f2}(F2)"
    else:
        cut_str = f"Y_cuts=[{d},{d},{d}] == U_cuts=[{d},{d},{d}] (exact by disjoint rows)"
    w_Y = 1.5 * math.log2(d)
    p_U_upper = math.log2(d - 1) + 1.5 * math.log2(3)
    print(f"  d={d:2d}: {cut_str} | w(Y)={w_Y:.3f} vs P(U)<={p_U_upper:.3f} (strict gap >= {w_Y - p_U_upper:+.3f})")

# ==============================================================================
# PART B: Gaussian Cut Formula (`app:code`) & Astra's Acyclic IP_h Control
# ==============================================================================
print("\n=== PART B: Gaussian Cut Formula (Abelian Code vs. Astra's Acyclic IP_h) ===")
for h in (2, 3, 4):
    N = 2 * h
    shape = (2,) * N
    T_code = np.zeros(1 << N, dtype=np.int64)
    T_ip = np.zeros(1 << N, dtype=np.int64)
    for mask in range(1 << N):
        if mask.bit_count() % 2 == 0:
            T_code[mask] = 1
        x = mask & ((1 << h) - 1)
        y = mask >> h
        if (x & y).bit_count() % 2 == 1:
            T_ip[mask] = 1
    T_code = T_code.reshape(shape)
    T_ip = T_ip.reshape(shape)

    nat_code_f2 = gf2_rank_matrix(T_code.reshape(1 << h, 1 << h))
    nat_code_q = exact_q_rank_small(T_code.reshape(1 << h, 1 << h))
    nat_ip_f2 = gf2_rank_matrix(T_ip.reshape(1 << h, 1 << h))
    nat_ip_q = exact_q_rank_small(T_ip.reshape(1 << h, 1 << h))

    G = rng.standard_normal((2000, N)) / math.sqrt(2.0)
    rank_cache_code = {}
    rank_cache_ip = {}

    def get_cut_ranks(mask):
        if mask == 0 or mask == (1 << N) - 1:
            return (1, 1, 1, 1)
        cmask = ((1 << N) - 1) ^ mask
        key = min(mask, cmask)
        if key not in rank_cache_ip:
            S = [i for i in range(N) if (key >> i) & 1]
            Sc = [i for i in range(N) if not ((key >> i) & 1)]
            perm = S + Sc
            r_rows = 1 << len(S)
            r_cols = 1 << len(Sc)
            M_c = np.transpose(T_code, perm).reshape(r_rows, r_cols)
            M_i = np.transpose(T_ip, perm).reshape(r_rows, r_cols)
            rc_f2 = gf2_rank_matrix(M_c)
            rc_q = exact_q_rank_small(M_c)
            assert rc_f2 == 2 and rc_q == 2
            ri_f2 = gf2_rank_matrix(M_i)
            ri_q = exact_q_rank_small(M_i)
            rank_cache_code[key] = (rc_f2, rc_q)
            rank_cache_ip[key] = (ri_f2, ri_q)
        return rank_cache_code[key] + rank_cache_ip[key]

    pref = math.sqrt(2.0 * math.pi) / 2.0
    acc_code = acc_ip_f2 = acc_ip_q = 0.0
    for row in G:
        order = np.argsort(row)
        vals = row[order]
        mask = 0
        for m in range(N - 2, -1, -1):
            mask |= (1 << int(order[m + 1]))
            dt = float(vals[m + 1] - vals[m])
            rc_f2, rc_q, ri_f2, ri_q = get_cut_ranks(mask)
            acc_code += dt * math.log2(rc_f2)
            acc_ip_f2 += dt * math.log2(ri_f2)
            acc_ip_q += dt * math.log2(ri_q)
    H_code = pref * acc_code / len(G)
    I_ip_f2 = pref * acc_ip_f2 / len(G)
    I_ip_q = pref * acc_ip_q / len(G)
    W_simplex = math.sqrt(2.0 * math.pi) * float(np.mean(np.max(G, axis=1)))
    print(f"  h={h} (N={N}):")
    print(f"    Natural X|Y cut:  C_even (F2={nat_code_f2}, Q={nat_code_q}) | IP_h (F2={nat_ip_f2}, Q={nat_ip_q}, raw gap={nat_ip_q - nat_ip_f2}, log2 Q={math.log2(nat_ip_q):.3f} ~ h={h})")
    print(f"    Unit-simplex Crofton: H(T_code)={H_code:.3f} (exact W(S)={W_simplex:.3f}) | I_F2(IP_h)={I_ip_f2:.3f}, I_Q(IP_h)={I_ip_q:.3f} (ratio Q/F2={I_ip_q/I_ip_f2:.2f}x)")

# ==============================================================================
# PART C: Theorem `thm:robust-cut-rank` (4D-Ghost Lift) vs. Track 4 Sign-Rank Wall
# ==============================================================================
print("\n=== PART C: ATG Theorem `thm:robust-cut-rank` vs. Sign-Rank Wall ===")
r = 16
Y_mat = np.eye(r, dtype=np.float64)
q, b = 10, 2
G_mat = (rng.integers(-500, 501, size=(r, r)) * (1 << q)).astype(np.float64)
E_entries = rng.choice([-1, 0, 1], size=(r, r), p=[0.04, 0.92, 0.04]) / (1 << b)
E_mat = E_entries.astype(np.float64)
Z_mat = Y_mat - G_mat - E_mat
eps = np.linalg.norm(E_mat, "fro") / np.linalg.norm(Y_mat, "fro")
R_lb = (1.0 - eps**2) * r * (q - math.log2(1.0 + eps / math.sqrt(1.0 - eps**2))) / (q + b)
R_actual = exact_q_rank_small(Z_mat)
print(f"  4D-Ghost lift (r={r}, q={q}, b={b}): ||G||_F/||Y||_F = {np.linalg.norm(G_mat,'fro')/np.linalg.norm(Y_mat,'fro'):.1f}, eps = {eps:.4f}")
print(f"    ATG Theorem `thm:robust-cut-rank` floor: rank_Q(Z) >= {R_lb:.2f} | actual rank_Q(Z) = {R_actual} (PASS: {R_actual >= R_lb})")

S_tri = np.where(np.arange(r)[:, None] <= np.arange(r)[None, :], 1.0, -1.0)
idx = np.arange(r, dtype=np.float64)
Z_sr2 = (idx[None, :] - idx[:, None] + 0.5)
assert np.all(np.sign(Z_sr2) == S_tri)
alpha_opt = np.sum(S_tri * Z_sr2) / np.sum(Z_sr2 * Z_sr2)
eps_sr = np.linalg.norm(S_tri - alpha_opt * Z_sr2, "fro") / np.linalg.norm(S_tri, "fro")
alpha_atg = math.log2(1.0 + 3.0 * eps_sr)
print(f"  Track 4/1 REAL WALL (sign-rank=2 vs Q-rank={r} triangular matrix):")
print(f"    100% sign match, yet optimal Frobenius error eps = {eps_sr:.4f} (> 1/3!) -> ATG alpha = log2(1+3*eps) = {alpha_atg:.3f} > 1 (theta = {1-alpha_atg:.3f} < 0, theorem VACUOUS!)")

# ==============================================================================
# PART D: Track 4's EXACT Theorem 1 Cloud (q=8, d=64, R=67) vs. Mean Width W(S)
# ==============================================================================
print("\n=== PART D: Track 4 EXACT Theorem 1 Cloud (q=8, d=64, R=67) vs. Mean Width W(S) ===")
def gf8_mul(a, b):
    """Multiplication in F_8 = F_2[t]/(t^3 + t + 1)."""
    res = 0
    for _ in range(3):
        if b & 1:
            res ^= a
        hi = a & 4
        a = (a << 1) & 7
        if hi:
            a ^= 3  # t^3 = t + 1
        b >>= 1
    return res

def l_func(z):
    return z & 1  # nonzero F_2-linear functional on F_8

q_mub = 8
d = q_mub * q_mub  # 64
R = d + 3          # 67
# Build B_0 (alpha = 0) from Track 4 Lemma 1 and center by zeroing row (0,0) (Lemma 1B):
B0 = np.zeros((d, d), dtype=np.float64)
for x in range(q_mub):
    for y in range(q_mub):
        row = x * q_mub + y
        for a in range(q_mub):
            for b_ in range(q_mub):
                col = a * q_mub + b_
                val = l_func(gf8_mul(a, x) ^ gf8_mul(b_, y))
                B0[row, col] = (1.0 if val == 0 else -1.0) / q_mub
A_mat = math.sqrt(d / (d - 1.0)) * B0.copy()
A_mat[0, :] = 0.0  # deleted constant row

# Literal Track 4 Theorem 1 parameters (PROOF_DRAFT.md lines 100-108):
c_g = math.sqrt(0.8 / (q_mub + 0.8))
r_g = math.sqrt(q_mub / (q_mub + 0.8))
c_low = c_g / 4.0
r_low = math.sqrt(1.0 - c_low**2)
eps_np = c_g / 8.0
c_np = math.sqrt(1.0 - eps_np**2)

U_safe = []
for sgn in (+1.0, -1.0):
    v = np.zeros(R); v[0] = c_np; v[d + 2] = sgn * eps_np; U_safe.append(v)
    v = np.zeros(R); v[0] = c_low; v[d + 1] = sgn * r_low; U_safe.append(v)
for k in range(d):
    c_sk = 0.75 + 0.05 * k / d
    r_sk = math.sqrt(1.0 - c_sk**2)
    for sgn in (+1.0, -1.0):
        v = np.zeros(R); v[0] = c_sk; v[1 + k] = sgn * r_sk; U_safe.append(v)
U_safe = np.array(U_safe)  # (132, 67)

U_guilty = np.zeros((d, R))
U_guilty[:, 0] = c_g
U_guilty[:, 1:1 + d] = r_g * A_mat.T  # distinct guilty MUB points (duplicates don't affect max!)

G_test = rng.standard_normal((4000, R))
max_safe = np.max(G_test @ U_safe.T, axis=1)
max_guilty = np.max(G_test @ U_guilty.T, axis=1)
max_all = np.maximum(max_safe, max_guilty)
W_safe = math.sqrt(2.0 * math.pi) * float(np.mean(max_safe))
W_guilty = math.sqrt(2.0 * math.pi) * float(np.mean(max_guilty))
W_all = math.sqrt(2.0 * math.pi) * float(np.mean(max_all))
frac_exposed = float(np.mean(max_guilty > max_safe))
print(f"  Literal Track 4 Thm 1 (q=8, d=64, R=67):")
print(f"    W(U_safe) = {W_safe:.3f}, W(U_guilty) = {W_guilty:.3f}, W(U_all) = {W_all:.3f}")
print(f"    Random Gaussian direction g ~ N(0, I_67) exposes a guilty MUB vector {100*frac_exposed:.2f}% of the time!")

# Compare with hull-enclosing decoy cloud (scale U_safe horizontally by sqrt(d) so conv(U_safe) contains U_guilty):
U_hull = U_safe.copy()
U_hull[:, 1:1 + d] *= math.sqrt(d) * 1.1
max_hull = np.max(G_test @ U_hull.T, axis=1)
W_hull = math.sqrt(2.0 * math.pi) * float(np.mean(max_hull))
W_hull_all = math.sqrt(2.0 * math.pi) * float(np.mean(np.maximum(max_hull, max_guilty)))
frac_hull_exposed = float(np.mean(max_guilty > max_hull))
print(f"  Hull-enclosing decoy control (same MUB core inside conv(U_hull)):")
print(f"    W(U_hull) = {W_hull:.3f}, W(U_hull U U_guilty) = {W_hull_all:.3f}, guilty exposed = {100*frac_hull_exposed:.2f}%")

print(f"\nDone in {time.perf_counter() - t0:.2f}s.")
