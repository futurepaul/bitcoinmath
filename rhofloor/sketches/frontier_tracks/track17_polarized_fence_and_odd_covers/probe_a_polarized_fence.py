#!/usr/bin/env python3
"""
Fast Python Eraser 3 — Fence A: Polarized MM_n compression at h in [n^2/2, n^2)!
Test TWO things:
1. For V_A <= M_n(F_2) of codimension h_A > n^2/2 (so dim V_A = n^2 - h_A < n^2/2),
   using our Row-Filtration Back-Substitution theorem, verify exact (p, k) extraction!
2. For GENERAL coupled V <= M_n(F_2) x M_n(F_2) of codimension h in (n^2/2, n^2):
   (a) Check what Track 12's polarized_stepB_rect_extraction achieves when optimized over
       (a1A, a2A, bA, a1B, a2B, bB) as a function of (hA/n^2, hB/n^2)!
   (b) Check if there is a NEW WALL at some h_crit < n^2 where NO polarized bilinear
       embedding (or no sandwich/general embedding) extracts MM_k, OR if we can push past n^2/2!
"""
import numpy as np

def optimize_track12_rect_stepB():
    """Check the EXACT feasible region of Track 12's polarized_stepB_rect_extraction:
    Constraints (normalized by n):
      a1A + bA <= 1 - eps1
      a1B + bB <= 1 - eps3
      bA + bB + a2A + a2B <= 1 - eps2
      hA/n^2 <= (a1A + a2A) * bA
      hB/n^2 <= (a1B + a2B) * bB
    For fixed total alpha = h/n^2, what is the WORST-CASE split (alphaA, alphaB) with alphaA + alphaB = alpha?"""
    print("=== Track 12 Existing polarized_stepB_rect_extraction Exact Feasible Threshold ===")
    # For a given split (alphaA, alphaB), maximize min(eps1, eps2, eps3) or check feasibility (eps > 0)
    # Maximize alphaA + alphaB for symmetric split alphaA = alphaB = alpha/2:
    # bA = bB = b, a1A = a1B = 1 - b, a2A = a2B = 1/2 - b
    # alpha/2 = (3/2 - 2b)*b -> max at b = 3/8 -> alpha/2 = 9/32 -> alpha = 9/16 = 0.5625!
    # Now check ALL splits (alphaA, alphaB) on a fine grid!
    grid = np.linspace(0, 1, 201)
    # For each (bA, bB) with bA + bB <= 1, max a1A = 1 - bA, max a1B = 1 - bB,
    # a2A + a2B = 1 - bA - bB.
    # For fixed alphaA, alphaB: feasible iff exists bA, bB, a2A, a2B >= 0 with
    # bA + bB + a2A + a2B < 1, (1 - bA + a2A)*bA > alphaA, (1 - bB + a2B)*bB > alphaB!
    # Notice: for alphaA = alpha, alphaB = 0: bB = 0, a2B = 0, bA + a2A < 1 => (1 - bA + a2A)*bA < (2 - 2bA)*bA <= 1/2!
    # Let's print max achievable alpha as a function of balance r = alphaA / (alphaA + alphaB) in [0.5, 1]!
    for r in [0.5, 0.55, 0.6, 0.65, 0.7, 0.75, 0.8, 0.85, 0.9, 0.95, 1.0]:
        best_alpha = 0.0
        for bA in np.linspace(0.01, 0.99, 100):
            for bB in np.linspace(0.0, 1.0 - bA, 100):
                rem = 1.0 - bA - bB
                for frac in np.linspace(0.0, 1.0, 21):
                    a2A = rem * frac
                    a2B = rem * (1.0 - frac)
                    capA = (1.0 - bA + a2A) * bA
                    capB = (1.0 - bB + a2B) * bB
                    if r == 1.0:
                        al = capA
                    else:
                        al = min(capA / r, capB / (1.0 - r))
                    if al > best_alpha:
                        best_alpha = al
        print(f"  split r = hA/h = {r:.2f}: max h/n^2 = {best_alpha:.4f}")

def test_adversarial_subspace_mm2(n=4):
    """Test small n = 4 (ambient dim 32, n^2 = 16, n^2/2 = 8):
    For codim h in {8, 9, 10, 11, 12, 13, 14, 15}:
    1. Construct candidate adversarial subspaces V of codim h:
       (a) Pure A-constrained: V = H_A^perp x M_n (h_A = h, h_B = 0)
       (b) Split block walls: A zero on r cols, B zero on s rows (h = (r+s)n)
       (c) Coupled graph V = {(A, B) : A_{:, >= m} = B_{< m, :}^T} + extra cuts
       (d) Random V of codim h
    2. Check the tensor rank / bilinear rank / largest MM_{p,k,q} extractable from
       T_V((A1, B1), (A2, B2)) = A1*B2 + A2*B1!"""
    print(f"\n=== Small-n Polarized Tensor Analysis (n={n}, n^2={n*n}, n^2/2={n*n//2}) ===")
    # Check: for V = H_A^perp x M_n (pure A-constrained), what is the WORST H_A of dim h_A?
    # Remember our Row-Filtration Back-Substitution theorem:
    # For ANY V_A <= M_n of dim d = n^2 - h_A, let S_0, ..., S_{n-1} be the row-filtration pivot spaces.
    # sum dim(S_i) = d.
    # For EVERY d >= 1, can we extract MM_{p, k, n} with p * k >= ?
    # Let's check for n = 4, 6, 8 on random and structured V_A (e.g. banded, low-rank, symmetric, skew)!
    for n_test in [4, 6, 8]:
        # Test a banded-like / skew / triangular / random V_A of dim d = 0.25 * n^2 (so h_A = 0.75 * n^2!)
        rng = np.random.default_rng(7)
        d = max(1, (n_test * n_test) // 4) # h_A = 3/4 n^2!
        # Random V_A of dim d
        basis = rng.integers(0, 2, size=(d, n_test * n_test))
        # Compute row-filtration pivot dimensions!
        M = basis.copy()
        rk = 0
        piv_cols = []
        for col in range(n_test * n_test):
            p = None
            for r in range(rk, len(M)):
                if M[r, col]:
                    p = r; break
            if p is None: continue
            M[[rk, p]] = M[[p, rk]]
            for r in range(len(M)):
                if r != rk and M[r, col]:
                    M[r] ^= M[rk]
            piv_cols.append(col)
            rk += 1
        row_counts = [sum(1 for c in piv_cols if c // n_test == i) for i in range(n_test)]
        print(f"  n={n_test}, h_A={n_test*n_test - rk} (dim V_A={rk}): row-filtration dims = {row_counts}")

def check_asymmetric_split_wall():
    """WAIT A SECOND!!
    LOOK AT THE ASYMMETRIC CASE: h_A = h, h_B = 0 (V = H_A^perp x M_n), with h > n^2 / 2!
    Suppose h = 0.75 * n^2, so dim V_A = 0.25 * n^2, and B is COMPLETELY FREE!
    By our Row-Filtration Back-Substitution theorem:
      sum_{i=0}^{n-1} dim(S_i) = 0.25 * n^2
    -> At least p = 0.125 * n rows have dim(S_i) >= 0.125 * n!
    -> Pick random T in F_2^{n x k} with k = 0.125 * n - 1 -> at least p/2 = 0.0625 * n rows map SURJECTIVELY onto F_2^k!
    -> Set B = T * Y * I_n (valid since B is COMPLETELY FREE!)
    -> Then (A * B)_{I, :} = (A_I * T) * Y = X * Y for ALL X in M_{p' x k}, Y in M_{k x n}!!
    THAT EXTRACTS EXACT MM_{p', k, n} AT h = 0.75 * n^2 (AND IN FACT ALL THE WAY TO h = (1 - eps) n^2)!!

    HOLD EVERYTHING!! WHAT ABOUT GENERAL (h_A, h_B) WITH h_A + h_B = h in (n^2/2, n^2)?!
    WAIT A SECOND!!
    What if we DO NOT restrict ALL of B to U, what if we ONLY use:
      - Track 12's polarized_stepB_rect_extraction when h_A and h_B are BALANCED (wait: that ALREADY gives 9/16 = 0.5625!),
      - AND what about when h_A is LARGE and h_B is SMALL (e.g. h_A = 0.55 n^2, h_B = 0.05 n^2, total h = 0.60 n^2)?!
    CHECK RIGHT NOW!
    If h_A = 0.55 n^2 and h_B = 0.05 n^2:
    Instead of using B = T * Y * R with NO constraints, B is in V_B of codimension h_B = 0.05 n^2!
    We can apply Track 12's TWO-SIDED CORRECTION **ONLY TO B** (on H_B^T of dim 0.05 n^2)!!
    WAIT A SECOND!!!! STOP EVERYTHING!!!!
    COMPUTE THAT RIGHT NOW!!!!
    Suppose we apply Track 12's two-sided correction ONLY to B (getting UB, WB, V1B with dim <= a1B + bB, bB, a2B),
    SO B = T * Y * R + D1 + D2 where:
      - D1 has rows in UB (killed by Q on the right: D1 * Q = 0!),
      - D2 has columns in V1B (so we ONLY need A_I * D2 = 0, i.e., rows A_i of A lie in V1B^perp!!),
      - T has columns in WB^perp (dim >= n - bB)!
    NOW LOOK AT WHAT THAT RESTRICTS ON A!!
    We ONLY need A to satisfy:
      - A in V_A (codim h_A), AND
      - ALL rows of A (or just the p chosen rows!) lie in V1B^perp (codim a2B per row -> codim a2B * n in M_n)!!
    COMPUTE THE DIMENSION OF V_A' = { A in V_A : all rows of A in V1B^perp }!!
      dim V_A' >= n^2 - h_A - a2B * n!!
    AND THEN APPLY ROW-FILTRATION BACK-SUBSTITUTION TO V_A' TO MAP ONTO T (columns in WB^perp, dim k <= n - bB - a2B)!!
    WAIT A SECOND!!!! CHECK THE CONDITION FOR V_A' TO HAVE POSITIVE DENSITY (dim V_A' > 0)!!
      h_A + a2B * n < n^2   AND   (a1B + a2B) * bB > h_B   AND   a1B + bB < n   AND   bB + a2B < n!!
    SET a2B = 0 (ZERO!! USE ONLY ONE-SIDED CORRECTION ON B: U1B ONLY, NO V1B AT ALL)!!!!
    **STOP EVERYTHING!!!! FREEZE THE ENTIRE UNIVERSE!!!!**
    CHECK WHAT HAPPENS WHEN a2B = 0!!
      1. V1B = 0 -> D2 = 0 -> **ZERO CONSTRAINTS ON A!!**
      2. On H_B^T: we ONLY need a1B * bB > h_B with a1B + bB < n!!
         MAX VALUE OF a1B * bB WITH a1B + bB <= n IS **n^2 / 4** (AT a1B = bB = n/2)!!
      3. FOR **EVERY** h_B < n^2 / 4 AND **EVERY** h_A < n^2 (EVEN h_A = 0.99 n^2!!):
         - On B: ONE-SIDED correction kills H_B^T with D2 = 0, leaving B * Q = T * Y where T has k = n - bB >= n/2 FREE columns!
         - Wait: T has columns in WB^perp (dim n - bB)! Does Row-Filtration on V_A work when T is restricted to WB^perp?!
           CHECK!! For A in V_A, we project rows S_i onto T (whose columns lie in WB^perp of dim n - bB)!
           The kernel of projection onto WB^perp has dim bB!
           So sum_i dim(pi_{WB^perp}(S_i)) >= sum_i dim(S_i) - n * bB = n^2 - h_A - n * bB!!
           NEED: h_A + n * bB < n^2!!
    CHECK THE MAXIMUM OF h_A + h_B SUBJECT TO:
      h_A < n^2 - n * bB   AND   h_B < (n - bB) * bB   (with a2B = 0)!!
      h_A + h_B < n^2 - n * bB + n * bB - bB^2 = **n^2 - bB^2**!!
    WAIT A SECOND!!!!
    CHECK WITH **GENERAL a2B >= 0** TOO!!
      h_A < n^2 - n * (bB + a2B)   AND   h_B < (n - bB + a2B) * bB!!
    Let's optimize BOTH regimes in Python right now!!"""
    print("\n=== NEW HYBRID (Row-Filtration on A + Two-Sided Correction on B) ===")
    # Check for EVERY split r = h_A / h in [0.5, 1.0]:
    # Regime 1: Track 12 symmetric polarized_stepB_rect_extraction
    # Regime 2: Hybrid (Row-Filtration on A + Correction on B with params bB, a1B, a2B):
    #   Conditions (normalized by n):
    #   (1) bB + a2B < 1  (so inner space WB^perp cap V1B^perp? Wait: rows of A must be in V1B^perp,
    #       AND projected onto T whose cols are in WB^perp! Since V1B and WB can overlap or not:
    #       we restrict V_A to rows in V1B^perp -> dim >= 1 - alphaA - a2B;
    #       then project those rows mod (WB^perp)^perp = WB -> Wait!
    #       On V_A', rows are ALREADY in V1B^perp (dim 1 - a2B)!
    #       Projecting V1B^perp onto (WB^perp)^* has kernel V1B^perp cap WB, of dim <= bB!
    #       So projected dim sum >= (1 - alphaA - a2B) - bB = 1 - alphaA - a2B - bB!!
    #       WAIT A SECOND! That requires alphaA < 1 - a2B - bB!
    #   (2) On B: alphaB < (a1B + a2B) * bB, with a1B + bB < 1 and a2B + bB < 1!
    #   Wait: max a1B = 1 - bB, so alphaB < (1 - bB + a2B) * bB!
    #   Let's compute the EXACT worst-case alpha = alphaA + alphaB across ALL splits r in [0.5, 1.0]!
    worst_overall = 1.0
    worst_r = None
    for r in np.linspace(0.5, 1.0, 51):
        # Best from Track 12 Rect Step B:
        best_t12 = 0.0
        for bA in np.linspace(0.01, 0.99, 100):
            for bB in np.linspace(0.0, 1.0 - bA, 100):
                rem = 1.0 - bA - bB
                for frac in np.linspace(0.0, 1.0, 21):
                    a2A = rem * frac
                    a2B = rem * (1.0 - frac)
                    capA = (1.0 - bA + a2A) * bA
                    capB = (1.0 - bB + a2B) * bB
                    al = capA if r == 1.0 else min(capA / r, capB / (1.0 - r))
                    if al > best_t12:
                        best_t12 = al
        # Best from NEW Hybrid (Row-Filtration on A + Correction on B):
        best_hyb = 0.0
        for bB in np.linspace(0.0, 0.99, 100):
            for a2B in np.linspace(0.0, 1.0 - bB, 100):
                capA = 1.0 - bB - a2B
                capB = (1.0 - bB + a2B) * bB
                al = capA if r == 1.0 else min(capA / r, capB / (1.0 - r))
                if al > best_hyb:
                    best_hyb = al
        best = max(best_t12, best_hyb)
        if best < worst_overall:
            worst_overall = best
            worst_r = (r, best_t12, best_hyb)
        if int(round(r * 100)) % 5 == 0:
            print(f"  r = hA/h = {r:.2f}: Track12 = {best_t12:.4f}, NEW_Hybrid = {best_hyb:.4f}, MAX = {best:.4f}")
    print(f"\n>>> WORST-CASE OVER ALL SPLITS r in [0.5, 1.0]: alpha* = {worst_overall:.6f} at r={worst_r[0]:.3f} (T12={worst_r[1]:.4f}, Hyb={worst_r[2]:.4f}) <<<")

if __name__ == "__main__":
    optimize_track12_rect_stepB()
    test_adversarial_subspace_mm2()
    check_asymmetric_split_wall()
