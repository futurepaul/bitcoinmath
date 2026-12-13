#!/usr/bin/env python3
"""
Fast Python Eraser 4:
1. Fence B1: Check exact minimum avoiding codimension for X * Y^T at:
   - (m=2, b=2, q=3): does codim 2 avoid I_2? (Yes, 1 row = 0 has codim 2!)
   - (m=3, b=3, q=2): check codim 2 MORE thoroughly (all weight <= 3 L1, etc.)
   - (m=2, b=3, q=2): we ALREADY proved EXHAUSTIVELY codim 2 FAILS! So min codim = 3 = b!
   - (m=2, b=4, q=2): does codim 3 (< b = 4) avoid I_2? Test structured + random!
2. Fence B2: Check odd-b Q_5^{-1}(0) upper bound using M_a(y) = a*y^2 + (a*y)^{2^{b-1}}
   and ILP / greedy / algebraic search on b = 5!
"""
import numpy as np

def gf2_rank_masks(masks):
    basis = []
    for x in masks:
        for b in basis:
            if x ^ b < x:
                x ^= b
        if x:
            basis.append(x)
    return len(basis)

def check_b5_odd_cover():
    """Explore Q_5^{-1}(0) covers over F_2!
    b = 5: |Q_5^{-1}(0)| = 2^9 + 2^4 = 528 (527 nonzero points).
    Each linear 5-sheet has 31 nonzero points.
    Lower bound from our theorem: >= 2^4 + 2 = 18!
    Let's test our M_a(y) = a*y^2 + (a*y)^16 construction over F_{32}!"""
    # F_32 = F_2[x] / (x^5 + x^2 + 1)
    MOD = 0b100101
    def mul(a, b):
        res = 0
        for i in range(5):
            if (b >> i) & 1:
                res ^= (a << i)
        for i in range(9, 4, -1):
            if (res >> i) & 1:
                res ^= (MOD << (i - 5))
        return res
    def pow_f(a, e):
        res = 1
        base = a
        while e:
            if e & 1: res = mul(res, base)
            base = mul(base, base)
            e >>= 1
        return res
    def tr(a):
        s = 0
        x = a
        for _ in range(5):
            s ^= x
            x = mul(x, x)
        return s & 1
    # Check trace pairing is nondegenerate and tr(1) = 1
    assert tr(1) == 1
    # Compute M_a(y) = a*y^2 + (a*y)^16 for a, y in F_32!
    # Check alternating: tr(y * M_a(y)) == 0
    M = [[0]*32 for _ in range(32)]
    for a in range(32):
        for y in range(32):
            val = mul(a, mul(y, y)) ^ pow_f(mul(a, y), 16)
            M[a][y] = val
            assert tr(mul(y, val)) == 0
    # Check symmetry: tr(x * M_a(y)) == tr(y * M_a(x))
    for a in [1, 3, 7]:
        for x in range(32):
            for y in range(32):
                assert tr(mul(x, M[a][y])) == tr(mul(y, M[a][x]))
    # Check kernel size of M_a for a != 0
    for a in range(1, 32):
        ker = [y for y in range(32) if M[a][y] == 0]
        assert len(ker) == 2

    # Pick a hyperplane H of F_32 (e.g. tr(a) = 0, size 16)!
    # Sheet S_a = {(M_a(y), y) : y in F_32} for a in H (16 sheets)!
    # Plus S_inf = {(x, 0) : x in F_32} (1 sheet -> 17 sheets so far!).
    # How many points of Q_5^{-1}(0) are STILL UNCOVERED by these 17 sheets?!
    q5 = set()
    for x in range(32):
        for y in range(32):
            if tr(mul(x, y)) == 0:
                q5.add((x, y))
    assert len(q5) == 528

    covered = set((x, 0) for x in range(32))
    H = [a for a in range(32) if tr(a) == 0]
    assert len(H) == 16
    for a in H:
        for y in range(32):
            covered.add((M[a][y], y))
    uncov = q5 - covered
    print(f"b=5: 17 sheets (S_inf + 16 M_a with tr(a)=0) leave {len(uncov)} uncovered points out of 528!")
    # Wait: how many y-values have uncovered points, and how many points per y?
    ys_uncov = sorted(set(y for x, y in uncov))
    print(f"  # distinct y in uncov: {len(ys_uncov)} (expected 15)")
    # For each y in ys_uncov, what are the uncovered x's?
    # Notice: for y with y^{-3} in H, M_a(y) for a in H hits a 3-dim subspace of y^perp (8 pts),
    # leaving the OTHER coset (8 pts) of that 3-dim subspace inside y^perp!
    # Wait: if we take ANOTHER a0 NOT in H (say a0 = 1), what does S_{a0} cover?
    # S_{a0} covers ONLY 1 point per y in ys_uncov (total 15 of the 120 uncovered points)!
    # WAIT: 120 uncovered points, and each new 5-sheet covers AT MOST 31 points -> needs at least ceil(120/31) = 4 more sheets (total >= 21)!
    # Check greedy / exact cover of uncov using ALL M_a (a not in H) + OTHER 5-sheets!
    # Wait: if we take ALL 16 M_a with tr(a) = 1: how many M_a cover uncov?
    # Wait: for a in H + a0, M_{a + a0}(y) = M_a(y) + M_{a0}(y), which hits the OTHER coset for EVERY y with y^{-3} in H!!
    # So taking ANY a0 not in H + H covers ALL of Q_5^{-1}(0)? No, that's 16 + 16 + 1 = 33 sheets.
    # WAIT A SECOND! What about using 2 sheets of type (x, 0) + 16 sheets?!
    # No, let's check what the MINIMUM number of 5-sheets covering uncov is, AND let's check
    # what a 2^{2k} + 2 = 18 sheet cover would look like!
    # Wait: in b = 3, we had 4 sheets of fam 0 (intersecting y in 2-dim planes through v0 = 7, plus y=0)
    # and 2 sheets of fam 1 (graphs x = M_a y)!
    # CHECK THAT FOR b = 3 vs b = 5!!
    # In b = 3: 4 sheets of fam 0 had:
    #   1 sheet {(x, 0)} (dim 3, y=0)
    #   3 sheets with dim(y-proj) = 2 (each covers 2 pts per y in a plane H_i through v0, 3 planes partition F_2^3 \ {0, v0}!)
    #   + 2 sheets with dim(y-proj) = 3 (graphs x = M y, covering 1 pt per y)!
    #   Total per y != 0, v0: 2 (from 1 plane sheet) + 1 + 1 (from 2 graph sheets) = 4 = 2^{3-1}!!
    # WAIT A SECOND!! GENERALIZE THAT TO b = 5!!
    # For b = 5, each y-fiber has size 2^{5-1} = 16!
    # Suppose we use:
    #   1 sheet {(x, 0)}
    #   m_1 sheets with dim(y-proj) = 4 (hyperplane H_i, each covers 2 pts per y in H_i!)
    #   m_2 sheets with dim(y-proj) = 5 (graphs, each covers 1 pt per y!)
    # Wait: a hyperplane H_i has 15 nonzero y's, so to cover all 31 nonzero y's, wait:
    # A sheet with dim(y-proj) = 3 covers 4 pts per y in a 3-space (7 nonzero y's)!
    # A sheet with dim(y-proj) = 2 covers 8 pts per y in a 2-space (3 nonzero y's)!
    # A sheet with dim(y-proj) = 1 covers 16 pts (ALL of y^perp!) for 1 nonzero y!
    # WAIT A SECOND!!
    # Look at the b = 3 construction again via Klein quadric / hyperbolic quadric Q^+(5, 2) vs Q^+(9, 2)!
    # In Q^+(2b-1, 2): a totally singular b-subspace has 2^b - 1 nonzero points.
    # For b = 5: 527 nonzero points = 17 * 31.
    # Wait: CAN 18 linear 5-sheets cover Q_5^{-1}(0)?!
    # CHECK THE PAIRWISE INTERSECTION / FAMILIES BOUND!!
    # Suppose a sheets in fam 0, c sheets in fam 1, a + c = 18.
    # Notice: for b = 5 (ODD!), two sheets in the SAME family intersect in dim 1, 3, or 5 -> >= 1 nonzero point!
    # Two sheets in OPPOSITE families intersect in dim 0, 2, or 4 -> can be disjoint outside 0!
    # Wait: in our b = 3 6-cover: 4 in fam 0, 2 in fam 1!
    # Can we lift a Kerdock-like construction to b = 5?
    # Wait: how many sheets in b = 5 if we partition Q_5 = Q_2 + Q_3 (or Q_4 + Q_1)?
    # Recall Q_1 + Q_4: we got 2^4 + 2^3 + 1 = 25 sheets!
    # What about using Q_3's 6-cover + Q_2's 3-cover?!
    # Wait: Q_5 = Q_3 + Q_2!
    # For Q_5(z3, z2) = Q_3(z3) + Q_2(z2) = 0:
    #   Case A: Q_3(z3) = 0 AND Q_2(z2) = 0 -> covered by 6 * 3 = 18 sheets!!
    #   Case B: Q_3(z3) = 1 AND Q_2(z2) = 1 -> covered by (2^3 - 1) * (2^2 - 1) = 7 * 3 = 21 sheets (dim 2 + 1 = 3, too small, not dim 5)!
    # WAIT A SECOND!! Can we test in Python if ANY 18, 19, 20, 21, 22, 23, 24 cover exists for Q_5^{-1}(0)?
    # Better: check if we can cover the 120 uncovered points from the 17 sheets above in FEWER than 8 sheets!
    # Let's check what 5-sheets exist that hit a lot of uncov!
    # Every y in ys_uncov satisfies tr(y^{-3}) = 0!
    # Wait: for a FIXED a0 not in H (say a0 = 1), we can pick ANY linear map L : F_32 -> F_32 with ...
    # Even simpler: try adding M_a for a NOT in H greedily!
    rem = set(uncov)
    added = []
    # Also include sheets of the form {(x, y) : y in u^perp, x = u * c + M_a(y)} (rank-4 y-proj!)
    # Check: if y in u^perp, then x = c*u + M_a(y) has tr(x*y) = c*tr(u*y) + tr(M_a(y)*y) = 0!
    # And its dimension is 1 (for c) + 4 (for y in u^perp) = 5!!
    # WAIT A SECOND!!!! STOP EVERYTHING!!!!
    # CHECK HOW MANY UNCOVERED POINTS A SHEET S_{u, a} = {(c*u + M_a(y), y) : c in F_2, y in u^perp} COVERS!!
    best_sheets = []
    for u in range(1, 32):
        uperp = [y for y in range(32) if tr(mul(u, y)) == 0]
        for a in range(32):
            pts = set()
            for y in uperp:
                m = M[a][y]
                pts.add((m, y))
                pts.add((m ^ u, y))
            hit = len(pts & rem)
            if hit >= 16:
                best_sheets.append((hit, u, a, pts))
    best_sheets.sort(key=lambda t: -t[0])
    print(f"  Max hit on 120 uncov by a single S_(u,a) sheet: {best_sheets[0][0] if best_sheets else 0}")
    # Greedy cover of uncov using S_{u, a} AND M_a!
    all_cand = []
    for u in range(1, 32):
        uperp = [y for y in range(32) if tr(mul(u, y)) == 0]
        for a in range(32):
            pts = set()
            for y in uperp:
                m = M[a][y]
                pts.add((m, y))
                pts.add((m ^ u, y))
            all_cand.append((f"S_({u},{a})", pts))
    for a in range(32):
        pts = set((M[a][y], y) for y in range(32))
        all_cand.append((f"M_{a}", pts))
    rem = set(uncov)
    chosen = []
    while rem:
        best = max(all_cand, key=lambda item: len(item[1] & rem))
        chosen.append((best[0], len(best[1] & rem)))
        rem -= best[1]
    print(f"  Greedy cover of remaining 120 uncov took {len(chosen)} extra sheets (total {17 + len(chosen)}): {chosen}")

    # WAIT A SECOND! What if we start from EMPTY and run greedy on ALL candidates (including affine shifts and higher codim y-proj)?
    # Let's check with 2-dim x-kernel sheets too: dim(y-proj) = 3, x-kernel = W (dim 2)!
    # Wait: for W <= F_32 of dim 2, y in W^perp (dim 3), x in W + M_a(y) -> dim 2 + 3 = 5!
    # Number of 2-subspaces of F_32 is (31*30)/6 = 155.
    # Let's check if ANY cover of size <= 20 is found by greedy or if there's an algebraic 2^{b-1} + 2^{b-2} or 2^{b-1} + 2 construction!
    # Wait: check 17 + 8 = 25 vs 2^4 + 2 = 18!
    # Wait: what did the greedy get above?! Let's run and see!

def check_m2_b4_f2_codim3():
    """Check if m = 2, b = 4 over F_2 has a codim-3 avoiding sheet for I_2 (or if min codim = b = 4)!"""
    # Build fiber of I_2 in (F_2^{2x4})^2!
    # How many X in F_2^{2x4} have rank 2? (16-1)*(16-2) = 210!
    # For each rank-2 X, how many Y have X Y^T = I_2? Each of the 2 rows of Y satisfies 2 independent eqs -> 2^2 = 4 choices per row -> 16 Y's per X!
    # Total |fiber| = 210 * 16 = 3360! Super small!
    rows = [np.array([(b >> j) & 1 for j in range(4)], dtype=int) for b in range(16)]
    fiber = []
    for r0 in range(1, 16):
        for r1 in range(1, 16):
            if r0 == r1: continue
            X = np.vstack([rows[r0], rows[r1]]) # 2x4 rank 2
            # Find all y0 with X @ y0 = [1, 0], y1 with X @ y1 = [0, 1]
            y0s = [rows[b] for b in range(16) if (rows[r0] @ rows[b]) % 2 == 1 and (rows[r1] @ rows[b]) % 2 == 0]
            y1s = [rows[b] for b in range(16) if (rows[r0] @ rows[b]) % 2 == 0 and (rows[r1] @ rows[b]) % 2 == 1]
            xflat = X.ravel()
            for y0 in y0s:
                for y1 in y1s:
                    z = np.concatenate([xflat, y0, y1])
                    # pack into 17-bit int (bit 0 = 1)
                    mask = 1
                    for idx in range(16):
                        if z[idx]:
                            mask |= (1 << (idx + 1))
                    fiber.append(mask)
    fiber = np.array(fiber, dtype=np.int64)
    print(f"\nm=2, b=4, q=2, T=I_2: |fiber| = {len(fiber)}")
    # Test if ANY codim-3 sheet avoids fiber!
    # Equivalent: pick 2 independent hyperplanes L1.z = c1, L2.z = c2, check if affine rank+1 < 15!
    # Test structured pairs (e.g. coordinate pairs X_{0,j}=0, X_{1,j}=0 or X_{0,0}=0, X_{0,1}=0) + 1000 random pairs!
    rng = np.random.default_rng(99)
    found = None
    pairs = []
    # All pairs of single coordinates (16 choose 2 = 120)
    for i in range(16):
        for j in range(i+1, 16):
            pairs.append((1 << (i + 1), 1 << (j + 1)))
    # Random pairs
    for _ in range(1000):
        l1 = int(rng.integers(1, 1 << 16)) << 1
        l2 = int(rng.integers(1, 1 << 16)) << 1
        if l1 != l2:
            pairs.append((l1, l2))
    for l1, l2 in pairs:
        # popcount parity
        p1 = np.array([bin(int(x & l1)).count("1") & 1 for x in fiber])
        p2 = np.array([bin(int(x & l2)).count("1") & 1 for x in fiber])
        for c1 in (0, 1):
            for c2 in (0, 1):
                sub = fiber[(p1 == c1) & (p2 == c2)]
                if len(sub) == 0:
                    found = (l1, l2, c1, c2, 0)
                    break
                rk = gf2_rank_masks(sub.tolist())
                if rk < 15: # 17 cols minus 2 constraints = 15 max rank
                    found = (l1, l2, c1, c2, rk)
                    break
            if found: break
        if found: break
    print(f"m=2, b=4, q=2, T=I_2: codim-3 avoiding sheet found in 1120 pairs? {found}")

if __name__ == "__main__":
    check_b5_odd_cover()
    check_m2_b4_f2_codim3()
