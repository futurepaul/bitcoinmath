#!/usr/bin/env python3
"""
Fast Python Eraser 6:
1. Check m=3, b=3, q=2 for codim-2 avoiding sheets across ALL rank classes of T:
   T = I_3, diag(1,1,0), diag(1,0,0), 0!
2. Check if m=2, b=3 over F_3 has ANY codim-2 avoiding sheet (quick random + structured check)!
3. Check if our 2-strip / multi-L' idea beats 24 sheets on Q_5^{-1}(0) (can we get 22 or 20 or 18?)!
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

def check_m3_b3_f2_all_targets():
    # Generate all 3x3 matrices over F_2 (512)
    mats = [np.array([[(bits >> (3*i+j)) & 1 for j in range(3)] for i in range(3)], dtype=int)
            for bits in range(512)]
    # Check T = I_3, diag(1,1,0), diag(1,0,0)
    # For T = I_3: |GL_3| = 168. We already checked 3171 L1's. Let's check 10000 random L1's!
    # For T = diag(1,1,0): build fiber (note: X row 2 can be anything orth to Y rows 0,1? Easy to sample/build!)
    # Wait: 512 * 512 = 262144 pairs — super fast with dict by matrix!
    # Actually just compute X @ Y.T for rank 2 T:
    # Even simpler: check T = I_3 with 5000 random + structured L1 (bitmask fast!)
    gl3 = []
    for M in mats:
        det = (M[0,0]*(M[1,1]*M[2,2] - M[1,2]*M[2,1])
             - M[0,1]*(M[1,0]*M[2,2] - M[1,2]*M[2,0])
             + M[0,2]*(M[1,0]*M[2,1] - M[1,1]*M[2,0])) % 2
        if det == 1:
            adj = np.zeros((3, 3), dtype=int)
            for i in range(3):
                for j in range(3):
                    sub = np.delete(np.delete(M, i, axis=0), j, axis=1)
                    adj[j, i] = (sub[0,0]*sub[1,1] - sub[0,1]*sub[1,0]) % 2
            Y = adj.T % 2
            z = np.concatenate([M.ravel(), Y.ravel()])
            mask = 1
            for k in range(18):
                if z[k]: mask |= (1 << (k + 1))
            gl3.append(mask)
    gl3 = np.array(gl3, dtype=np.int64)
    rng = np.random.default_rng(2026)
    found = None
    # Test all 18 coord + all 153 pairs + all 816 triples + 3000 random
    cands = []
    for i in range(18):
        cands.append(1 << (i + 1))
    for i in range(18):
        for j in range(i+1, 18):
            cands.append((1 << (i + 1)) | (1 << (j + 1)))
    for i in range(18):
        for j in range(i+1, 18):
            for k in range(j+1, 18):
                cands.append((1 << (i + 1)) | (1 << (j + 1)) | (1 << (k + 1)))
    for _ in range(3000):
        cands.append(int(rng.integers(1, 1 << 18)) << 1)
    for l1 in cands:
        p1 = np.array([bin(int(x & l1)).count("1") & 1 for x in gl3])
        for c1 in (0, 1):
            sub = gl3[p1 == c1]
            if gf2_rank_masks(sub.tolist()) < 18:
                found = (l1, c1, len(sub))
                break
        if found: break
    print(f"m=3, b=3, q=2, T=I_3: codim-2 avoiding sheet in {len(cands)} L1's? {found}")

    # Also check T = diag(1, 1, 0) for codim-1 (already proved impossible!) and codim-2!
    # Build fiber of T = diag(1, 1, 0):
    # Rows 0,1 of X must be independent (7*6 = 42 pairs? Wait: 7*6 = 42 ordered pairs of distinct nonzero vectors in F_2^3),
    # row 2 of X can be ANY vector in F_2^3 (8 choices -> wait: if row 2 of X is in span(row0,row1), row 2 of Y must be orth to all 3;
    # better: for each X (512), solve X @ y0 = [1,0,0], X @ y1 = [0,1,0], X @ y2 = [0,0,0]!)
    T2 = np.diag([1, 1, 0])
    fiber2 = []
    vecs = [np.array([(b >> j) & 1 for j in range(3)], dtype=int) for b in range(8)]
    for X in mats:
        # find y0, y1, y2
        y0s = [v for v in vecs if np.array_equal((X @ v) % 2, [1, 0, 0])]
        if not y0s: continue
        y1s = [v for v in vecs if np.array_equal((X @ v) % 2, [0, 1, 0])]
        if not y1s: continue
        y2s = [v for v in vecs if np.array_equal((X @ v) % 2, [0, 0, 0])]
        if not y2s: continue
        xf = X.ravel()
        for y0 in y0s:
            for y1 in y1s:
                for y2 in y2s:
                    z = np.concatenate([xf, y0, y1, y2])
                    mask = 1
                    for k in range(18):
                        if z[k]: mask |= (1 << (k + 1))
                    fiber2.append(mask)
    fiber2 = np.array(fiber2, dtype=np.int64)
    print(f"m=3, b=3, q=2, T=diag(1,1,0): |fiber| = {len(fiber2)}, affine rank+1 = {gf2_rank_masks(fiber2.tolist())}/19")
    found2 = None
    for l1 in cands[:500]:
        p1 = np.array([bin(int(x & l1)).count("1") & 1 for x in fiber2])
        for c1 in (0, 1):
            sub = fiber2[p1 == c1]
            if gf2_rank_masks(sub.tolist()) < 18:
                found2 = (l1, c1, len(sub))
                break
        if found2: break
    print(f"m=3, b=3, q=2, T=diag(1,1,0): codim-2 avoiding sheet in 500 L1's? {found2}")

def check_b5_beat_24():
    """Can we beat 24 sheets on Q_5^{-1}(0) using a 2-hyperplane / 2-L' split?!
    Let's test in 1 second!
    Recall: in Q_4 (F_2^8):
      Take two totally singular 4-subspaces L0, L1 of Q_4 with dim(L0 cap L1) = 2 (or 3! Wait: two maximal
      singular 4-subspaces of Q_4 have dim(L0 cap L1) in {0, 2, 4} (same fam) or {1, 3} (opp fam)!).
      Pick L0 = {(x', 0)} and L1 with dim(L0 cap L1) = 3! (Opposite family: e.g., L1 = {(x0,x1,x2,0; 0,0,0,y3)}!)
      Check! L0 + L1 has dim 4 + 4 - 3 = 5 <= 7!
      In fact L0 and L1 BOTH lie in the hyperplane H = {y0 = 0} (Wait: in Q_4, coords (x1,x2,x3,x4; y1,y2,y3,y4),
      L0 = {y1=y2=y3=y4=0}, L1 = {x4=0, y1=y2=y3=0} -> BOTH lie in H = {y1=0}!!).
      Split F_2^8 into H = {y1=0} (128 pts -> 8 cosets of L0) and H^c = {y1=1} (128 pts -> 8 cosets of L1)!
      Let's check HOW MANY points of {y0 = 0} cap Q_5^{-1}(0) are left uncovered by those 16 sheets!"""
    # Coords: x = (x0, x1, x2, x3, x4), y = (y0, y1, y2, y3, y4)
    # Q_5(x, y) = sum x_i y_i mod 2
    q5 = set()
    for bits in range(1024):
        x = bits & 31
        y = (bits >> 5) & 31
        if bin(x & y).count("1") % 2 == 0:
            q5.add((x, y))
    assert len(q5) == 528

    # Helper: given a 4-dim totally singular subspace L' of Q_4 (in bits 1..4 of x and 1..4 of y)
    # and a translate t = (tx, ty) in F_2^8, build the 5-dim linear sheet S(L', t) in Q_5^{-1}(0):
    #   { (x0, x') , (y0, y') } = y0 * ((tx.ty, tx), (1, ty)) + ((omega4(t, z'), z'_x), (0, z'_y)) for z' in L', y0 in F_2!
    def build_sheet(L_pts, tx, ty):
        # tx, ty are 4-bit ints (coords 1..4)
        pts = set()
        t_dot = bin(tx & ty).count("1") & 1
        for zx, zy in L_pts:
            om = (bin(tx & zy).count("1") + bin(ty & zx).count("1")) & 1
            # y0 = 0:
            x_full = (zx << 1) | om
            y_full = (zy << 1) | 0
            pts.add((x_full, y_full))
            # y0 = 1:
            x_full1 = ((zx ^ tx) << 1) | (om ^ t_dot)
            y_full1 = ((zy ^ ty) << 1) | 1
            pts.add((x_full1, y_full1))
        assert len(pts) == 32
        assert pts.issubset(q5)
        return pts

    # L0 = {(zx, 0) : zx in 0..15}
    L0 = [(zx, 0) for zx in range(16)]
    # L1 = {(zx, zy) : bit 3 of zx = 0, bits 0..2 of zy = 0} -> dim 4, tot sing!
    # Wait: bit 3 of zx is 0, bit 3 of zy is free -> zx & zy = 0 always!
    L1 = [(zx, zy) for zx in range(8) for zy in (0, 8)]
    # Check cosets in {y1 = 0} (bit 0 of ty = 0):
    # For L0: ty ranges over {0, 2, 4, 6, 8, 10, 12, 14} (8 cosets, tx = 0)!
    # For L1: H^c = {bit 0 of ty = 1}: ty ranges over {1, 3, 5, 7} (bit 3 of ty = 0), tx in {0, 8} (bit 3 of tx in {0, 1}) -> 8 cosets!
    cov = set()
    for ty in range(0, 16, 2):
        cov |= build_sheet(L0, 0, ty)
    for ty in (1, 3, 5, 7):
        for tx in (0, 8):
            cov |= build_sheet(L1, tx, ty)
    # Check if ALL of {y0 = 1} is covered!
    uncov = q5 - cov
    uncov_y1 = [p for p in uncov if p[1] & 1]
    print(f"\nb=5 2-L' split (16 sheets): uncovered in y0=1: {len(uncov_y1)}, total uncovered in y0=0: {len(uncov)}")
    # Compare with single-L0 (16 sheets): single-L0 left 256 + 16 - 31 = 241 pts in y0=0!
    cov0 = set()
    for ty in range(16):
        cov0 |= build_sheet(L0, 0, ty)
    print(f"b=5 1-L0 split (16 sheets): total uncovered in y0=0: {len(q5 - cov0)}")
    # Wait: how many lifted Q_4 sheets cover uncov?
    # Notice: uncov lies in {y0 = 0}, and in Q_4 (bits 1..4), which Q_4 points have BOTH or ONE x0 uncovered?
    q4_need = set((x >> 1, y >> 1) for x, y in uncov)
    print(f"  Distinct Q_4 points still needing coverage in y0=0: {len(q4_need)} (out of 136 = |Q_4^-1(0)|)")
    # How many 4-sheets of Q_4 cover q4_need?
    # A Kerdock spread of Q_4 has 9 sheets (15 nonzero pts each). 136 - 16 = 120 pts for 1-L0 (needs 8 sheets).
    # For 2-L': L0 has 15 nonzeros, L1 has 15 nonzeros, |L0 cap L1| = 7 nonzeros -> |L0 u L1| = 23 nonzeros!
    # Wait: 135 - 23 = 112 nonzeros, and 112 / 15 = 7.46 -> STILL NEEDS >= 8 SHEETS (since 7 * 15 = 105 < 112)!!
    # WHOA!! CHECK IF 4 DIFFERENT L'_j (4 cosets each? Wait: 4 cosets don't cover both x0=0,1!)
    # Wait: what about 3 DIFFERENT L'_j (6 + 5 + 5 = 16? No, cosets in F_2^8 must partition!)
    print(f"  Note: 112 nonzeros / 15 per Q_4-sheet = {112/15:.2f} -> ceil = 8 (still 16 + 8 = 24!)")

if __name__ == "__main__":
    check_m3_b3_f2_all_targets()
    check_b5_beat_24()
