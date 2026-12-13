#!/usr/bin/env python3
"""
Fast Python Eraser 2 — Fence B2: Odd-b Q_{2k+1}^{-1}(0) affine sheet covers!
1. Verify b = 3 exact minimum = 6 and inspect explicit 6-sheet covers of Q_3^{-1}(0)
   to discover the algebraic pattern!
2. Test if an algebraic construction covers Q_5^{-1}(0) in 2^4 + 2 = 18 sheets (or fewer/more?)!
3. Also verify our universal odd-b >= 3 lower bound argument on b = 3, 5 over F_2 and F_3!
"""
import itertools
import numpy as np

def find_q3_6cover():
    """Find an explicit 6-sheet cover of Q_3^{-1}(0) over F_2!"""
    # Q_3(x, y) = x . y = 0 in F_2^6 has 2^5 + 2^2 = 36 points.
    pts = []
    for bits in range(64):
        x = [(bits >> i) & 1 for i in range(3)]
        y = [(bits >> (3 + i)) & 1 for i in range(3)]
        if sum(a*b for a, b in zip(x, y)) % 2 == 0:
            pts.append(bits)
    pt_idx = {p: i for i, p in enumerate(pts)}
    full_mask = (1 << len(pts)) - 1
    assert len(pts) == 36

    # Enumerate all 3-dimensional affine sheets inside Q_3^{-1}(0)!
    # A 3-dim affine sheet z + W in Q_3^{-1}(0):
    # First find all linear 3-dim totally singular subspaces W (for Q_3(w) = 0? Wait:
    # affine sheets z + W can have Q_3(w) != 0 as long as Q_3(z+w) = 0!)
    # Actually: z + W is in Q_3^{-1}(0) iff z in Q_3^{-1}(0) and W is totally isotropic
    # for omega and Q_3(w) = omega(z, w) for all w in W!
    # Easy: enumerate all totally isotropic 3-subspaces W of F_2^6 (there are (2^1+1)(2^2+1)(2^3+1)=135)!
    def omega(a, b):
        x1, y1 = a & 7, (a >> 3) & 7
        x2, y2 = b & 7, (b >> 3) & 7
        return (bin(x1 & y2).count("1") + bin(y1 & x2).count("1")) & 1

    # Enumerate all 3-dim isotropic subspaces W
    iso3 = set()
    for v1 in range(1, 64):
        for v2 in range(v1 + 1, 64):
            if omega(v1, v2) != 0:
                continue
            v12 = v1 ^ v2
            for v3 in range(v2 + 1, 64):
                if v3 == v12:
                    continue
                if omega(v1, v3) == 0 and omega(v2, v3) == 0:
                    span = frozenset([0, v1, v2, v12, v3, v1^v3, v2^v3, v12^v3])
                    iso3.add(span)
    print(f"b=3: # totally isotropic 3-subspaces = {len(iso3)}")

    # For each W, find all cosets z + W contained in Q_3^{-1}(0)!
    sheets = []
    seen_masks = set()
    pt_set = set(pts)
    for W in iso3:
        for z in pts:
            coset = [z ^ w for w in W]
            if all(c in pt_set for c in coset):
                m = 0
                for c in coset:
                    m |= (1 << pt_idx[c])
                if m not in seen_masks:
                    seen_masks.add(m)
                    sheets.append((m, z, sorted(W)))
    print(f"b=3: # distinct 3-dim affine sheets in Q_3^-1(0) = {len(sheets)}")
    # Check how many are linear (0 in sheet)
    lin_sheets = [s for s in sheets if s[0] & (1 << pt_idx[0])]
    print(f"b=3: # linear (through 0) 3-dim sheets in Q_3^-1(0) = {len(lin_sheets)}")

    # Check if 5 sheets can cover Q_3^{-1}(0) (we proved NO, confirm!)
    # Better: find a 6-sheet LINEAR cover (all through 0) first!
    # Wait: linear 3-dim sheets through 0 have 30 sheets!
    # Let's search linear 6-sheet covers!
    # Group linear sheets by their parity / family!
    # Two totally singular 3-subspaces W1, W2 through 0: dim(W1 cap W2) is 3, 1 (same family) or 2, 0 (opp family)!
    W0 = frozenset(range(8)) # {(x, 0)}
    fam0 = []
    fam1 = []
    for s in lin_sheets:
        inter = len(set(s[2]) & W0)
        if inter in (2, 8): # dim 1 or 3 -> same family as {(x,0)}
            fam0.append(s)
        else:
            fam1.append(s)
    print(f"b=3 linear sheets: |fam0|={len(fam0)}, |fam1|={len(fam1)}")

    # Find min linear cover!
    # Notice: each linear sheet covers 7 nonzero points of the 35 nonzero points of Q_3^{-1}(0)!
    # 5 * 7 = 35 -> would need pairwise disjoint nonzero sets, impossible since |fam| >= 3 -> two in same fam share >= 1 nonzero point!
    # With 6 sheets: 3 from fam0, 3 from fam1? Or 6 from one family?
    # Let's find ALL 6-covers among linear sheets (greedy/backtrack, instant on 30 sheets)!
    masks = [s[0] for s in lin_sheets]
    # WLOG pick sheet 0 = {(x, 0)} (transitive action of O^+(6, 2)!)
    idx0 = next(i for i, s in enumerate(lin_sheets) if set(s[2]) == W0)
    sol6 = None
    # DFS for 5 more sheets covering full_mask
    def dfs(chosen, covered, start):
        nonlocal sol6
        if sol6 is not None:
            return
        if covered == full_mask:
            sol6 = list(chosen)
            return
        rem = 6 - len(chosen)
        if rem == 0:
            return
        # uncovered count
        uncov = (full_mask ^ covered).bit_count()
        if uncov > rem * 7:
            return
        # pick first uncovered bit
        lsb = (full_mask ^ covered) & -(full_mask ^ covered)
        for i in range(start, len(masks)):
            if masks[i] & lsb:
                dfs(chosen + [i], covered | masks[i], 0)
                if sol6 is not None:
                    return
    dfs([idx0], masks[idx0], 0)
    print(f"b=3: 6-sheet LINEAR cover found? {sol6 is not None}")
    if sol6:
        for i in sol6:
            m, z, W = lin_sheets[i]
            # basis of W
            # classify family
            inter = len(set(W) & W0)
            fam = 0 if inter in (2, 8) else 1
            # print basis vectors as (x, y)
            vecs = [(w & 7, (w >> 3) & 7) for w in W if w != 0]
            print(f"  sheet {i:2d} (fam {fam}): nonzeros (x,y) = {vecs}")
        # Print pairwise intersection sizes!
        print("  Pairwise intersection sizes:")
        for a in range(6):
            row = [ (masks[sol6[a]] & masks[sol6[b]]).bit_count() for b in range(6) ]
            print("   ", row)

def test_b5_cover_construction():
    """WAIT A SECOND! Can we cover Q_{2k+1}^{-1}(0) in 2^{2k} + 2 sheets for b = 5 (size 18)?!
    Think: at b = 3, 6 = 2^2 + 2 = 3 + 3? Or 4 + 2? Or 1 + 4 + 1?
    Wait: look at the family counts and pairwise intersections of the b = 3 solution first!
    Also test lifting Kerdock spread of Q_{2k} (size 2^{2k-1} + 1)!"""
    # Check what 2^{2k} + 2 is:
    # b=3 (k=1): 6 = 2^2 + 2 = 2 * 3 (note Q_2 has Kerdock spread of size 3!)
    # b=5 (k=2): 18 = 2^4 + 2 = 2 * 9 (note Q_4 has Kerdock spread of size 9!)
    # WAIT A SECOND!
    # Look at Q_3(x0,x1,x2; y0,y1,y2) = x0 y0 + x1 y1 + x2 y2.
    # For b=3, Kerdock on Q_2 has 3 sheets. 2 * 3 = 6!
    # For b=5, Kerdock on Q_4 has 9 sheets. 2 * 9 = 18!
    # Let's see how the 6-sheet cover of Q_3 decomposes!
    pass

if __name__ == "__main__":
    find_q3_6cover()
