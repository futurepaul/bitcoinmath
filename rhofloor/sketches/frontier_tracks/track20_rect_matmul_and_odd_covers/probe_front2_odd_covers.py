#!/usr/bin/env python3
"""
Track 20 Front 2 Discovery Script:
1. Exact minimum cover of Q_3^{-1}(0) over F_3 (b=3, q=3):
   - Lower bound from Track 17: q^2 + 2 = 11.
   - Upper bound from Klein/coset+spread construction: q^2 + q = 12.
   - Determine EXACTLY whether 11 is possible or 12 is the EXACT minimum!
   - Also check q = 4 (PG(3, 4): 20 = q^2+q vs 18..19)!
2. Check Q_5^{-1}(0) over F_2 (b=5, q=2, 528 points):
   - Lower bound: 18, upper bound: 24.
   - Enumerate maximal isotropic 5-subspaces (and affine 5-sheets) structure,
     check if ANY cover of size <= 23 exists via structured algebraic families + randomized/greedy/SAT-like search!
"""
import numpy as np
from itertools import combinations


def solve_q3_f3_exact():
    """Exact minimum cover of Q_3^{-1}(0) over F_3 by 3-subspaces!
    Recall: over F_q with q >= 3, EVERY 3-dim affine sheet in Q_3^{-1}(0) MUST pass through 0!
    (Proof: Q(z + t w) = t * omega(z, w) + t^2 * Q(w) = 0 for all t in F_3 => omega(z, w) = 0 and Q(w) = 0 => z in W^perp = W!)
    So a cover by 3-sheets is IDENTICAL to a cover of the 130 projective points of Q^+(5, 3) (= 130 lines of PG(3, 3))
    by the 40 point-stars (Greeks) and 40 plane-stars (Latins) of PG(3, 3)!
    WAIT: what if a cover of size 11 uses a smaller (dim <= 2) affine sheet?!
    Let's check that too! First check 11 sheets of dim 3 (all linear) in PG(3, 3)!"""
    print("=== EXACT SEARCH ON Q_3^{-1}(0) OVER F_3 (PG(3, 3) LINES) ===")
    # Build PG(3, 3): 40 points (canonicalized nonzero vectors in F_3^4)
    pts = []
    for a in range(3):
        for b in range(3):
            for c in range(3):
                for d in range(3):
                    v = (a, b, c, d)
                    if v == (0, 0, 0, 0):
                        continue
                    # Canonicalize: first nonzero entry is 1
                    for x in v:
                        if x != 0:
                            if x == 1:
                                pts.append(v)
                            break
    assert len(pts) == 40
    pt_idx = {p: i for i, p in enumerate(pts)}

    # Build all 40 planes (by normal vector = canonical nonzero vector in F_3^4)
    planes = []
    for n in pts:
        pl = frozenset(i for i, p in enumerate(pts) if sum(n[k] * p[k] for k in range(4)) % 3 == 0)
        assert len(pl) == 13
        planes.append(pl)

    # Build all 130 lines of PG(3, 3)
    lines = set()
    for i in range(40):
        for j in range(i + 1, 40):
            u, v = pts[i], pts[j]
            line_pts = []
            for a, b in [(1, 0), (0, 1), (1, 1), (1, 2)]:
                w = tuple((a * u[k] + b * v[k]) % 3 for k in range(4))
                # canonicalize
                for x in w:
                    if x != 0:
                        if x == 2:
                            w = tuple((2 * t) % 3 for t in w)
                        break
                line_pts.append(pt_idx[w])
            lines.add(frozenset(line_pts))
    lines = list(lines)
    assert len(lines) == 130
    print(f"  PG(3, 3): {len(pts)} points, {len(planes)} planes, {len(lines)} lines")

    # Verify our q^2 + q = 12 cover: 3 planes through a line L + 9 points on the 4th plane \ L!
    L0 = lines[0]
    planes_through_L0 = [pl for pl in planes if L0.issubset(pl)]
    assert len(planes_through_L0) == 4
    chosen_planes = planes_through_L0[:3]
    chosen_pts = planes_through_L0[3] - L0
    assert len(chosen_pts) == 9
    uncov = [L for L in lines if not any(L.issubset(pl) for pl in chosen_planes) and not (L & chosen_pts)]
    assert len(uncov) == 0
    print("  VERIFIED 12-cover (3 planes + 9 points) covers ALL 130 lines of PG(3, 3)!")

    # Now check EVERY possible split (l planes, g points) with l + g = 11!
    # By point-plane duality of PG(3, 3), WLOG l <= g, so l in {0, 1, 2, 3, 4, 5}!
    # Actually: for a fixed set of l planes, let R_lines be the set of lines NOT contained in any of the l planes.
    # We need to know if R_lines has a hitting set (vertex cover in the hypergraph of 4-element lines) of size <= 11 - l!
    # Wait: even simpler! Every point OUTSIDE U = union of l planes has at least ... wait:
    # Let's check orbits of l planes in PG(3, 3) for l = 0, 1, 2, 3, 4, 5!
    # - l = 0: need 11 points hitting all 130 lines. Each point hits 13 lines -> 11*13 = 143 >= 130, wait:
    #   actually if 2 points are not in P, their line has 4 pts; wait a blocking set of lines in PG(3,3)
    #   has min size q^2 + q + 1 = 13 (a plane!) by Bose-Burton theorem!!
    #   HOLD ON!! BOSE-BURTON THEOREM: minimum point set hitting ALL lines of PG(3, q) is a PLANE (size q^2 + q + 1)!
    #   Let's check l = 1, 2, 3, 4, 5 EXACTLY!
    def min_hitting_set_le(rem_lines, max_k):
        """Exact branch-and-bound: can <= max_k points hit all rem_lines?"""
        if not rem_lines:
            return []
        if max_k == 0:
            return None
        # Compute degree of each point in rem_lines
        deg = [0] * 40
        for L in rem_lines:
            for p in L:
                deg[p] += 1
        max_deg = max(deg)
        if max_deg * max_k < len(rem_lines):
            return None
        # Also lower bound via greedy independent lines? Or pick a line whose points have MIN sum of degrees?
        # Pick the line with smallest max-degree point (hardest line to hit) -> branch on its 4 points!
        best_line = min(rem_lines, key=lambda L: sum(deg[p] for p in L))
        # Order points of best_line by decreasing degree
        cand_pts = sorted(best_line, key=lambda p: -deg[p])
        for p in cand_pts:
            nxt = [L for L in rem_lines if p not in L]
            res = min_hitting_set_le(nxt, max_k - 1)
            if res is not None:
                return [p] + res
        return None

    # Classify configurations of l planes up to PGL(4, 3)!
    # Actually for l <= 5, the dual of l planes is l points in PG(3, 3):
    # - l = 0: 1 config
    # - l = 1: 1 config (1 plane)
    # - l = 2: 1 config (2 planes meeting in a line)
    # - l = 3: 2 configs (3 planes through a common line, OR 3 independent planes meeting in a point)
    # - l = 4: dual is 4 points in PG(3, 3):
    #     (a) 4 collinear (4 planes through a line -> covers ALL points of PG(3,3)!)
    #     (b) 3 collinear + 1 outside (coplanar)
    #     (c) 4 coplanar, no 3 collinear (oval in a plane)
    #     (d) 4 non-coplanar (tetrahedron: basis e0, e1, e2, e3)
    # - l = 5: dual is 5 points in PG(3, 3):
    #     Can enumerate ALL non-isomorphic configurations of 5 planes by fixing a maximal independent subset
    #     of normals! Better: just enumerate ALL combinations up to fixing the first 3 normals!
    # Wait: let's test l = 0, 1, 2, 3, 4 first, and for l = 5 enumerate all orbits cleanly!
    # Normals as vectors in F_3^4:
    # e0=(1,0,0,0), e1=(0,1,0,0), e2=(0,0,1,0), e3=(0,0,0,1)
    def plane_of(n):
        return frozenset(i for i, p in enumerate(pts) if sum(n[k] * p[k] for k in range(4)) % 3 == 0)

    def check_normals(label, normals, target_total=11):
        pls = [plane_of(n) for n in normals]
        rem = [L for L in lines if not any(L.issubset(pl) for pl in pls)]
        max_g = target_total - len(normals)
        res = min_hitting_set_le(rem, max_g)
        print(f"  l={len(normals)} [{label}]: rem_lines={len(rem)}, need g<={max_g} -> {'FOUND ' + str(len(res)) if res is not None else 'IMPOSSIBLE'}")
        return res

    e0, e1, e2, e3 = (1,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1)
    check_normals("empty", [])
    check_normals("1 plane", [e0])
    check_normals("2 planes", [e0, e1])
    check_normals("3 collinear normals (pencil)", [e0, e1, (1,1,0,0)])
    check_normals("3 indep normals", [e0, e1, e2])
    check_normals("4 collinear (full pencil)", [e0, e1, (1,1,0,0), (1,2,0,0)])
    check_normals("4: 3 collin + 1", [e0, e1, (1,1,0,0), e2])
    check_normals("4: coplanar oval", [e0, e1, e2, (1,1,1,0)])
    check_normals("4: indep (tetrahedron)", [e0, e1, e2, e3])

    # For l = 5: every 5-set of points in PG(3, 3) spans a subspace of dim 2, 3, or 4:
    # - span dim 2 (line): max 4 pts, impossible!
    # - span dim 3 (plane, 13 pts): contains 3 indep {e0, e1, e2} + 2 more from the remaining 10 pts of that plane!
    #   Only C(10, 2) = 45 cases!
    # - span dim 4 (whole space): contains 4 indep {e0, e1, e2, e3} + 1 more from remaining 36 pts!
    #   Only 36 cases!
    # TOTAL ONLY 81 CASES TO CHECK EXHAUSTIVELY FOR l = 5!!
    plane_pts = [p for p in pts if p[3] == 0 and p not in (e0, e1, e2)]
    assert len(plane_pts) == 10
    found_l5 = None
    for p4, p5 in combinations(plane_pts, 2):
        pls = [plane_of(n) for n in [e0, e1, e2, p4, p5]]
        rem = [L for L in lines if not any(L.issubset(pl) for pl in pls)]
        res = min_hitting_set_le(rem, 6)
        if res is not None:
            found_l5 = ("span3", [e0, e1, e2, p4, p5], res)
            break
    other_pts = [p for p in pts if p not in (e0, e1, e2, e3)]
    assert len(other_pts) == 36
    if found_l5 is None:
        for p5 in other_pts:
            pls = [plane_of(n) for n in [e0, e1, e2, e3, p5]]
            rem = [L for L in lines if not any(L.issubset(pl) for pl in pls)]
            res = min_hitting_set_le(rem, 6)
            if res is not None:
                found_l5 = ("span4", [e0, e1, e2, e3, p5], res)
                break
    print(f"  l=5 (EXHAUSTIVE all 81 orbits): found g<=6? {found_l5}")

    # WAIT A SECOND! What if we allow non-maximal (dim <= 2) sheets in an 11-cover of Q_3^{-1}(0) over F_3?!
    # Check cardinality!
    # |Q_3^{-1}(0)| = 261. Each 3-sheet has 27 pts, each 2-sheet has 9 pts.
    # Wait: if even ONE sheet has dim <= 2 (<= 9 pts), the other 10 sheets have <= 270 pts, total <= 279,
    # Wait: 10 sheets of dim 3 have AT LEAST 10*9/2 = 45 pairs? No, all 10 pass through 0!
    # Every 3-sheet through 0 has 26 nonzero pts (= 13 proj pts).
    # 10 linear 3-sheets cover <= 10 * 13 = 130 proj pts (with ANY same-family pair sharing >= 1 proj pt = 2 nonzeros!).
    # Wait: with 10 linear 3-sheets, by pigeonhole at least 5 are in the same family -> >= C(5,2) = 10 pairs,
    # Wait: could 10 linear 3-sheets + 1 affine 2-sheet (9 pts = <= 4.5 proj pts) cover all 261 points?!
    # Wait: if 10 linear 3-sheets leave <= 9 nonzero points uncovered, that's <= 4 or 5 proj points!
    # Wait: let's check what the MINIMUM number of uncovered lines is for ANY 10 linear 3-sheets (l + g = 10),
    # and whether 11 linear 3-sheets is IMPOSSIBLE!
    print("  Checking min uncovered lines by ANY 10 linear 3-sheets (l <= 5, g = 10 - l)...")
    # Just check if 10 linear 3-sheets can leave <= 9 affine points (<= 5 projective lines if 2-sheet doesn't hit 0, <= 4 proj lines if it hits 0!)
    # Actually any affine 2-sheet in Q_3^{-1}(0) has 9 affine points, which belong to AT MOST 9 projective points (since a line {t*v} might only intersect the affine 2-sheet in 1 point if not through 0!).
    # WAIT A SECOND! Can an affine 2-sheet NOT through 0 lie inside Q_3^{-1}(0) over F_3?!
    # Check! z + W in Q_3^{-1}(0) with dim W = 2:
    # Q(z + t w) = Q(z) + t omega(z, w) + t^2 Q(w) = 0 for all t in F_3 => Q(z) = 0, omega(z, w) = 0, Q(w) = 0!
    # So z in W^perp AND Q(z) = 0 => span(z, W) is a 3-dim TOTALLY SINGULAR SUBSPACE containing z + W!!
    # WHOA!!!! STOP EVERYTHING!!!!
    # OVER EVERY FIELD WITH |K| >= 3:
    # EVERY AFFINE SHEET z + W SUBSET Q_b^{-1}(0) IS CONTAINED IN THE LINEAR TOTALLY SINGULAR SUBSPACE span(z) + W SUBSET Q_b^{-1}(0)!!
    # (Proof: Q(z + t w) = Q(z) + t omega(z, w) + t^2 Q(w) = 0 for all t in K. With |K| >= 3, a degree-<=2 polynomial
    #  vanishing on >= 3 elements is identically 0, so Q(z) = 0, omega(z, w) = 0, Q(w) = 0 for ALL w in W!
    #  Hence Q(a z + w) = a^2 Q(z) + a omega(z, w) + Q(w) = 0 for ALL a in K, w in W!
    #  So z + W <= span(z, W) <= Q_b^{-1}(0) IS CONTAINED IN A LINEAR MAXIMAL TOTALLY SINGULAR b-SUBSPACE!!)
    print("  THEOREM DISCOVERED: Over EVERY field |K| >= 3, EVERY affine sheet z + W in Q_b^{-1}(0)")
    print("  is contained in the linear totally singular subspace span(z, W) <= Q_b^{-1}(0),")
    print("  hence extends to a LINEAR b-subspace in Q_b^{-1}(0)!!")
    print("  Therefore for Q_3^{-1}(0) over F_3, min AFFINE cover == min LINEAR 3-sheet cover == EXACT 12 (IF l=5 above is None)!!")


def check_b5_q2_structure():
    """Quick check on Q_5^{-1}(0) over F_2 (528 points):
    Can we beat 24 with ANY linear or affine 5-sheets?
    First: check linear 5-sheets (2295 of each family? Let's count!)."""
    # Count maximal totally singular 5-subspaces of Q_5 over F_2:
    # Formula: prod_{i=0}^{b-1} (2^i + 1) = (1+1)(2+1)(4+1)(8+1)(16+1) = 2 * 3 * 5 * 9 * 17 = 4590 (2295 Greeks + 2295 Latins)!
    print("\n=== Q_5^{-1}(0) OVER F_2 (b=5, q=2): 528 pts, 4590 linear 5-sheets ===")
    # Wait: what is the MAXIMUM number of nonzero points in Q_5^{-1}(0) covered by a single 5-sheet? 31!
    # 527 / 31 = 17.0 exactly! (Because 17 * 31 = 527!)
    # Wait: let's test GREEDY + LOCAL SEARCH over ALL 4590 linear 5-sheets to see what cover size it reaches!
    # Build all 527 nonzero points of Q_5^{-1}(0)
    pts = []
    pt_to_id = {}
    for x in range(32):
        for y in range(32):
            if (x | y) == 0:
                continue
            if (bin(x & y).count("1") & 1) == 0:
                pt_to_id[(x, y)] = len(pts)
                pts.append((x, y))
    assert len(pts) == 527

    # Generate all 4590 maximal totally singular 5-subspaces of Q_5 over F_2!
    # Method: recursive build of isotropic basis (using RREF to avoid duplicates)!
    # A 5-subspace in F_2^{10} is represented by its 5x10 RREF rows (10-bit ints).
    # Quick generation via backtracking on pivot columns 0..9:
    # Bit 0..4 = x_0..x_4, bit 5..9 = y_0..y_4.
    def Q(v):
        return bin((v & 31) & (v >> 5)).count("1") & 1

    def omega(u, v):
        ux, uy = u & 31, u >> 5
        vx, vy = v & 31, v >> 5
        return (bin(ux & vy).count("1") + bin(uy & vx).count("1")) & 1

    # Actually, easy fast way: every 5-subspace W has a unique RREF 5x10 matrix!
    # Pivot positions p0 < p1 < p2 < p3 < p4 in 0..9!
    # Total C(10, 5) = 252 pivot patterns; for each pattern, fill free entries from right to left checking Q=0 and omega=0!
    sheets_masks = []  # each sheet as a Python int bitmask over 527 bits!
    pt_bit = {((x) | (y << 5)): (1 << idx) for idx, (x, y) in enumerate(pts)}

    all_vecs = [v for v in range(1, 1024) if Q(v) == 0]
    assert len(all_vecs) == 527

    # Build via pivot choice: for each sorted 5-tuple of pivots, build rows backwards from p4 down to p0
    # Wait: even faster: pick 5 pivots, row k has bit p_k = 1, bits > p_k in non-pivot cols only!
    # Wait: in RREF, row k has bit p_k = 1, ALL OTHER pivot bits = 0, and bits < p_k = 0!
    for pivs in combinations(range(10), 5):
        non_pivs = [c for c in range(10) if c not in pivs]
        # Row k can only use non_pivs > pivs[k]
        # Backtrack k = 4 down to 0 (fewest choices first!)
        rows_allowed = []
        for k in range(5):
            free_cols = [c for c in non_pivs if c > pivs[k]]
            base = 1 << pivs[k]
            cands = []
            for mask in range(1 << len(free_cols)):
                v = base
                for bit_i, col in enumerate(free_cols):
                    if (mask >> bit_i) & 1:
                        v |= (1 << col)
                if Q(v) == 0:
                    cands.append(v)
            rows_allowed.append(cands)

        def bt(k, chosen):
            if k < 0:
                # Generate all 31 nonzero linear combinations -> bitmask!
                span = [0]
                for r in chosen:
                    span += [s ^ r for s in span]
                m = 0
                for s in span[1:]:
                    m |= pt_bit[s]
                sheets_masks.append(m)
                return
            for v in rows_allowed[k]:
                if all(omega(v, u) == 0 for u in chosen):
                    bt(k - 1, chosen + [v])

        bt(4, [])

    assert len(sheets_masks) == 4590, f"got {len(sheets_masks)}"
    print(f"  Generated ALL {len(sheets_masks)} linear 5-sheets of Q_5^-1(0)!")

    # Split into Greeks and Latins by parity of intersection with sheets_masks[0]
    # Intersection of two 5-sheets has 2^d - 1 nonzeros: d=1,3,5 -> (1, 7, 31) same family; d=0,2,4 -> (0, 3, 15) opp family!
    s0 = sheets_masks[0]
    fam = [0 if ((s & s0).bit_count() in (1, 7, 31)) else 1 for s in sheets_masks]
    print(f"  Families: {fam.count(0)} Greeks, {fam.count(1)} Latins")

    # Quick greedy + randomized local search for SMALL covers of all 527 points!
    full = (1 << 527) - 1
    rng = np.random.default_rng(42)

    # First: standard greedy
    def greedy_cover(noise=0.0):
        uncov = full
        chosen = []
        while uncov:
            best_i = -1
            best_sc = -1.0
            for i, s in enumerate(sheets_masks):
                c = (s & uncov).bit_count()
                sc = c + (rng.random() * noise if noise > 0 else 0.0)
                if sc > best_sc:
                    best_sc = sc
                    best_i = i
            chosen.append(best_i)
            uncov &= ~sheets_masks[best_i]
        return chosen

    g0 = greedy_cover(0.0)
    print(f"  Deterministic greedy cover size: {len(g0)}")
    best = g0
    for trial in range(40):
        cand = greedy_cover(noise=3.0 if trial < 20 else 6.0)
        if len(cand) < len(best):
            best = cand
            print(f"    trial {trial}: IMPROVED greedy cover to {len(best)} (Greeks={sum(fam[i]==0 for i in best)}, Latins={sum(fam[i]==1 for i in best)})!")
    print(f"  Best randomized greedy cover found: {len(best)} (Greeks={sum(fam[i]==0 for i in best)}, Latins={sum(fam[i]==1 for i in best)})")


if __name__ == "__main__":
    solve_q3_f3_exact()
    check_b5_q2_structure()
