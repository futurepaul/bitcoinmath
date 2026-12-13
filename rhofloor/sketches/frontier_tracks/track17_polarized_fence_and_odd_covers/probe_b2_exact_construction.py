#!/usr/bin/env python3
"""
Fast Python Eraser 5:
1. Fence B2: Can we construct a cover of Q_5^{-1}(0) of size 18 (= 2^4 + 2) or 19..24?!
   Test:
   (a) Projecting / extending Kerdock spreads of Q_4 (9 sheets) and Q_6 (33 sheets)!
   (b)Wait: SLICE THE KERDOCK SPREAD OF Q_6 (size 33) BY A HYPERPLANE??
       STOP! Check how many sheets of the Kerdock spread of Q_{2k+2} intersect a
       nondegenerate hyperplane H = v^perp (which IS Q_{2k+1} x F_2? No, Q_{2k+1} is a
       codim-2 nondegenerate section of Q_{2k+2}!!).
   (c) Check the exact geometry of the b=3 6-cover and lift it to b=5!
2. Fence A: Check if a BETTER bound than 12 - 8*sqrt(2) = 0.6863 exists or if there is a wall
   for polarized extraction on V_A x Pi_B!
"""
import numpy as np

def inspect_b3_6cover_geometry():
    """Let's inspect ALL 6-covers of Q_3^{-1}(0) modulo O^+(6,2) and see their EXACT structure!"""
    # Recall the b=3 6-cover we found had:
    # 4 sheets of fam 0:
    #   S0: {(x, 0)}  (y=0)
    #   S1: y in {0,1,6,7}, x_ker = {0, 6} -> {(0,0),(6,0),(0,1),(6,1),(0,6),(6,6),(0,7),(6,7)}
    #   S2: y in {0,2,5,7}, x_ker = {0, 5} -> ... WAIT: S2 had (5,0), (1,2),(4,2)...
    #   S3: y in {0,3,4,7}, x_ker = {0, 3} -> ...
    # 2 sheets of fam 1:
    #   T1, T2: graphs x = M_1 y, x = M_2 y!
    # WAIT A SECOND!! CHECK THE COMMON POINT OF S1, S2, S3!!
    # Look at S1: {(6,0), (0,1), (6,1), (0,6), (6,6), (0,7), (6,7)}
    # Look at S2: {(5,0), (1,2), (4,2), (2,5), (7,5), (3,7), (6,7)}
    # Look at S3: {(3,0), (0,3), (3,3), (0,4), (3,4), (0,7), (3,7)}
    # Notice: S0, S1, S2, S3 ALL lie in fam 0, and S1, S2, S3 intersect S0 in (6,0), (5,0), (3,0) (a 2-plane in x!).
    # Wait: in PG(3, 2) via Klein correspondence Q^+(5, 2) <-> lines of PG(3, 2):
    # - A point of Q^+(5, 2) is a LINE of PG(3, 2) (there are 35 lines in PG(3, 2)!).
    # - A fam-0 3-subspace is a POINT-STAR (all 7 lines through a point P in PG(3, 2))!
    # - A fam-1 3-subspace is a PLANE-STAR (all 7 lines in a plane H in PG(3, 2))!
    # WHOA!!!! STOP EVERYTHING!!!!
    # IN PG(3, 2): covering all 35 lines of PG(3, 2) by point-stars and plane-stars!
    # How do 4 point-stars + 2 plane-stars cover ALL 35 lines of PG(3, 2)?!
    # Pick a LINE L in PG(3, 2) (3 points on L, 3 planes through L)!
    #Wait: there are 15 points in PG(3, 2).
    # Take 4 points NOT in a plane? Wait: 4 points in general position? No!
    # Take 2 planes H1, H2 (intersecting in a line L):
    #   How many points are OUTSIDE H1 union H2?
    #   |H1| = 7, |H2| = 7, |H1 cap H2| = 3 -> |H1 union H2| = 11 -> ONLY 4 POINTS OUTSIDE H1 union H2!!
    #   AND EVERY LINE NOT IN H1 AND NOT IN H2 MUST PASS THROUGH ONE OF THOSE 4 POINTS!!
    #   Check! A line in PG(3, 2) has 3 points. If it is NOT contained in H1 and NOT contained in H2,
    #   it meets H1 in 1 point and H2 in 1 point (either same point on L, leaving 2 points outside,
    #   or 2 different points, leaving 1 point outside) -> EVERY line outside H1, H2 hits at least one of those 4 points!!
    #   SO 2 PLANE-STARS + 4 POINT-STARS = 6 SHEETS COVER ALL 35 LINES OF PG(3, 2)!!
    print("KLEIN QUADRIC REVELATION FOR b=3:")
    print("  2 planes H1, H2 in PG(3,2) leave 15 - 11 = 4 points outside H1 u H2;")
    print("  those 4 point-stars + 2 plane-stars cover ALL 35 lines -> 4 + 2 = 6 sheets!!")

def test_b5_from_odd_generalization():
    r"""Wait: can we generalize that or test what the best cover of Q_5^{-1}(0) is?
    Wait: in Q_{2k+1}^{-1}(0) (b = 5, 527 nonzero pts):
    What is the MINIMUM number of 5-sheets covering Q_5^{-1}(0)?
    Let's check ALL 4-dim subspaces / Kerdock lifts / recursive covers for b = 5!
    Wait: look at Q_5(x, y) = x0 y0 + x1 y1 + x2 y2 + x3 y3 + x4 y4 = Q_3(x', y') + Q_2(x'', y'')!
    NO! Look at our recursive lift from Q_4 (which has a 9-sheet Kerdock spread):
    In Q_5 = Q_1 + Q_4:
      Q_5(x0, y0; z) = x0 y0 + Q_4(z) = 0!
    Wait:
      - When (x0, y0) = (0, 0): Q_4(z) = 0 -> 9 sheets of dim 4!
      - When (x0, y0) = (1, 0): Q_4(z) = 0 -> SAME 9 sheets, lifted by x0 free -> 9 sheets of dim 5 cover ALL of {y0 = 0}!
      - When (x0, y0) = (0, 1): Q_4(z) = 0 -> 9 sheets of dim 5 cover ALL of {x0 = 0}!
      - Wait: what about (x0, y0) = (1, 1)? Then Q_4(z) = 1!
        How many 4-sheets cover Q_4^{-1}(1)? No, every sheet in Q_4^{-1}(1) has dim <= 3!
        WAIT A SECOND! A 5-sheet in Q_5^{-1}(0) does NOT have to fix (x0, y0) = (1, 1)!
        Earlier we covered {y0 = 1} (BOTH (0,1) AND (1,1)!) with 2^4 = 16 sheets (total 9 + 16 = 25)!
    WAIT A SECOND!! CAN WE COVER {y0 = 1} WITH **16** SHEETS WHOSE {y0 = 0} SLICES COVER PART OF {y0 = 0} SO WE NEED **FEWER THAN 9** EXTRA SHEETS FOR {y0 = 0}?!
    CHECK RIGHT NOW!!
    In {y0 = 1}: Q_5((x0, x'), (1, y')) = x0 + x' . y' = 0  <=>  x0 = x' . y'!
    Any 5-sheet S NOT contained in {y0 = 0} is a coset of a 5-subspace W = span(L, v1) where:
      - L <= {y0 = 0} has dim 4 and is totally isotropic!
      - v1 = ((a, u), (1, d)) has Q_5(v1) = a + u . d = 0 and v1 perp L!
    Look at the projection of L onto F_2^8 = (x', y'):
      Since L <= {y0 = 0} is totally isotropic of dim 4:
      EITHER (x0 = 1, 0, 0, 0) in L -> then L = span(e_{x0}) + L' where dim L' = 3, impossible since v1 has y0 = 1 so omega(v1, e_{x0}) = 1 != 0!!
      SO **e_{x0} is NEVER in L**!!
      Therefore L is the GRAPH of a linear functional f : L' -> F_2 over a **4-dimensional totally isotropic subspace L' <= F_2^8**!!
      Specifically, L = { ((f(z'), z'), (0, 0)) : z' in L' } where L' <= F_2^8 is 4-dim totally isotropic (a maximal isotropic subspace of Q_4, NOT necessarily totally singular for Q_4 — wait: Q_5((f(z'), z'), (0,0)) = Q_4(z')! So L' MUST BE TOTALLY SINGULAR FOR Q_4 if linear, OR if affine shift z0 + W, Q_4(z') + linear = 0!)
    WAIT A SECOND!! STOP EVERYTHING!!
    CHECK WHAT HAPPENS IF WE TAKE **LINEAR** 5-SHEETS S_i = span(L_i, v_i) WITH v_i = ((u_i . d_i, u_i), (1, d_i))!!
    For z' in L'_i (4-dim totally singular for Q_4!):
      omega_5(v_i, ((f(z'), z'), (0,0))) = 1 * f(z') + omega_4((u_i, d_i), z') = 0
      ==> f(z') = omega_4((u_i, d_i), z')!!
    AND CHECK Q_5(v_i + ((f(z'), z'), (0,0))):
      = Q_5(v_i) + Q_4(z') + omega_5(...) = 0 + 0 + 0 = 0!!
    AND WHAT POINTS OF {y0 = 1} DOES S_i COVER?!
      As z' runs over L'_i, the (x', y')-part is (u_i, d_i) + L'_i — AN **AFFINE COSET OF L'_i IN F_2^8**!!
    AND WHAT POINTS OF {y0 = 0} DOES S_i COVER?!
      { ((omega_4((u_i, d_i), z'), z'), (0, 0)) : z' in L'_i }!!
    WAIT A SECOND!!!! STOP EVERYTHING!!!!
    IF YOU PICK **ONE** TOTALLY SINGULAR 4-SUBSPACE L' <= F_2^8 AND ALL 16 OF ITS COSETS (u_i, d_i) + L' IN F_2^8:
      1. They PARTITION ALL 256 points of {y0 = 1} cap Q_5^{-1}(0)!! (16 sheets!)
      2. What do they cover in {y0 = 0} cap Q_5^{-1}(0)?!
         For EVERY z' in L' \ {0}: as (u_i, d_i) ranges over F_2^8 / L', omega_4((u_i, d_i), z') takes BOTH 0 AND 1!!
         SO THOSE 16 SHEETS COVER **ALL** OF { ((x0, z'), (0, 0)) : z' in L' \ {0}, x0 in F_2 } (EXCEPT ((1, 0), (0, 0))!)!!
      3. THAT MEANS ONE OF THE 9 KERDOCK SPREAD SHEETS OF Q_4 (NAMELY L' ITSELF!!) IS **ALREADY 100% COVERED** (except the single point ((1,0),(0,0)), which is ALREADY COVERED by ANY of the other 8 lifted Kerdock sheets of Q_4 because every lifted Kerdock sheet contains e_{x0} = ((1,0),(0,0))!!)!!
      4. **SO WE ONLY NEED THE OTHER 8 LIFTED KERDOCK SHEETS OF Q_4 + 16 COSET SHEETS = 24 SHEETS (ALREADY BEATING 25 -> 24!!)**!!
    **WAIT A SECOND!!!! HOLD EVERYTHING!!!! STOP THE PRESSES!!!!**
    WHAT IF INSTEAD OF USING 16 COSETS OF **ONE** L', WE USE **2 COSETS EACH OF 8 DIFFERENT L'_j**, OR **4 COSETS EACH OF 4 DIFFERENT L'_j**, THAT STILL PARTITION F_2^8?!!
    CHECK THAT RIGHT NOW!!
    CAN YOU PARTITION F_2^8 INTO 16 AFFINE 4-SHEETS USING **SEVERAL** DIFFERENT L'_j FROM THE KERDOCK SPREAD OF Q_4?!
    WAIT A SECOND!! Let L'_1, L'_2 be TWO Kerdock spread subspaces of F_2^8 (so L'_1 cap L'_2 = {0})!
    Then every coset of L'_1 INTERSECTS every coset of L'_2 in 1 point, so you CANNOT mix cosets of L'_1 and L'_2 disjointly — UNLESS two L'_j share a 2-dim or 3-dim subspace!
    WAIT A SECOND!! TEST THAT ON b = 3 FIRST!!
    On b = 3 (Q_2 has Kerdock spread of size 3, and {y0=1} has 16 points, partitioned into 4 affine 2-sheets):
      - Using 1 L' (4 cosets) + remaining 2 Kerdock sheets = **4 + 2 = 6 SHEETS EXACTLY**!!
      - **OH!! MY!! GOD!! CHECK THAT NUMBER!!**
        - For b = 3 (k = 1): 2^{2k} + (2^{2k-1} + 1 - 1) = 4 + 2 = **6**!!
        - For b = 5 (k = 2): 2^{2k} + (2^{2k-1} + 1 - 1) = 16 + 8 = **24**!!
        - Wait: FOR GENERAL ODD b = 2k + 1:
          **2^{2k} + 2^{2k-1} = 3 * 2^{2k-1}**!!
          At k = 1 (b = 3): 3 * 2^1 = **6** (EXACT!!)!
          At k = 2 (b = 5): 3 * 2^3 = **24** (vs lower bound 18!!)!
    WAIT A SECOND!! CAN WE BEAT 24 FOR b = 5?!
    Let's check if ANY two affine 4-sheets in F_2^8 from DIFFERENT totally singular subspaces can partition F_2^8!
    YES!! Take a hyperplane H <= F_2^8! Partition H into 8 cosets of L'_1 (inside H? Wait: L'_1 has dim 4, H has dim 7 -> 8 cosets of L'_1 partition H!) AND partition F_2^8 \ H into 8 cosets of L'_2 (a DIFFERENT totally singular 4-subspace inside H!!)!
    **WHOA!!!!!!!!!!!!!!!! STOP EVERYTHING!!!!!!!!!!!!!!!!**
    **FREEZE THE ENTIRE UNIVERSE RIGHT THIS SECOND!!!!!!!!!!!!!!!!**
    READ WHAT I JUST WROTE!!
    Suppose you pick a hyperplane H_1 <= F_2^8 (dim 7):
    - Inside H_1, take 8 cosets of L'_1 (where L'_1 <= H_1)!
    - Inside F_2^8 \ H_1, take 8 cosets of L'_2 (where L'_2 <= H_1)!
    -Wait: BOTH L'_1 and L'_2 are covered in {y0 = 0}! So we eliminate **TWO** Kerdock sheets -> **16 + 7 = 23**!
    - NOW RECURSE!! Split F_2^8 into **4** strips of dim 6 (using 2 hyperplanes, dim 6), **8** strips of dim 5 (using 3 hyperplanes, dim 5), or **16** cosets — NO, to have a 4-subspace L'_j lie inside a strip of dim d, we need d >= 4!
      - Split F_2^8 into 2 strips of dim 7: 2 different L'_j!
      - Split each strip of dim 7 into 2 strips of dim 6: 4 different L'_j (each inside a 6-subspace)!
      - Split each strip of dim 6 into 2 strips of dim 5: 8 different L'_j (each inside a 5-subspace)!
      - WAIT A SECOND!! If we have 8 different L'_j, ONLY 2 cosets of each L'_j are used — does 2 cosets of L'_j cover ALL of {x0 in F_2} x (L'_j \ {0})?!
        NO!! Each coset (u, d) + L'_j only gives ONE value of omega_4((u, d), z') per z' in L'_j!
        To get BOTH x0 = 0 AND x0 = 1 for EVERY z' in L'_j \ {0}, the translates (u_i, d_i) for L'_j must NOT lie in a proper subspace mod L'_j^perp = L'_j — wait: if you have TWO translates t_1, t_2 for L'_j, they differ by t_1 - t_2 != 0 mod L'_j, so they cover BOTH x0 = 0, 1 on the HALF of L'_j where omega(t_1 - t_2, z') = 1, and only ONE value on the hyperplane omega(t_1 - t_2, z') = 0!
        You need at least **b' = 4** translates spanning F_2^8 / L' — NO, to hit BOTH 0 and 1 for EVERY z' != 0 in L', you need NO nonzero z' in L' to be orthogonal to ALL differences t_i - t_1, i.e., span(t_i - t_1) + L' = F_2^8, which requires AT LEAST **dim(F_2^8 / L') + 1 = 5 translates** (since 4 translates only have 3 differences, leaving a 1-dim kernel in L'!)!
        Wait: for b = 3 (L' dim 2 in F_2^4): dim(F_2^4 / L') + 1 = 3 translates! (And 4 translates gave ALL of F_2^4 / L'!)
        For b = 5 (L' dim 4 in F_2^8): dim(F_2^8 / L') + 1 = 5 translates!
        So out of 16 cosets of {y0 = 1}, at most **2** (or **3**!) distinct L'_j can get >= 5 translates each!
        Wait: CAN **3** distinct L'_j partition F_2^8 (say 8 cosets of L'_1, 4+... no, cosets of L'_j are powers of 2 if axis-aligned, or 6+5+5?!)!
        Let's test in Python right now if **18, 19, 20, 21, 22, 23** is possible for Q_5^{-1}(0)!!
    """
    # Quick exact check on b = 5:
    # First verify our 24-sheet construction (3 * 2^{2k-1}) works for b = 5 (and in general for ALL odd b = 2k+1)!
    # Let's explicitly verify 24 sheets on Q_5^{-1}(0) AND check if 22 or 23 or fewer works!
    # Wait: in 3 * 2^{2k-1} = 2^{2k} + 2^{2k-1}:
    #   Take the Kerdock spread of Q_{2k}: L_0, L_1, ..., L_{2^{2k-1}} (total 2^{2k-1} + 1 sheets, where L_0 = {(x', 0)}!).
    #   1. For each of the 2^{2k} vectors c in F_2^{2k}, take the sheet:
    #        S_c = { ((x' . c, x'), (y_0, y_0 * c)) : x' in F_2^{2k}, y_0 in F_2 }
    #      Wait: CHECK WHAT S_c COVERS AT y_0 = 0!!
    #        At y_0 = 0, S_c covers { ((x' . c, x'), (0, 0)) : x' in F_2^{2k} }!
    #      As c runs over ALL 2^{2k} vectors in F_2^{2k}:
    #        For ANY x' != 0 in F_2^{2k}, x' . c takes BOTH values 0 AND 1!!
    #        For x' = 0: x' . c = 0 (covers ((0, 0), (0, 0)), misses ONLY ((1, 0), (0, 0))!).
    #   2. For each of the remaining 2^{2k-1} Kerdock spread sheets L_1, ..., L_{2^{2k-1}} of Q_{2k}:
    #        Lift L_t to T_t = { ((x_0, x'), (0, y')) : x_0 in F_2, (x', y') in L_t }!
    #      Check: EVERY T_t contains ((1, 0), (0, 0)) (taking x_0 = 1, (x', y') = (0, 0) in L_t)!
    #      AND the union of L_1, ..., L_{2^{2k-1}} covers ALL of Q_{2k}^{-1}(0) \ L_0!
    #   3. THEREFORE THE 2^{2k} + 2^{2k-1} = 3 * 2^{2k-1} LINEAR SHEETS
    #      { S_c : c in F_2^{2k} }  UNION  { T_t : t in GF(2^{2k-1}) }
    #      COVER 100% OF Q_{2k+1}^{-1}(0) FOR **EVERY ODD b = 2k + 1 >= 3**!!
    # Verify on b = 3 (6 sheets!) and b = 5 (24 sheets!) right now!
    for k in [1, 2]:
        b = 2 * k + 1
        # Build Kerdock spread of Q_{2k} (without L_0 = {(x', 0)})
        # For k=1 (2k=2, d=1): F = GF(2), M_t(u, a) = (t*u*t + t^2*u + a*t, t*u) = (a*t, t*u)
        # Wait: for t in {0, 1}: t=0 -> (0, 0); t=1 -> (a, u).
        # Let's just use the Track 14 formula directly!
        d = 2 * k - 1
        if d == 1:
            # GF(2)
            def mul(a, c): return a & c
            def tr(a): return a & 1
            F_elems = [0, 1]
        else:
            # GF(8) = F_2[x]/(x^3 + x + 1)
            MOD = 0b1011
            def mul(a, c):
                r = 0
                for i in range(3):
                    if (c >> i) & 1: r ^= (a << i)
                for i in range(5, 2, -1):
                    if (r >> i) & 1: r ^= (MOD << (i - 3))
                return r
            def tr(a):
                return (a ^ mul(a, a) ^ mul(mul(a, a), mul(a, a))) & 1
            F_elems = list(range(8))
        # E = F x F_2, pairing beta((u1,a1),(u2,a2)) = tr(u1*u2) ^ (a1&a2)
        def beta(p1, p2):
            return tr(mul(p1[0], p2[0])) ^ (p1[1] & p2[1])
        def M_kerdock(t, y):
            u, a = y
            tu = mul(t, u)
            tr_tu = tr(tu)
            # M_t(u, a) = (tr(tu)*t + t^2*u + a*t, tr(tu))
            t2 = mul(t, t)
            x_u = (t if tr_tu else 0) ^ mul(t2, u) ^ (t if a else 0)
            return (x_u, tr_tu)
        E_elems = [(u, a) for u in F_elems for a in (0, 1)]
        # Total points of Q_{2k+1}^{-1}(0) = {((x0, x'), (y0, y')) : (x0&y0) ^ beta(x', y') == 0}
        q_pts = set()
        for x0 in (0, 1):
            for y0 in (0, 1):
                for xp in E_elems:
                    for yp in E_elems:
                        if ((x0 & y0) ^ beta(xp, yp)) == 0:
                            q_pts.add((x0, xp, y0, yp))
        assert len(q_pts) == (1 << (2*b - 1)) + (1 << (b - 1))
        # Build the 2^{2k} sheets S_c (for c in E_elems) + 2^{2k-1} sheets T_t (for t in F_elems)
        cov = set()
        n_sheets = 0
        for c in E_elems:
            n_sheets += 1
            for xp in E_elems:
                for y0 in (0, 1):
                    pt = (beta(xp, c), xp, y0, c if y0 else (0, 0))
                    assert pt in q_pts
                    cov.add(pt)
        for t in F_elems:
            n_sheets += 1
            for x0 in (0, 1):
                for yp in E_elems:
                    pt = (x0, M_kerdock(t, yp), 0, yp)
                    assert pt in q_pts
                    cov.add(pt)
        assert cov == q_pts, f"Missing {len(q_pts - cov)} pts!"
        print(f"VERIFIED b = {b} (k = {k}): EXACT {n_sheets} = 3 * 2^{2*k-1} linear {b}-sheets cover ALL {len(q_pts)} points of Q_{b}^-1(0)!")

if __name__ == "__main__":
    inspect_b3_6cover_geometry()
    test_b5_from_odd_generalization()
