#!/usr/bin/env python3
"""
Decode the EXACT algebraic structure of the 20-sheet (9G + 11L) linear cover of Q_5^{-1}(0)!
"""
from inspect_q5_20 import Gs, Ls, Q5, omega5, gf2_dim, q5

# 1. Check the 5-dim subspace W_G = span of all 28 G-G intersection points!
gg_pts = set()
for i in range(len(Gs)):
    for j in range(i + 1, len(Gs)):
        gg_pts |= (Gs[i] & Gs[j]) - {0}

def closure(pts):
    s = {0}
    for p in pts:
        s |= {x ^ p for x in s}
    return s

W_G = closure(gg_pts)
print(f"|W_G| = {len(W_G)}, Q5 on W_G: {set(Q5(v) for v in W_G)}")
print(f"W_G subset of Q5^-1(0)? {W_G.issubset(q5)}")
# Check if W_G is a Greek or Latin (compare with Gs[0])!
print(f"|W_G & G[0]| = {len(W_G & Gs[0])} -> W_G is {'GREEK' if len(W_G & Gs[0]) in (2,8,32) else 'LATIN'}!")
print("Intersection of W_G with every G[i]:", [len(W_G & g) for g in Gs])
print("Intersection of W_G with every L[j]:", [len(W_G & l) for l in Ls])

# 2. Check the span of all L-L intersection points among the 8 normal Latins!
normal_L = [0, 1, 3, 4, 5, 6, 9, 10]
special_L = [2, 7, 8]
ll_norm_pts = set()
for idx_a in range(len(normal_L)):
    for idx_b in range(idx_a + 1, len(normal_L)):
        i, j = normal_L[idx_a], normal_L[idx_b]
        ll_norm_pts |= (Ls[i] & Ls[j]) - {0}
W_L = closure(ll_norm_pts)
print(f"\n|ll_norm_pts| = {len(ll_norm_pts)}, |W_L| = {len(W_L)}, W_L subset Q5? {W_L.issubset(q5)}")
print(f"|W_L & G[0]| = {len(W_L & Gs[0])} -> W_L is {'GREEK' if len(W_L & Gs[0]) in (2,8,32) else 'LATIN'}!")
print("Intersection of W_L with every G[i]:", [len(W_L & g) for g in Gs])
print("Intersection of W_L with every L[j]:", [len(W_L & l) for l in Ls])
print(f"|W_G & W_L| = {len(W_G & W_L)}!")

# 3. Check ALL pairwise intersections of the 8 normal Greeks with W_G, and 8 normal Latins with W_L!
print("\n=== CHECKING IF ALL 8 NORMAL GREEKS ARE DISJOINT FROM W_L, AND ALL 8 NORMAL LATINS ARE DISJOINT FROM W_G ===")
# Wait: W_G is a 5-subspace, and every G[i] meets W_G in... let's print!
# Also check: what is the union of the 8 normal Greeks + G[3] vs W_G?
U_G = set().union(*Gs)
U_L = set().union(*Ls)
print(f"|U_G| = {len(U_G)} (incl 0), |U_L| = {len(U_L)} (incl 0), |U_G & U_L| = {len(U_G & U_L)} (incl 0)")
print(f"U_G & U_L (nonzeros) = {[hex(x) for x in sorted((U_G & U_L) - {0})]}")

# 4. WAIT A SECOND! Check W_G & W_L! And check how G[0..8] sit inside Q_5 relative to W_G and W_L!
# Look at the 3 special Latins L[2], L[7], L[8] and G[3]:
print("\n=== SPECIAL BLOCK: G[3] and L[2], L[7], L[8] ===")
for j in special_L:
    print(f"  |L[{j}] & W_G| = {len(Ls[j] & W_G)}, |L[{j}] & W_L| = {len(Ls[j] & W_L)}, |L[{j}] & G[3]| = {len(Ls[j] & Gs[3])}")
print(f"  |G[3] & W_G| = {len(Gs[3] & W_G)}, |G[3] & W_L| = {len(Gs[3] & W_L)}")

# Check: are the 4 sheets {G[3], L[2], L[7], L[8]} covering ALL of U^perp? Or what?
U = (Gs[3] & Ls[2])
print(f"  U = G[3] & L[2]: |U| = {len(U)}")
for j in special_L:
    assert U.issubset(Ls[j])
# Check pairwise intersections of L[2], L[7], L[8]!
print(f"  |L[2] & L[7]| = {len(Ls[2] & Ls[7])}, |L[2] & L[8]| = {len(Ls[2] & Ls[8])}, |L[7] & L[8]| = {len(Ls[7] & Ls[8])}")
print(f"  |L[2] & L[7] & L[8]| = {len(Ls[2] & Ls[7] & Ls[8])}")

# 5. CHECK IF THE 8 NORMAL GREEKS + 8 NORMAL LATINS ARE JUST AN AFFINE / SPREAD CONSTRUCTION IN Q_5 / (W_G, W_L)!!
# Since W_G and W_L are two 5-subspaces: if W_G & W_L = {0}, then F_2^{10} = W_G (+) W_L!!
# Every 5-subspace disjoint from W_L is a GRAPH of a skew-symmetric map W_G -> W_L!
# WAIT A SECOND!! CHECK THAT!!
if len(W_G & W_L) == 1:
    print("\n*** BOOM!! F_2^{10} = W_G (+) W_L (COMPLEMENTARY MAXIMAL TOTALLY SINGULAR 5-SUBSPACES)!! ***")
    # Check which sheets are graphs over W_G (disjoint from W_L) and which are graphs over W_L (disjoint from W_G)!
    print("  Greeks disjoint from W_L:", [i for i, g in enumerate(Gs) if len(g & W_L) == 1])
    print("  Latins disjoint from W_G:", [j for j, l in enumerate(Ls) if len(l & W_G) == 1])
else:
    print(f"\nW_G & W_L has size {len(W_G & W_L)} (dim {len(W_G & W_L).bit_length() - 1})!")
    # Check ALL 5-subspaces in Q_5 that contain ALL G-G points? Wait: W_G is NOT a subset of Q5 if Q5 != 0!
    # Print basis of W_G and W_L!
    def basis_of(S):
        b = []
        cur = {0}
        for v in sorted(S):
            if v not in cur:
                b.append(v)
                cur |= {x ^ v for x in cur}
        return b
    print("  Basis of W_G:", [hex(x) for x in basis_of(W_G)])
    print("  Basis of W_L:", [hex(x) for x in basis_of(W_L)])
    print("  Q5 on W_L:", set(Q5(v) for v in W_L))
