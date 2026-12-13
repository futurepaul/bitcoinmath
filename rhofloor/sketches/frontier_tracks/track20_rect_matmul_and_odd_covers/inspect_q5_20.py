#!/usr/bin/env python3
"""
Inspect the exact 20-sheet linear cover of Q_5^{-1}(0) found by WalkSAT!
Discover its exact algebraic/geometric structure so we can generalize it to ALL odd b = 2k + 1!
"""
from itertools import combinations

G_bases = [
    [961, 162, 612, 552, 432],
    [577, 34, 772, 648, 432],
    [793, 402, 28, 416, 832],
    [1, 898, 580, 584, 464],
    [449, 546, 36, 40, 80],
    [641, 514, 548, 8, 240],
    [2, 516, 152, 32, 768],
    [961, 930, 100, 104, 112],
    [321, 674, 68, 552, 336],
]

L_bases = [
    [837, 386, 712, 400, 160],
    [65, 290, 72, 16, 128],
    [643, 836, 136, 208, 96],
    [5, 6, 520, 272, 224],
    [521, 278, 288, 576, 640],
    [513, 10, 4, 48, 320],
    [769, 258, 52, 88, 896],
    [257, 146, 916, 56, 960],
    [147, 660, 672, 704, 256],
    [273, 524, 544, 64, 384],
    [385, 130, 356, 168, 512],
]

def span_set(basis):
    s = {0}
    for b in basis:
        s |= {x ^ b for x in s}
    return s

def Q5(v):
    return bin((v & 31) & (v >> 5)).count("1") & 1

def omega5(u, v):
    return (bin((u & 31) & (v >> 5)).count("1") + bin((u >> 5) & (v & 31)).count("1")) & 1

def gf2_dim(vecs):
    basis = []
    for v in vecs:
        x = v
        for b in basis:
            if (x ^ b) < x:
                x ^= b
        if x:
            basis.append(x)
    return len(basis)

Gs = [span_set(b) for b in G_bases]
Ls = [span_set(b) for b in L_bases]

# Verify 100% cover of Q_5^{-1}(0)
q5 = {v for v in range(1024) if Q5(v) == 0}
cov = set()
for s in Gs + Ls:
    assert len(s) == 32 and s.issubset(q5)
    cov |= s
assert cov == q5
print(f"VERIFIED: {len(Gs)} Greeks + {len(Ls)} Latins = {len(Gs)+len(Ls)} linear 5-sheets cover ALL {len(q5)} points of Q_5^-1(0)!")

# Inspect the 9 Greeks!
# Every pair G_i cap G_j has 1 nonzero point p_{ij}. How many distinct p_{ij} are there, and what subspace do they span?!
gg_pts = {}
for i in range(len(Gs)):
    for j in range(i + 1, len(Gs)):
        inter = (Gs[i] & Gs[j]) - {0}
        assert len(inter) == 1
        p = next(iter(inter))
        gg_pts.setdefault(p, []).append((i, j))

print(f"\n=== GREEKS (9) PAIRWISE INTERSECTIONS ({len(gg_pts)} distinct nonzero points) ===")
for p, pairs in sorted(gg_pts.items(), key=lambda kv: -len(kv[1])):
    # which Greeks contain p?
    gs = [i for i in range(len(Gs)) if p in Gs[i]]
    ls = [j for j in range(len(Ls)) if p in Ls[j]]
    print(f"  p=0x{p:03x}: in {len(gs)} Greeks {gs}, in {len(ls)} Latins {ls}")
print(f"  Dimension of span of all G-G intersection points: {gf2_dim(gg_pts.keys())}")
print(f"  Total points covered by 9 Greeks alone: {len(set().union(*Gs)) - 1} / 527 nonzeros!")

# Inspect the 11 Latins!
ll_pts = {}
for i in range(len(Ls)):
    for j in range(i + 1, len(Ls)):
        inter = (Ls[i] & Ls[j]) - {0}
        if len(inter) > 1:
            print(f"  BIG L-L intersection: L[{i}] & L[{j}] has {len(inter)} nonzeros (dim 3)!")
        for p in inter:
            ll_pts.setdefault(p, set()).add((i, j))

print(f"\n=== LATINS (11) SUMMARY ===")
print(f"  Total points covered by 11 Latins alone: {len(set().union(*Ls)) - 1} / 527 nonzeros!")
# For each Latin L_j, how many Greeks does it intersect nontrivially?
for j in range(len(Ls)):
    hits = [(i, len(Gs[i] & Ls[j]) - 1) for i in range(len(Gs)) if len(Gs[i] & Ls[j]) > 1]
    l_hits = [(k, len(Ls[k] & Ls[j]) - 1) for k in range(len(Ls)) if k != j and len(Ls[k] & Ls[j]) > 2]
    print(f"  L[{j:2d}]: hits Greeks {hits}, big L-hits (>1 nonzero) {l_hits}")

# Check the 3 points of mult 4!
U = {0x1c7, 0x253, 0x394}
print("\n=== MULT-4 SUBSPACE U = {0x1c7, 0x253, 0x394} ===")
for u in sorted(U):
    gs = [i for i in range(len(Gs)) if u in Gs[i]]
    ls = [j for j in range(len(Ls)) if u in Ls[j]]
    print(f"  u=0x{u:03x}: Greeks={gs}, Latins={ls}")
# Check if ALL sheets containing U are inside U^perp!
u_perp = {v for v in q5 if all(omega5(v, u) == 0 for u in U)}
print(f"  |U^perp cap Q_5^-1(0)| = {len(u_perp)} (expected 4 * 36 = 144!)")
for idx, s in enumerate(Gs):
    print(f"  |G[{idx}] cap U^perp| = {len(s & u_perp)} (dim {(len(s & u_perp)).bit_length()-1}), |G[{idx}] cap U| = {len(s & U)}")
for idx, s in enumerate(Ls):
    print(f"  |L[{idx}] cap U^perp| = {len(s & u_perp)} (dim {(len(s & u_perp)).bit_length()-1}), |L[{idx}] cap U| = {len(s & U)}")
