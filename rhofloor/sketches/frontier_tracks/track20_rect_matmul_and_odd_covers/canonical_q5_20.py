#!/usr/bin/env python3
"""
Change coordinates of our 20-sheet linear cover of Q_5^{-1}(0) into the canonical symplectic
basis where:
  U   = span(e_{x0}, e_{x1})
  W_G = span(e_{x0}, e_{x1}, e_{x2}, e_{x3}, e_{x4})
  W_L = span(e_{x0}, e_{x1}, e_{y2}, e_{y3}, e_{y4})
and print the EXACT equations of all 20 sheets!
"""
import numpy as np
from inspect_q5_20 import Gs, Ls, Q5, omega5, q5


def closure(pts):
    s = {0}
    for p in pts:
        s |= {x ^ p for x in s}
    return s


def find_basis(S):
    b = []
    cur = {0}
    for v in sorted(S):
        if v not in cur:
            b.append(v)
            cur |= {x ^ v for x in cur}
    return b


# Recover W_G, W_L, U
gg_pts = set()
for i in range(len(Gs)):
    for j in range(i + 1, len(Gs)):
        gg_pts |= (Gs[i] & Gs[j]) - {0}
W_G = closure(gg_pts)

normal_L = [0, 1, 3, 4, 5, 6, 9, 10]
ll_pts = set()
for a in range(len(normal_L)):
    for b in range(a + 1, len(normal_L)):
        ll_pts |= (Ls[normal_L[a]] & Ls[normal_L[b]]) - {0}
W_L = closure(ll_pts)
U = W_G & W_L

# Build canonical hyperbolic basis (ex[0..4], ey[0..4]) with:
#   ex[0..1] basis of U
#   ex[0..4] basis of W_G
#   ey[2..4] in W_L dual to ex[2..4]
#   ey[0..1] in Q5^-1(0) dual to ex[0..1] and perp to ex[2..4], ey[2..4]
u_basis = find_basis(U)
assert len(u_basis) == 2
ex = list(u_basis)
cur = set(U)
for v in sorted(W_G):
    if v not in cur:
        ex.append(v)
        cur |= {x ^ v for x in cur}
        if len(ex) == 5:
            break
assert len(ex) == 5

# Find ey[2..4] in W_L such that omega5(ex[i], ey[j]) = delta_{ij} (i in 0..4, j in 2..4)
ey = [0] * 5
for j in (2, 3, 4):
    for v in W_L:
        if all(omega5(ex[i], v) == (1 if i == j else 0) for i in range(5)):
            ey[j] = v
            break
    assert ey[j] != 0

# Find ey[0], ey[1] in q5 such that omega5(ex[i], ey[j]) = delta_{ij} and omega5(ey[k], ey[j]) = 0 for k in 2..4 (and ey[0] perp ey[1])
for j in (0, 1):
    for v in q5:
        ok = all(omega5(ex[i], v) == (1 if i == j else 0) for i in range(5))
        ok = ok and all(omega5(ey[k], v) == 0 for k in (2, 3, 4))
        if j == 1:
            ok = ok and omega5(ey[0], v) == 0
        if ok:
            ey[j] = v
            break
    assert ey[j] != 0

# Verify hyperbolic basis!
for i in range(5):
    assert Q5(ex[i]) == 0 and Q5(ey[i]) == 0
    for j in range(5):
        assert omega5(ex[i], ex[j]) == 0
        assert omega5(ey[i], ey[j]) == 0
        assert omega5(ex[i], ey[j]) == (1 if i == j else 0)
print("Built canonical hyperbolic basis (ex[0..4], ey[0..4])!")

# Coordinate map: for any v in F_2^{10}, x_i = omega5(v, ey[i]), y_i = omega5(v, ex[i])!
def coords(v):
    x = tuple(omega5(v, ey[i]) for i in range(5))
    y = tuple(omega5(v, ex[i]) for i in range(5))
    return x, y

def describe_sheet(name, S):
    # Express S as a 5x10 RREF matrix in (y0, y1, y2, y3, y4, x0, x1, x2, x3, x4) order?
    # Better: check if it's parameterized by (y0, y1, x2, x3, x4) [for normal G]
    # or (y0, y1, y2, y3, y4) [for normal L]
    pts_c = [coords(v) for v in S]
    # Check unique (y0, y1, x2, x3, x4)
    kG = {(y[0], y[1], x[2], x[3], x[4]) for x, y in pts_c}
    kL = {(y[0], y[1], y[2], y[3], y[4]) for x, y in pts_c}
    if len(kG) == 32:
        # Normal Greek! Extract c1, c2, alpha where y' = y0*c1 + y1*c2, x0 = x'.c1 + a*y1, x1 = x'.c2 + a*y0!
        # Find point with (y0,y1,x2,x3,x4) = (1,0,0,0,0) and (0,1,0,0,0)
        p10 = [ (x, y) for x, y in pts_c if (y[0], y[1], x[2], x[3], x[4]) == (1, 0, 0, 0, 0) ][0]
        p01 = [ (x, y) for x, y in pts_c if (y[0], y[1], x[2], x[3], x[4]) == (0, 1, 0, 0, 0) ][0]
        c1 = p10[1][2:]
        c2 = p01[1][2:]
        a1 = p10[0][1]  # x1 when y0=1, y1=0, x'=0
        a2 = p01[0][0]  # x0 when y0=0, y1=1, x'=0
        b1 = p10[0][0]  # x0 when y0=1, y1=0, x'=0
        b2 = p01[0][1]  # x1 when y0=0, y1=1, x'=0
        print(f"  {name}: PARAM(y0,y1,x') c1={c1}, c2={c2}, (x0@10={b1}, x1@10={a1}, x0@01={a2}, x1@01={b2})")
    elif len(kL) == 32:
        # Normal Latin! Parameterized by (y0, y1, y2, y3, y4)!
        # So x = M * y for a 5x5 skew-symmetric matrix M!
        cols = []
        for j in range(5):
            unit = tuple(1 if i == j else 0 for i in range(5))
            pt = [x for x, y in pts_c if y == unit][0]
            cols.append(pt)
        M = np.array(cols, dtype=int).T
        d1 = tuple(int(M[i, 0]) for i in (2, 3, 4))
        d2 = tuple(int(M[i, 1]) for i in (2, 3, 4))
        sub3 = M[2:, 2:].tolist()
        print(f"  {name}: GRAPH x=My: d1={d1}, d2={d2}, m01={M[0,1]}, sub3={sub3}")
    else:
        # Special sheet (inside U^perp, so y0 = y1 = 0)!
        y01s = {(y[0], y[1]) for x, y in pts_c}
        # Quotient by U = (x0, x1 free): collect (x2,x3,x4; y2,y3,y4)
        q3 = sorted({(x[2:], y[2:]) for x, y in pts_c})
        print(f"  {name}: SPECIAL y01={y01s}, |Q3_proj|={len(q3)}, Q3_basis_pts={q3[1:4]}")

print("\n=== ALL 9 GREEKS IN CANONICAL BASIS ===")
for i, g in enumerate(Gs):
    describe_sheet(f"G[{i}]", g)
print("\n=== ALL 11 LATINS IN CANONICAL BASIS ===")
for j, l in enumerate(Ls):
    describe_sheet(f"L[{j}]", l)
