#!/usr/bin/env python3
"""
Check Case (3, 2) with deg(uv) <= 4 and Case (3, 3) with deg(uv) <= 4!
"""
from itertools import combinations
import random

def wedge(a, b):
    z = set()
    for i in a:
        for j in b:
            if not (i & j):
                z ^= {i | j}
    return z

def poly_mul(a, b):
    z = set()
    for i in a:
        for j in b:
            z ^= {i | j}
    return z

def top_part(p, d):
    return {m for m in p if m.bit_count() == d}

def poly_deg(p):
    return max((m.bit_count() for m in p), default=-1)

# 1. Check Case (3, 2) for r = 4 (B = x0x1 + x2x3 + x4x5 + x6x7 on 8 vars):
# Earlier we proved ker(C -> C ^ B) == {l ^ B}!
# If u = (l * B) + Q_u + alpha + c1, v = B + beta + c2:
# Look at u * v = (l*B + Q_u + alpha + c1) * (B + beta + c2)!
# Since deg(u * v) <= 4, wait: l*B * B = l*B (deg 3), so deg-5 part is ZERO automatically!
# What is the deg-4 part of u * v?
# It is: (l ^ beta ^ B) + (Q_u ^ B)!!
# WAIT A SECOND!! Q_u is an ARBITRARY quadratic in u!!
# So Q_u ^ B CAN BE A_r ^ B_r (e.g. take u = x0 * B + A_r, v = B) -> Wait:
# If u = (x0 * B) + A_r (deg 3) and v = B (deg 2):
#   deg(u * v) = deg(x0 * B + A_r * B) = 4 (NO deg 5 part because x0 * B * B = x0 * B has deg 3!!)!
#   AND its deg-4 part is A_r ^ B, which STILL needs r cuts!!
print("=== CHECKING CASE (3, 2) WITH QUADRATIC PART IN u ===")
# Example: B = x0x1 + x2x3 + x4x5 (rank 6), A = x6x7 + x8x9 + x10x11 (rank 6 on disjoint vars),
# u = x0 * B + A (deg 3!), v = B (deg 2!).
B = {(1<<0)|(1<<1), (1<<2)|(1<<3), (1<<4)|(1<<5)}
A = {(1<<6)|(1<<7), (1<<8)|(1<<9), (1<<10)|(1<<11)}
u = poly_mul({1<<0}, B) ^ A
v = B
uv = poly_mul(u, v)
print(f"deg(u) = {poly_deg(u)}, deg(v) = {poly_deg(v)}, deg(u*v) = {poly_deg(uv)}")
print(f"quartic(u*v) == quartic(A*B)? {top_part(uv, 4) == top_part(poly_mul(A, B), 4)}")

# 2. Check Case (3, 3) with deg(u * v) <= 4!
# Example: u = x0 * A + A (wait, no, let C = x12 * (A + B)??)
# Take u = x12 * A_r + A_r? No, take u = (1 + x12) * A_r, v = (1 + x12) * B_r!
# Wait: u has deg 3 (top part x12 * A_r), v has deg 3 (top part x12 * B_r)!
# What is u * v?!
# (1 + x12)^2 * A_r * B_r = (1 + x12) * A_r * B_r -> deg 5!
# Instead take u = x12 * (A_r + B_r) + A_r, v = x12 * (A_r + B_r) + B_r!
# Compute u * v = x12 * (A_r + B_r)^2 + x12 * (A_r + B_r) * (A_r + B_r) + A_r * B_r = A_r * B_r!!
# OH!! MY!! GOD!!
x12 = 1 << 12
u33 = poly_mul({x12}, A ^ B) ^ A
v33 = poly_mul({x12}, A ^ B) ^ B
uv33 = poly_mul(u33, v33)
print("\n=== CHECKING CASE (3, 3) WITH deg(u * v) == 4 ===")
print(f"deg(u33) = {poly_deg(u33)}, deg(v33) = {poly_deg(v33)}, deg(u33*v33) = {poly_deg(uv33)}")
print(f"u33 * v33 == A * B EXACTLY? {uv33 == poly_mul(A, B)}")
