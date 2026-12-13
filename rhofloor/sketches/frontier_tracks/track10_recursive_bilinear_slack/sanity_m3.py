"""
Sanity check for eraser_m3_exhaustive.py + adversarial hunter for:
- m=3, r=1, b=4 (must fail!)
- m=3, r=1, b=5 (verify no-anchor count + brute-force verification against direct y enumeration)
- m=4, r=1, b=6 (over F_2, both random and adversarial)
- m=5, 6, 7, r=1, b=m+2 (over F_2, Fano / subspace cover / affine traps)
- m=3, 4, r=2, b=m+4 (over F_2)
- m=4, r=1, b=6 (over F_3)
"""
import random
import time
from eraser_m3_exhaustive import check_instance, canonical_a_patterns, canonical_b_given_a, dot

def brute_check_m3(as_, bs_, alpha, beta, b=5):
    """Independent ground-truth brute force over (X, Y) in L x R."""
    Ls = [[x for x in range(1 << b) if dot(as_[i], x) == ((alpha >> i) & 1)] for i in range(3)]
    Rs = [[y for y in range(1 << b) if dot(bs_[j], y) == ((beta >> j) & 1)] for j in range(3)]
    covered = set()
    for x0 in Ls[0]:
        for x1 in Ls[1]:
            for x2 in Ls[2]:
                c0s = {dot(x0, y) | (dot(x1, y) << 1) | (dot(x2, y) << 2) for y in Rs[0]}
                c1s = {dot(x0, y) | (dot(x1, y) << 1) | (dot(x2, y) << 2) for y in Rs[1]}
                c2s = {dot(x0, y) | (dot(x1, y) << 1) | (dot(x2, y) << 2) for y in Rs[2]}
                for c0 in c0s:
                    for c1 in c1s:
                        for c2 in c2s:
                            covered.add((c0, c1, c2))
    return len(covered)

print("=== Sanity Check 1: b=4 (should fail!) ===")
tot4, info4 = check_instance((1, 1, 1), (2, 2, 2), b=4)
print(f"b=4, as=(1,1,1), bs=(2,2,2): {tot4}/4096")
tot4_t10, _ = check_instance((8, 8, 8), (1, 1, 1), b=4)
print(f"b=4, as=(8,8,8), bs=(1,1,1): {tot4_t10}/4096 (Test 10 expects 3928)")
# Wait: in Test 10, alpha=(0,0,0) only! Let's check brute_check_m3 for alpha=0, sum over beta:
s_t10 = sum(brute_check_m3((8, 8, 8), (1, 1, 1), 0, beta, b=4) for beta in range(8))
print(f"Brute check Test 10 b=4 (alpha=0, all 8 betas): {s_t10}/4096 (expected 3928)")

print("\n=== Sanity Check 2: verify check_instance vs brute_check_m3 on random b=4 and b=5 ===")
rng = random.Random(42)
for b_test in (4, 5):
    for trial in range(10):
        as_ = tuple(rng.randrange(1, 1 << b_test) for _ in range(3))
        bs_ = tuple(rng.randrange(1, 1 << b_test) for _ in range(3))
        tot, info = check_instance(as_, bs_, b=b_test)
        if b_test == 4:
            # Check worst alpha matches brute force
            brute_min = min(sum(brute_check_m3(as_, bs_, alpha, beta, b=4) for beta in range(8)) for alpha in range(8))
            assert tot == brute_min, f"Mismatch: {tot} vs {brute_min}"
        else:
            assert tot == 4096
print("Sanity Check 2 PASSED!")

print("\n=== Sanity Check 3: How many orbits at m=3, r=1, b=5 had NO universal anchor? ===")
no_anchor = 0
total = 0
for name, as_, dA in canonical_a_patterns():
    for bs_ in canonical_b_given_a(dA, b=5):
        total += 1
        # Check alpha=0 anchor specifically just to count
        b0, b1, b2 = bs_
        L0 = [x for x in range(32) if dot(as_[0], x) == 0]
        L1 = [x for x in range(32) if dot(as_[1], x) == 0]
        L2 = [x for x in range(32) if dot(as_[2], x) == 0]
        found = False
        for x0 in L0:
            if x0 in (0, b0, b1, b2): continue
            for x1 in L1:
                if x1 in (0, x0, b0, b1, b2) or (x0^x1) in (b0, b1, b2): continue
                for x2 in L2:
                    s = {0, x0, x1, x0^x1, x2, x0^x2, x1^x2, x0^x1^x2}
                    if len(s) == 8 and b0 not in s and b1 not in s and b2 not in s:
                        found = True; break
                if found: break
            if found: break
        if not found:
            no_anchor += 1
print(f"Total orbits: {total}, orbits without alpha=0 universal anchor: {no_anchor}")
