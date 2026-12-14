#!/usr/bin/env python3
"""
Analyze the exact derivative-rank distribution r(a) and Plotkin hyperplane splits
for selected representative wt <= 2^{N-2} cubics on N = 6 and N = 7.
Goal: Find the shortest, cleanest, 100%-elementary proof of the RM(3, N) wt <= 2^{N-2} dichotomy.
"""

import numpy as np
from collections import Counter


def make_vars(n: int):
    idx = np.arange(1 << n, dtype=np.int64)
    return [(idx >> i) & 1 for i in range(n)]


def gf2_rank(M: np.ndarray) -> int:
    A = M.copy() & 1
    rows, cols = A.shape
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i, c]:
                piv = i
                break
        if piv is None:
            continue
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        for i in range(r + 1, rows):
            if A[i, c]:
                A[i] ^= A[r]
        r += 1
    return r


def analyze(name: str, f: np.ndarray, n: int):
    f = f.astype(np.uint8)
    N = 1 << n
    wt = int(f.sum())
    W_f = N - 2 * wt
    # For each a in 0..N-1, compute D_a f(x) = f(x ^ a) ^ f(x), W(D_a f), and rank(B_a) = 2*r(a)
    r_counts = Counter()
    w_by_r = Counter()
    for a in range(N):
        Da = f ^ f[np.arange(N) ^ a]
        Wa = N - 2 * int(Da.sum())
        # Compute B_a on basis vectors e_i, e_j: Da(e_i ^ e_j) ^ Da(e_i) ^ Da(e_j) ^ Da(0)
        Ba = np.zeros((n, n), dtype=np.uint8)
        d0 = Da[0]
        for i in range(n):
            ei = 1 << i
            for j in range(n):
                ej = 1 << j
                Ba[i, j] = Da[ei ^ ej] ^ Da[ei] ^ Da[ej] ^ d0
        r = gf2_rank(Ba) // 2
        r_counts[r] += 1
        w_by_r[(r, Wa)] += 1
    print(f"\n[{name}] n={n}, wt={wt}/{N} (quarter={N//4}), W(f)={W_f}")
    print(f"  r(a) counts: {dict(sorted(r_counts.items()))}")
    print(f"  (r(a), W(D_a f)) counts: {dict(sorted(w_by_r.items()))}")
    # Also check: is there ANY hyperplane (mask, c) where wt(f|_{H}) <= 2^{n-3} AND deg(f|_H) = 3?
    min_h_wt = N
    zero_h = 0
    for mask in range(1, N):
        # Partition indices by parity(x & mask)
        par = np.zeros(N, dtype=np.uint8)
        for b in range(n):
            if (mask >> b) & 1:
                par ^= ((np.arange(N) >> b) & 1).astype(np.uint8)
        w0 = int(f[par == 0].sum())
        w1 = int(f[par == 1].sum())
        if w0 == 0 or w1 == 0:
            zero_h += 1
        min_h_wt = min(min_h_wt, w0, w1)
    print(f"  hyperplane splits: #zero_half={zero_h}, min_half_wt={min_h_wt} (min_RM3_on_{n-1}={1<<(n-4)})")


def main():
    y6 = make_vars(6)
    analyze("N=6: 012+345 (wt=14)", (y6[0]&y6[1]&y6[2]) ^ (y6[3]&y6[4]&y6[5]), 6)
    analyze("N=6: f1=(01+2)(03+15+4) (wt=16)", ((y6[0]&y6[1])^y6[2]) & ((y6[0]&y6[3])^(y6[1]&y6[5])^y6[4]), 6)
    analyze("N=6: O3=012+034+135", (y6[0]&y6[1]&y6[2]) ^ (y6[0]&y6[3]&y6[4]) ^ (y6[1]&y6[3]&y6[5]), 6)

    y7 = make_vars(7)
    analyze("N=7: 012+345+036 (wt=32)", (y7[0]&y7[1]&y7[2]) ^ (y7[3]&y7[4]&y7[5]) ^ (y7[0]&y7[3]&y7[6]), 7)
    analyze("N=7: 0(12+34)+156 (wt=32)", (y7[0]&((y7[1]&y7[2])^(y7[3]&y7[4]))) ^ (y7[1]&y7[5]&y7[6]), 7)
    analyze("N=7: 012+234+456 (wt=32)", (y7[0]&y7[1]&y7[2]) ^ (y7[2]&y7[3]&y7[4]) ^ (y7[4]&y7[5]&y7[6]), 7)
    # Also a 1-cuttable high-rank example on N=7:
    analyze("N=7: 0(12+34+56) [1-cuttable!]", y7[0] & ((y7[1]&y7[2])^(y7[3]&y7[4])^(y7[5]&y7[6])), 7)


if __name__ == "__main__":
    main()
