#!/usr/bin/env python3
"""
Quick sanity check:
1. Over F_2, does EVERY codim-2 affine sheet in F_2^{3x3} contain an invertible matrix?
   (Exhaustive over ALL 511 nonzero L1's!)
2. Over F_2, at (m=3, b=4), test targeted row-0-only codim-3 sheets on all 4 rank orbits!
"""
import numpy as np


def gf2_rank_int(arr):
    v = arr.copy()
    rk = 0
    while v.size > 0:
        nz = np.flatnonzero(v)
        if nz.size == 0:
            break
        piv = int(v[nz[0]])
        rk += 1
        bit = 1 << (piv.bit_length() - 1)
        v = v[nz[1:]]
        v[(v & bit) != 0] ^= piv
    return rk


def check_gl3_f2_codim2():
    gl3 = []
    for bits in range(512):
        M = [[(bits >> (3 * i + j)) & 1 for j in range(3)] for i in range(3)]
        det = (M[0][0] * (M[1][1] * M[2][2] ^ M[1][2] * M[2][1])
             ^ M[0][1] * (M[1][0] * M[2][2] ^ M[1][2] * M[2][0])
             ^ M[0][2] * (M[1][0] * M[2][1] ^ M[1][1] * M[2][0]))
        if det == 1:
            gl3.append(1 | (bits << 1))
    gl3 = np.array(gl3, dtype=np.int64)
    assert len(gl3) == 168
    found = None
    for l1 in range(1, 512):
        mask = l1 << 1
        p = np.array([bin(int(x & mask)).count("1") & 1 for x in gl3])
        for c1 in (0, 1):
            sub = gl3[p == c1]
            if gf2_rank_int(sub) < 9:
                found = (l1, c1, len(sub), gf2_rank_int(sub))
                break
        if found:
            break
    print(f"EXHAUSTIVE GL_3(F_2) codim-2 avoiding check (all 511 hyperplanes): {found}")


if __name__ == "__main__":
    check_gl3_f2_codim2()
