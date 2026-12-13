#!/usr/bin/env python3
"""
Pure-stdlib, ZERO-FLOAT exact algebraic & rational verifier for Wave 37A (Sketch 51).
Uses ONLY exact Python `int`, `math.comb`, `math.isqrt`, and `fractions.Fraction`.
"""

from __future__ import annotations
import json
import math
from fractions import Fraction
from pathlib import Path
from typing import List, Tuple


def poly_trim(a: List[int]) -> List[int]:
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def poly_mul(a: List[int], b: List[int], p: int) -> List[int]:
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    res[i + j] = (res[i + j] + ai * bj) % p
    return poly_trim(res)


def poly_mod(a: List[int], b: List[int], p: int) -> List[int]:
    a = poly_trim(a)
    b = poly_trim(b)
    db = len(b) - 1
    inv_lb = pow(b[-1], p - 2, p)
    while len(a) - 1 >= db and not (len(a) == 1 and a[0] == 0):
        c = (a[-1] * inv_lb) % p
        shift = len(a) - 1 - db
        for i in range(db + 1):
            a[shift + i] = (a[shift + i] - c * b[i]) % p
        a = poly_trim(a)
    return a


def poly_powmod(base: List[int], exp: int, mod: List[int], p: int) -> List[int]:
    res = [1]
    b = poly_mod(base, mod, p)
    while exp > 0:
        if exp & 1:
            res = poly_mod(poly_mul(res, b, p), mod, p)
        b = poly_mod(poly_mul(b, b, p), mod, p)
        exp >>= 1
    return res


def poly_gcd(a: List[int], b: List[int], p: int) -> List[int]:
    a = poly_trim(a)
    b = poly_trim(b)
    while not (len(b) == 1 and b[0] == 0):
        a, b = b, poly_mod(a, b, p)
    inv_la = pow(a[-1], p - 2, p)
    return [(x * inv_la) % p for x in a]


def count_roots_cubic(c0: int, c1: int, c2: int, p: int) -> int:
    f = [c0 % p, c1 % p, c2 % p, 1]
    xp = poly_powmod([0, 1], p, f, p)
    xpmx = xp + [0] * max(0, 2 - len(xp))
    xpmx[1] = (xpmx[1] - 1) % p
    xpmx = poly_trim(xpmx)
    g = poly_gcd(f, xpmx, p)
    return len(g) - 1


def exact_mad(n: int) -> Fraction:
    k = n // 2
    cb = math.comb(2 * k, k)
    if n % 2 == 0:
        return Fraction(k * cb, 4 ** k)
    return Fraction((2 * k + 1) * cb, 2 * (4 ** k))


def exact_ec_order(A: int, B: int, p: int) -> int:
    tot = 1
    for x in range(p):
        rhs = (x * x * x + A * x + B) % p
        if rhs == 0:
            tot += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            tot += 2
    return tot


def main() -> None:
    checks = 0

    # 1. Exact rational PTF sharp certificate:
    #    8 / sqrt(2 * pi) < 476765550 / 149384251
    #    Equivalent to: 64 < (476765550 / 149384251)^2 * 2 * pi.
    #    Using exact lower bound pi > 314159265358979323846 / 10^20 (Mathlib Real.pi_gt_d20):
    pi_lo = Fraction(314159265358979323846, 10 ** 20)
    c_sharp = Fraction(476765550, 149384251)
    assert Fraction(64, 1) < (c_sharp ** 2) * 2 * pi_lo
    checks += 1

    # Also check Wallis block inequality (squared) at n in {256, 257, 384, 385, 521, 522} for d in 1..10:
    # 2 * pi_hi * mad(n)^2 * (n + d)^2 <= n * (n + 2d)^2
    pi_hi = Fraction(314159265358979323847, 10 ** 20)
    for n in [1, 2, 15, 256, 257, 384, 385, 521, 522]:
        m = exact_mad(n)
        for d in [1, 2, 3, 4, 8, 10]:
            assert 2 * pi_hi * (m ** 2) * ((n + d) ** 2) <= n * ((n + 2 * d) ** 2)
            checks += 1

    # 2. Exact curve cubic-splitting & cubic-residue witnesses
    p256 = (1 << 256) - (1 << 32) - 977
    n256 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    beta256 = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
    assert p256 % 3 == 1 and p256 % 4 == 3
    assert n256 % 2 == 1 and n256 != p256
    # (-7)^((p-1)/3) mod p256 == beta256 != 1, and beta256^3 == 1 mod p256
    c_neg7 = pow((-7) % p256, (p256 - 1) // 3, p256)
    assert c_neg7 == beta256
    assert beta256 != 1
    assert pow(beta256, 3, p256) == 1
    assert count_roots_cubic(7, 0, 0, p256) == 0
    checks += 6

    # All 5 secp384k1 candidates
    secp384 = [
        ((1 << 384) - 25454517, 10),
        ((1 << 384) - 225114369, 7),
        ((1 << 384) - 464289, 7),
        ((1 << 384) - 3474933, 11),
        ((1 << 384) - (1 << 192) - 7036553, 7),
    ]
    for p384, b384 in secp384:
        assert p384 % 3 == 1
        assert pow((-b384) % p384, (p384 - 1) // 3, p384) != 1
        assert count_roots_cubic(b384, 0, 0, p384) == 0
        checks += 3

    # NIST P-521 (secp521r1)
    p521 = (1 << 521) - 1
    b521 = 0x0051953EB9618E1C9A1F929A21A0B68540EEA2DA725B99B315F3B8B489918EF109E156193951EC7E937B1652C0BD3BB1BF073573DF883D2C34F1EF451FD46B503F00
    n521 = 0x01FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFA51868783BF2F966B7FCC0148F709A5D03BB5C9B8899C47AEBB6FB71E91386409
    assert p521 % 3 == 1 and p521 % 4 == 3
    assert n521 % 2 == 1 and n521 != p521
    assert (-16 * (4 * pow(-3, 3, p521) + 27 * pow(b521, 2, p521))) % p521 != 0
    assert count_roots_cubic(b521, -3, 0, p521) == 0
    # Cross-check exact P-521 Frobenius Bézout witness embedded in ShortIntervalBurgessAndPtfSharpFloor.lean:
    f521 = [b521 % p521, (-3) % p521, 0, 1]
    frob_xp = [
        0x16a8ab4b34f867250751df944f1679db1cc593d80aace386ee759cd1f945743841385b396522047f7722ab7cd1801d0f6df96388c84819bb65c5c5287faf5279ac7,
        0x1a3735a4a038b2ca232627d4ef5ba42a2ea0ed1abfcf178c73fe61885e604a1e316867522e933e53bb0f3283bcf3cc7f5c9517436b73963dba94fb84f2b9b071bf0,
        0x4abaa5a6583cc6d7c571035d874c312719d3613faa98e3c88c53197035d45e3df63d2634d6efdc0446eaa41973ff17849034e3b9bdbf3224d1d1d6bc02856c329c,
    ]
    frob_g = [frob_xp[0], frob_xp[1] - 1, frob_xp[2]]
    frob_inv = [
        0x19e72e5691af1c1f1d3f2591c5ad09ec28f1c524714ca75db089cdb9151ca2289840d94ce56793c78b66ef3540572cc405cdc465d82e1a6f69d82c27053ff163aa6,
        0xc15e4c9246ef30c73585fc1a490df170ef8e757f1f37e7a6cde9349746d8493ebb31a91aea6f35b910d943c96ba37d442ea7bb6d45c60ec76150edba53d1fc8264,
        0x124521c5a63d25338751ea837916053183423f151d92bf4710ef90df9f8ccdf063f99af3ab0f0bd1843a16afc69f16b49b9890c324999f97e8e4650532aea382f92,
    ]
    assert poly_powmod([0, 1], p521, f521, p521) == frob_xp
    assert poly_mod(poly_mul(frob_g, frob_inv, p521), f521, p521) == [1]
    checks += 6

    # Curve25519 (1 root: x=0) and SplitCubic control (3 roots: 0, 1, -1)
    assert count_roots_cubic(0, 1, 486662, (1 << 255) - 19) == 1
    assert count_roots_cubic(0, -1, 0, p256) == 3
    checks += 2

    # 3. Exact Smart anomalous curve check: y^2 = x^3 + x + 79 over F_1009 has #E = 1009 = p
    assert exact_ec_order(1, 79, 1009) == 1009
    assert exact_ec_order(0, 7, 1009) == 1029
    checks += 2

    # 4. Exact zero-float single-key PTF degree floors:
    #    Check exact squared inequalities (I_lb)^2 > (c_sharp * d)^2 * n
    #    - secp256k1 (n=256): I_lb = 115 => d = 2 fails (115^2 > (2 * c_sharp)^2 * 256), so deg >= 3!
    #    - secp384k1 (n=384): I_lb = 178 => d = 2 fails, so deg >= 3!
    #    - NIST P-521 (n=521): I_lb = 247 => d = 3 fails (247^2 > (3 * c_sharp)^2 * 521), so deg >= 4!
    for n_bits, I_lb, d_fail in [(256, 115, 2), (384, 178, 2), (521, 247, 3)]:
        assert Fraction(I_lb, 1) ** 2 > ((c_sharp * d_fail) ** 2) * n_bits
        # Also verify exact finite-n bound fails at d_fail
        m = exact_mad(n_bits)
        assert Fraction(8 * d_fail * (n_bits + d_fail), n_bits + 2 * d_fail) * m < Fraction(I_lb, 1)
        checks += 2

    # And check Parity / m-point summation jumps (n in {256, 384, 521}):
    #   256: old >= 2, new >= 6 (d=5 fails!)
    #   384: old >= 3, new >= 7 (d=6 fails!)
    #   521: old >= 3, new >= 8 (d=7 fails!)
    for n_bits, d_fail in [(256, 5), (384, 6), (521, 7)]:
        assert Fraction(n_bits, 1) ** 2 > ((c_sharp * d_fail) ** 2) * n_bits
        checks += 1

    # 5. Exact P-521 Forster / UPP / MAJ o LTF / Muroga integer arithmetic checks:
    #    Split (396, 124), B_pair = 2^272:
    #    2^396 + (2^124 - 1) * 2^272 < 2^397
    assert (1 << 396) + ((1 << 124) - 1) * (1 << 272) < (1 << 397)
    #    (2^61)^2 * 2^397 < 2^520  (since 122 + 397 = 519 < 520!)
    assert (1 << 122) * (1 << 397) < (1 << 520)
    #    With stairConst(2^124) <= 56: (2^55 * 56)^2 * 2^397 < 2^520?
    #    Check: 56^2 = 3136 < 4096 = 2^12; 110 + 12 + 397 = 519 < 520! EXACT!
    assert ((1 << 55) * 56) ** 2 * (1 << 397) < (1 << 520)
    #    Elementary dyadic staircase bound (2*(124+2)*2^53 + 1)^2 * 2^397 < 2^520:
    assert (2 * 126 * (1 << 53) + 1) ** 2 * (1 << 397) < (1 << 520)
    #    Muroga at s = 30 (< 2^53) and s = 31 (= 31 * 2^49 < 2^54 < 2^55):
    muroga_30 = 30 * (math.isqrt(31 ** 31) >> 30)
    assert muroga_30 < (1 << 53)
    muroga_31 = 31 * (math.isqrt(32 ** 32) >> 31)
    assert muroga_31 == 31 * (1 << 49)
    assert muroga_31 < (1 << 54)
    assert muroga_31 < (1 << 55)
    checks += 8

    # 6. Verify results.json size < 500 KB
    res_path = Path(__file__).resolve().parent / "results.json"
    assert res_path.exists()
    assert res_path.stat().st_size < 500 * 1024
    data = json.loads(res_path.read_text())
    assert data["wave"] == "37A"
    assert data["ptf_sharp_and_p521_floors"]["p521_single_key_forster"]["muroga_unrestricted_thrOfThr_s_lb"] == 32
    checks += 3

    print(f"ALL {checks} EXACT ZERO-FLOAT WITNESS CHECKS PASSED 100%!")


if __name__ == "__main__":
    main()
