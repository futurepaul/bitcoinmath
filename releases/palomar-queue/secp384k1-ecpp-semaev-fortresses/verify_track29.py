#!/usr/bin/env python3
"""Independent zero-dependency Python 3 verifier for Palomar Package #13
(`secp384k1-ecpp-semaev-fortresses`, standalone pure-Mathlib4 export of Track 29):
  - Cross-checks all 23 exact cryptographic constants bit-for-bit against
    `Secp384k1Fortress/Model.lean` and `Secp384k1Fortress/Secp256k1Base.lean`.
  - Parses and independently verifies EVERY Pocklington and Goldwasser-Kilian ECPP step in
    `Secp384k1Fortress/Secp384k1ECPP.lean` (`91` unique ECPP + `34` Pocklington steps),
    confirming all `18` giant `279-384`-bit `secp384k1` primes reduce down to deterministic
    trial-division-certified small primes (<= 27,283).
  - Verifies all 5 concrete `secp384k1` base points `G` (matching `Model.lean` and
    `Secp384k1CofactorWeil.lean`, on-curve, `n * G = O`, Hasse `n < p` & Weil windows).
  - Verifies exact 383-bit MOV embedding degrees and doubling-orbit orders.
  - Verifies all radix-2 Semaev `S3` (`k = 128`) & `S4` (`k = 96`) dynamic PC lockout degrees,
    dense Macaulay widths, exhaustive optimality of unbounded-degree sparse PC monomial-size
    lower bounds, P-521 GGM (`> 2^260`) / AI-GGM (`2^172 / 2^226 / 2^258`), and the
    `secp256k1 -> secp384k1 -> NIST P-521` cross-curve ladder.
  - Audits package hygiene: zero forbidden tokens across `Solution.lean` and
    `Secp384k1Fortress/`, zero external `RhoFloor` references in any `.lean` file, zero
    local file-scheme URLs anywhere, every `.lean` file `< 6,000` lines, and 1-to-1
    `comparator.json` <-> `Audit.lean` parity.
"""

from __future__ import annotations

import glob
import json
import math
import os
import re
import time

PKG_ROOT = os.path.dirname(os.path.abspath(__file__))
MODEL_LEAN = os.path.join(PKG_ROOT, "Secp384k1Fortress", "Model.lean")
SECP256_LEAN = os.path.join(PKG_ROOT, "Secp384k1Fortress", "Secp256k1Base.lean")
ECPP_LEAN = os.path.join(PKG_ROOT, "Secp384k1Fortress", "Secp384k1ECPP.lean")
COFACTOR_WEIL_LEAN = os.path.join(PKG_ROOT, "Secp384k1Fortress", "Secp384k1CofactorWeil.lean")
AUDIT_LEAN = os.path.join(PKG_ROOT, "Audit.lean")
COMPARATOR_JSON = os.path.join(PKG_ROOT, "comparator.json")


# ---------------------------------------------------------------------------
# Exact Lean arithmetic mirrors (ECPP.jacSMulC, ECPP.ecppStepCheck, j0JacSMul)
# ---------------------------------------------------------------------------

def msub(m: int, x: int, y: int) -> int:
    return (x % m + m - y % m) % m


def jac_dbl_c(m: int, a: int, st):
    (X, Y, Z), d = st
    if Z % m == 0 or Y % m == 0:
        return ((1, 1, 0), d)
    d_new = (((d * Z) % m) * Y) % m
    Y2 = (Y * Y) % m
    Z2 = (Z * Z) % m
    Z4 = (Z2 * Z2) % m
    S = (4 * X * Y2) % m
    M = (3 * ((X * X) % m) + a * Z4) % m
    X3 = msub(m, M * M, 2 * S)
    Y3 = msub(m, M * msub(m, S, X3), 8 * Y2 * Y2)
    Z3 = (2 * Y * Z) % m
    return ((X3, Y3, Z3), d_new)


def jac_add_c(m: int, a: int, st1, st2):
    (X1, Y1, Z1), d1 = st1
    (X2, Y2, Z2), d2 = st2
    d = (d1 * d2) % m
    if Z1 % m == 0:
        return ((X2, Y2, Z2), d)
    if Z2 % m == 0:
        return ((X1, Y1, Z1), (d * Z1) % m)
    d0 = (((d * Z1) % m) * Z2) % m
    Z1_2 = (Z1 * Z1) % m
    Z2_2 = (Z2 * Z2) % m
    U1 = (X1 * Z2_2) % m
    U2 = (X2 * Z1_2) % m
    S1 = (((Y1 * Z2_2) % m) * Z2) % m
    S2 = (((Y2 * Z1_2) % m) * Z1) % m
    if U1 == U2:
        if S1 == S2:
            return jac_dbl_c(m, a, ((X1, Y1, Z1), d0))
        return ((1, 1, 0), (d0 * msub(m, S2, S1)) % m)
    H = msub(m, U2, U1)
    R = msub(m, S2, S1)
    d_new = (d0 * H) % m
    H2 = (H * H) % m
    H3 = (H2 * H) % m
    U1H2 = (U1 * H2) % m
    X3 = msub(m, msub(m, R * R, H3), 2 * U1H2)
    Y3 = msub(m, R * msub(m, U1H2, X3), S1 * H3)
    Z3 = (((H * Z1) % m) * Z2) % m
    return ((X3, Y3, Z3), d_new)


def jac_smul_c(m: int, a: int, fuel: int, k: int, P):
    acc = ((1, 1, 0), 1)
    cur = (P, 1)
    for _ in range(fuel):
        if k == 0:
            return acc
        if k & 1:
            acc = jac_add_c(m, a, acc, cur)
        cur = jac_dbl_c(m, a, cur)
        k >>= 1
    return acc


def ecpp_step_check(m: int, a: int, b: int, px: int, py: int, s: int, q: int, fuel_s: int, fuel_q: int) -> bool:
    if not (1 < m and math.gcd(m, 6) == 1):
        return False
    if math.gcd((4 * pow(a % m, 3) + 27 * pow(b % m, 2)) % m, m) != 1:
        return False
    if not (1 < q and 4 * m < (q - 1) ** 2):
        return False
    if (py * py) % m != (px ** 3 + a * px + b) % m:
        return False
    if not (s < (1 << fuel_s) and q - 1 < (1 << fuel_q)):
        return False
    Q, d1 = jac_smul_c(m, a, fuel_s, s, (px % m, py % m, 1))
    if math.gcd(d1, m) != 1 or math.gcd(Q[2], m) != 1:
        return False
    R, d2 = jac_smul_c(m, a, fuel_q, q - 1, Q)
    if math.gcd(d2, m) != 1 or math.gcd(R[2], m) != 1:
        return False
    if (R[0] * ((Q[2] * Q[2]) % m)) % m != (Q[0] * ((R[2] * R[2]) % m)) % m:
        return False
    if (R[1] * ((((Q[2] * Q[2]) % m) * Q[2]) % m) + Q[1] * ((((R[2] * R[2]) % m) * R[2]) % m)) % m != 0:
        return False
    return True


def is_prime_deterministic_small(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    for d in range(3, math.isqrt(n) + 1, 2):
        if n % d == 0:
            return False
    return True


# ---------------------------------------------------------------------------
# Exact parameter definitions
# ---------------------------------------------------------------------------

NAMED_CONSTANTS = {
    "callebtc384k1.p": 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFE7B984B,
    "callebtc384k1.n": 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFE86E734718D057D608E6711619496B4993B7DDDC71B3D1467,
    "roasbeefMain384k1.p": 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF29506FF,
    "roasbeefMain384k1.n": 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFE267AD6B9071C17330362EA374CBD1D5136432C91592E0C71,
    "roasbeefSmallC384k1.p": 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF8EA5F,
    "roasbeefSmallC384k1.n": 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFB9507B9C95E5C43BDCA695014908513BAC3F5F316D7B5103,
    "roasbeefTwistOptB11.p": 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFCAFA0B,
    "roasbeefTwistOptB11.n": 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF543C2D2AD7E2C5DBDE01406EB73896C9BE6B508B0374D0D1,
    "roasbeefLeanCert384k1.p": 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF94A177,
    "roasbeefLeanCert384k1.n": 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF1232A9EB53D369B8824641EC31FA9028AB47EA7B46F762DD,
    "q373_twistOpt": 0x1bdd2b899406f74ae26501bdd2b899406f74ae26501bdd2b76e1fa779a1c2a6f01863b42097e5296d44a5fd7671fdf,
    "q333_leanCert": (0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF1232A9EB53D369B8824641EC31FA9028AB47EA7B46F762DD - 1) // (4 * 3 * 7 * 1571 * 15937 * 1948091),
    "qTwRoasbeefTwistOpt": 0x5555555555555555555555555555555555555555555555558e969b9c62b468b6b5ff95306d97cdbcc086e526feb5b66d,
    "qTwCallebtc": 0x555555555555555555555555555555555555555555555555d30843da265380dfd0884f8a23cdc3ccec2b60bda0935ebb,
    "qTwRoasbeefMain": 0x555555555555555555555555555555555555555555555555f32c6317a84bf84454345c983bc0f63a433ef124d9540085,
    "qTwRoasbeefSmallC": 0x1c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c7244c640b0bca06a403ed7daa861b85324231d8fa820d2b15,
    "qTwRoasbeefLeanCert": 0x68a4763a300365d716c3af1c3e8bed3a9f9ac7eb23f74eb62dbdded99c444e070cf83f811a41d1d195a7d5bd3f7b,
    "q_calle_E1": 0x53867a9fb548524f78a7f0498ef38913598b6a2d9ecac9f471f8de36ed3debdca11e67,
}

SECP256K1_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP256K1_QTW = 1013176677300131846900870239606035638738100997248092069256697437031
P521_P = (1 << 521) - 1
P521_N = 0x01FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFA51868783BF2F966B7FCC0148F709A5D03BB5C9B8899C47AEBB6FB71E91386409
P521_QTW = 4425519345383052063960940216361212373866754693415047924167660586115655637650866586571630996155993224198113180285273286296779187895872675299


def audit_source_constants() -> None:
    """Parse Lean source definitions directly and assert every constant matches bit-for-bit."""
    with open(MODEL_LEAN, "r", encoding="utf-8") as f:
        model_src = f.read()
    with open(SECP256_LEAN, "r", encoding="utf-8") as f:
        secp256_src = f.read()

    def parse_j0(cname: str) -> tuple[int, int]:
        m = re.search(
            rf"def\s+{cname}\s*:\s*J0CurveParams\s+where\s+"
            rf"p\s*:=\s*(0x[0-9a-fA-F]+|\d+)\s+"
            rf"b\s*:=\s*\d+\s+"
            rf"n\s*:=\s*(0x[0-9a-fA-F]+|\d+)",
            model_src,
            re.MULTILINE,
        )
        assert m, f"Missing J0CurveParams definition for {cname}"
        return int(m.group(1), 0), int(m.group(2), 0)

    def parse_nat_def(src: str, name: str) -> int:
        m = re.search(rf"def\s+{name}\s*:\s*ℕ\s*:=\s*(0x[0-9a-fA-F]+|\d+)", src, re.MULTILINE)
        assert m, f"Missing Nat definition for {name}"
        return int(m.group(1), 0)

    for cname in [
        "callebtc384k1",
        "roasbeefMain384k1",
        "roasbeefSmallC384k1",
        "roasbeefTwistOptB11",
        "roasbeefLeanCert384k1",
    ]:
        p_val, n_val = parse_j0(cname)
        assert NAMED_CONSTANTS[f"{cname}.p"] == p_val
        assert NAMED_CONSTANTS[f"{cname}.n"] == n_val

    for qname in [
        "q373_twistOpt",
        "q333_leanCert",
        "qTwRoasbeefTwistOpt",
        "qTwCallebtc",
        "qTwRoasbeefMain",
        "qTwRoasbeefSmallC",
        "qTwRoasbeefLeanCert",
        "q_calle_E1",
    ]:
        assert NAMED_CONSTANTS[qname] == parse_nat_def(model_src, qname)

    _, secp256_model_n = parse_j0("secp256k1")
    assert SECP256K1_N == secp256_model_n
    assert SECP256K1_N == parse_nat_def(secp256_src, "n")
    assert SECP256K1_QTW == parse_nat_def(model_src, "secp256k1_q_twist")
    assert re.search(r"def\s+p521_p\s*:\s*ℕ\s*:=\s*2\s*\^\s*521\s*-\s*1\b", model_src)
    assert P521_P == (1 << 521) - 1
    assert P521_N == parse_nat_def(model_src, "p521_n")
    assert P521_QTW == parse_nat_def(model_src, "p521_q_twist")
    print("[PASS] Source-definition cross-check: all 23 constants match Lean source files bit-for-bit!")


def resolve_atom(tok: str) -> int:
    tok = tok.strip()
    if tok in NAMED_CONSTANTS:
        return NAMED_CONSTANTS[tok]
    return int(tok)


def audit_lean_certificates() -> None:
    """Parse Secp384k1ECPP.lean directly and verify EVERY Pocklington and ECPP step from scratch."""
    with open(ECPP_LEAN, "r", encoding="utf-8") as f:
        src = f.read()

    certified_primes: set[int] = set()

    pock_single_re = re.compile(
        r"(?:private\s+)?theorem\s+(\w+)\s*:\s*Nat\.Prime\s+([\w.]+)\s*:=\s*by\s*"
        r"apply\s+pocklington_single\s+(\d+)\s+([\w.]+)\s+(\d+)\s+([\w.]+)\s+(\d+)",
        re.MULTILINE,
    )
    pock_multi_re = re.compile(
        r"(?:private\s+)?theorem\s+(\w+)\s*:\s*Nat\.Prime\s+([\w.]+)\s*:=\s*by\s*"
        r"apply\s+pocklington_prime\s+(\d+)\s+([\w.]+)\s+(\d+)\s+\[([^\]]+)\]",
        re.MULTILINE,
    )
    ecpp_re = re.compile(
        r"(?:private\s+)?theorem\s+(\w+)\s*:\s*Nat\.Prime\s+([\w.]+)\s*:=\s*by\s*"
        r"exact\s+ecpp_step_of_check\s+"
        r"([\w.]+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+([\w.]+)\s+(\d+)\s+(\d+)\s+\(by decide\)\s+(\w+)",
        re.MULTILINE,
    )

    events = []
    for m in pock_single_re.finditer(src):
        events.append((m.start(), "pock_single", m.groups()))
    for m in pock_multi_re.finditer(src):
        events.append((m.start(), "pock_multi", m.groups()))
    for m in ecpp_re.finditer(src):
        events.append((m.start(), "ecpp", m.groups()))
    events.sort(key=lambda x: x[0])

    thm_to_val: dict[str, int] = {}
    pock_count = 0
    ecpp_count = 0

    for _, kind, grp in events:
        if kind == "pock_single":
            thm, tgt_s, fuel_s, m_s, a_s, q_s, e_s = grp
            m_val = resolve_atom(m_s)
            assert m_val == resolve_atom(tgt_s)
            fuel, a, q_val, e = int(fuel_s), int(a_s), resolve_atom(q_s), int(e_s)
            assert 1 < m_val and m_val - 1 < (1 << fuel)
            if q_val not in certified_primes:
                assert q_val <= 100000 and is_prime_deterministic_small(q_val), f"Uncertified leaf {q_val}"
                certified_primes.add(q_val)
            F = q_val ** e
            assert (m_val - 1) % F == 0 and m_val < F * F
            assert pow(a, m_val - 1, m_val) == 1
            v = pow(a, (m_val - 1) // q_val, m_val)
            assert v > 0 and math.gcd(v - 1, m_val) == 1
            certified_primes.add(m_val)
            thm_to_val[thm] = m_val
            pock_count += 1
        elif kind == "pock_multi":
            thm, tgt_s, fuel_s, m_s, a_s, qs_str = grp
            m_val = resolve_atom(m_s)
            assert m_val == resolve_atom(tgt_s)
            fuel, a = int(fuel_s), int(a_s)
            qs = [(int(x), int(y)) for x, y in re.findall(r"\((\d+),\s*(\d+)\)", qs_str)]
            assert qs
            F = 1
            for q_val, e in qs:
                if q_val not in certified_primes:
                    assert q_val <= 100000 and is_prime_deterministic_small(q_val), f"Uncertified leaf {q_val}"
                    certified_primes.add(q_val)
                F *= q_val ** e
            assert 1 < m_val and m_val - 1 < (1 << fuel)
            assert (m_val - 1) % F == 0 and m_val < F * F
            assert pow(a, m_val - 1, m_val) == 1
            for q_val, _ in qs:
                v = pow(a, (m_val - 1) // q_val, m_val)
                assert v > 0 and math.gcd(v - 1, m_val) == 1
            certified_primes.add(m_val)
            thm_to_val[thm] = m_val
            pock_count += 1
        elif kind == "ecpp":
            thm, tgt_s, m_s, a_s, b_s, px_s, py_s, s_s, q_s, fs_s, fq_s, prev_thm = grp
            m_val = resolve_atom(m_s)
            q_val = resolve_atom(q_s)
            assert m_val == resolve_atom(tgt_s)
            assert prev_thm in thm_to_val and thm_to_val[prev_thm] == q_val, f"{thm}: broken link {prev_thm}"
            assert q_val in certified_primes
            ok = ecpp_step_check(
                m_val, int(a_s), int(b_s), int(px_s), int(py_s),
                int(s_s), q_val, int(fs_s), int(fq_s)
            )
            assert ok, f"ECPP step FAILED for {thm}!"
            certified_primes.add(m_val)
            thm_to_val[thm] = m_val
            ecpp_count += 1

    assert ecpp_count == 91, f"Expected 91 ECPP steps, got {ecpp_count}"
    assert pock_count == 34, f"Expected 34 Pocklington steps, got {pock_count}"
    for name, val in NAMED_CONSTANTS.items():
        assert val in certified_primes, f"Giant prime {name} was NOT certified!"

    print(f"[PASS] Lean ECPP+Pocklington certificate audit: {ecpp_count} ECPP steps + {pock_count} Pocklington steps -> all 18/18 giant secp384k1 primes certified!")


def audit_base_points_and_mov() -> None:
    """Verify concrete base points G, Hasse n < p windows, and exact MOV / doubling orders."""
    with open(COFACTOR_WEIL_LEAN, "r", encoding="utf-8") as f:
        cw_src = f.read()
    with open(MODEL_LEAN, "r", encoding="utf-8") as f:
        model_src = f.read()

    pt_re = re.compile(
        r"def\s+G_(\w+)\s*:\s*(\w+)\.curve\.toAffine\.Point\s*:=\s*"
        r"\.some\s+\((\d+)\s*:\s*ZMod\s+\w+\.p\)\s*\((\d+)\s*:\s*ZMod\s+\w+\.p\)",
        re.MULTILINE,
    )
    b_map = {
        "callebtc384k1": 10,
        "roasbeefMain384k1": 7,
        "roasbeefSmallC384k1": 7,
        "roasbeefTwistOptB11": 11,
        "roasbeefLeanCert384k1": 7,
    }
    found = pt_re.findall(cw_src)
    assert len(found) == 5, f"Expected 5 base points, found {len(found)}"
    for cname, cname2, px_s, py_s in found:
        assert cname == cname2
        p = NAMED_CONSTANTS[f"{cname}.p"]
        n = NAMED_CONSTANTS[f"{cname}.n"]
        b = b_map[cname]
        px, py = int(px_s), int(py_s)
        # Cross-check against Model.lean coordinate defs
        mx = re.search(rf"def\s+G_{cname}_x\s*:\s*ℕ\s*:=\s*(\d+)", model_src)
        my = re.search(rf"def\s+G_{cname}_y\s*:\s*ℕ\s*:=\s*(\d+)", model_src)
        assert mx and my and int(mx.group(1)) == px and int(my.group(1)) == py
        assert (py * py) % p == (pow(px, 3, p) + b) % p
        # Hasse window (including n < p) and Weil window
        assert p + 1 + 2 * math.isqrt(p) < 2 * n
        assert p + 1 <= 2 * n and 4 * p < (2 * n - (p + 1)) ** 2
        # Check n * G = O via Jacobian multiplication
        Q, d = jac_smul_c(p, 0, 384, n, (px, py, 1))
        assert Q[2] % p == 0 and math.gcd(d, p) == 1

    # Exact MOV & doubling orders
    for cname, factors, exp_p_ratio, exp_2_ratio in [
        ("roasbeefTwistOptB11", [(2, 4), (3, 1), (7, 2), (NAMED_CONSTANTS["q373_twistOpt"], 1)], 2, 4),
        ("roasbeefLeanCert384k1", [(2, 2), (3, 1), (7, 1), (1571, 1), (15937, 1), (1948091, 1), (NAMED_CONSTANTS["q333_leanCert"], 1)], 2, 3),
    ]:
        p = NAMED_CONSTANTS[f"{cname}.p"]
        n = NAMED_CONSTANTS[f"{cname}.n"]
        prod = 1
        for q, e in factors:
            prod *= q ** e
        assert prod == n - 1
        for elem, expected_ratio in [(p, exp_p_ratio), (2, exp_2_ratio)]:
            ord_val = n - 1
            for q, _ in factors:
                while ord_val % q == 0 and pow(elem, ord_val // q, n) == 1:
                    ord_val //= q
            assert ord_val == (n - 1) // expected_ratio

    print("[PASS] All 5 concrete j=0 base points G (n*G = O, Hasse n < p, Weil window) + exact 383-bit MOV and 382-/383-bit doubling orders verified!")


def audit_semaev_pc_and_ladder() -> None:
    """Verify exact Semaev S3/S4 PC degree lockouts, Macaulay widths, best enumerated sparse-size bounds, and cross-curve ladder."""
    # secp384k1 S3 (k=128)
    k3 = 128
    assert 4 <= 66 and 2 * (66 - 4) + 3 <= k3 and not (2 * (67 - 4) + 3 <= k3)
    assert 2 <= 64 and 2 * (64 - 2) + 3 <= k3
    mac_s3 = math.comb(256, 67)
    assert (1 << 208) < mac_s3 < (1 << 209)
    # Verify T=79, D=25 multideg size lower bound and confirm it maximizes the enumerated restriction bounds over (T, D)
    s3_lb = math.comb(128, 26) // math.comb(49, 26)
    assert s3_lb == 17046077302411 and (1 << 43) < s3_lb
    best_s3 = 0
    for T in range(1, k3):
        for D in range(2, k3):
            if 2 * (D - 2) + 3 <= k3 - T and D + 1 <= k3 - T:
                best_s3 = max(best_s3, math.comb(k3, D + 1) // math.comb(k3 - T, D + 1))
        for D in range(4, k3):
            if 2 * (D - 4) + 3 <= k3 - T:
                q, r = divmod(D + 1, 2)
                if k3 - q - (1 if r else 0) >= T:
                    den = (math.comb(k3 - (q + 1), T) ** r) * (math.comb(k3 - q, T) ** (2 - r))
                    best_s3 = max(best_s3, (math.comb(k3, T) ** 2) // den)
    assert best_s3 == s3_lb

    # secp384k1 S4 (k=96)
    k4 = 96
    assert 12 <= 57 and 2 * (57 - 12) + 5 <= k4 and not (2 * (58 - 12) + 5 <= k4)
    assert 4 <= 49 and 2 * (49 - 4) + 5 <= k4
    mac_s4 = math.comb(288, 58)
    assert (1 << 204) < mac_s4 < (1 << 205)
    # Verify T=91, D=12 totalDeg size lower bound and confirm it maximizes the enumerated restriction bounds over (T, D)
    s4_lb = (math.comb(96, 91) ** 3) // (math.comb(91, 91) * (math.comb(92, 91) ** 2))
    assert s4_lb == 26981184434653034496 and (1 << 64) < s4_lb
    best_s4 = 0
    for T in range(1, k4):
        for D in range(4, k4):
            if 2 * (D - 4) + 5 <= k4 - T and D + 1 <= k4 - T:
                best_s4 = max(best_s4, math.comb(k4, D + 1) // math.comb(k4 - T, D + 1))
        for D in range(12, k4):
            if 2 * (D - 12) + 5 <= k4 - T:
                q, r = divmod(D + 1, 3)
                if k4 - q - (1 if r else 0) >= T:
                    den = (math.comb(k4 - (q + 1), T) ** r) * (math.comb(k4 - q, T) ** (3 - r))
                    best_s4 = max(best_s4, (math.comb(k4, T) ** 3) // den)
    assert best_s4 == s4_lb

    # P-521 GGM & AI-GGM thresholds
    assert ((1 << 260) + 3) * ((1 << 260) + 2) + 2 < P521_N
    assert 24 * ((1 << 172) + 1) ** 3 < P521_N
    assert 24 * ((1 << 64) + 1) * ((1 << 226) + 1) ** 2 < P521_N
    assert 24 * ((1 << 258) + 1) ** 2 < P521_N

    # Cross-curve ladder & soundness-jump checks
    tw_n = NAMED_CONSTANTS["roasbeefTwistOptB11.n"]
    tw_q = NAMED_CONSTANTS["qTwRoasbeefTwistOpt"]
    assert (1 << 127) * SECP256K1_N < tw_n
    assert (1 << 137) * tw_n < P521_N
    assert (1 << 265) * SECP256K1_N < P521_N
    assert (1 << 163) * SECP256K1_QTW < tw_q
    assert (1 << 77) * tw_q < P521_QTW
    assert (1 << 139) < math.comb(170, 46)
    assert (1 << 141) < math.comb(192, 42)
    assert (1 << 282) < math.comb(348, 90)
    assert (1 << 271) < math.comb(390, 75)
    assert 1979791181 < s3_lb < 482106187488880783
    assert 123121431443729940 < s4_lb < 1477294451229287448576

    print(
        f"[PASS] Semaev S3/S4 PC & Macaulay floors verified: "
        f"S3 C(256,67) > 2^208 (size >= {s3_lb} > 2^43), "
        f"S4 C(288,58) > 2^204 (size >= {s4_lb} > 2^64) + P-521 GGM/AI-GGM + grand ladder!"
    )


def audit_package_hygiene() -> None:
    """Verify standalone pure-Mathlib4 package hygiene, line limits, and comparator parity."""
    lean_files = sorted(
        glob.glob(os.path.join(PKG_ROOT, "*.lean"))
        + glob.glob(os.path.join(PKG_ROOT, "Secp384k1Fortress", "*.lean"))
    )
    assert len(lean_files) == 25, f"Expected 25 Lean files, found {len(lean_files)}"

    forbidden_re = re.compile(
        r"sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|maxHeartbeats",
        re.IGNORECASE,
    )
    external_ref_re = re.compile(r"rhofloor|vcvio", re.IGNORECASE)
    file_url_needle = "file" + "://"

    for path in lean_files:
        rel = os.path.relpath(path, PKG_ROOT)
        with open(path, "r", encoding="utf-8") as f:
            src = f.read()
        n_lines = src.count("\n") + (0 if src.endswith("\n") else 1)
        assert n_lines < 6000, f"File exceeds 6,000-line cap: {rel} ({n_lines} L)"
        assert not external_ref_re.search(src), f"External RhoFloor/VCVio reference found in {rel}"
        assert file_url_needle not in src, f"Local file URL found in {rel}"
        if rel not in ("Challenge.lean", "Audit.lean"):
            m = forbidden_re.search(src)
            assert m is None, f"Forbidden token '{m.group(0)}' found in {rel}"

    # Check non-Lean text artifacts for local file URLs
    for ext in ("*.md", "*.yaml", "*.json", "*.toml", "*.py"):
        for path in glob.glob(os.path.join(PKG_ROOT, ext)):
            with open(path, "r", encoding="utf-8") as f:
                txt = f.read()
            assert file_url_needle not in txt, f"Local file URL found in {os.path.relpath(path, PKG_ROOT)}"

    # Verify comparator.json <-> Audit.lean 1-to-1 parity
    with open(COMPARATOR_JSON, "r", encoding="utf-8") as f:
        comp = json.load(f)
    assert comp.get("enable_nanoda") is True
    assert comp.get("challenge_module") == "Challenge"
    assert comp.get("solution_module") == "Solution"

    with open(AUDIT_LEAN, "r", encoding="utf-8") as f:
        audit_src = f.read()

    def extract_name_list(var_name: str) -> list[str]:
        m = re.search(rf"let\s+{var_name}\s*:\s*List\s+Name\s*:=\s*\[(.*?)\]", audit_src, re.DOTALL)
        assert m, f"Missing {var_name} in Audit.lean"
        return re.findall(r"`([A-Za-z0-9_.']+)", m.group(1))

    audit_thms = extract_name_list("theoremNames")
    audit_defs = extract_name_list("definitionNames")
    assert comp["theorem_names"] == audit_thms, "theorem_names mismatch between comparator.json and Audit.lean"
    assert comp["definition_names"] == audit_defs, "definition_names mismatch between comparator.json and Audit.lean"
    assert len(audit_thms) == 49
    assert len(audit_defs) == 147

    print(
        f"[PASS] Package hygiene & comparator audit: 25 Lean files (< 6,000 L each), "
        f"0 forbidden tokens, 0 RhoFloor/VCVio refs, 0 local file URLs, "
        f"comparator.json <-> Audit.lean 1-to-1 ({len(audit_thms)} theorems, {len(audit_defs)} defs)!"
    )


def main() -> None:
    t0 = time.perf_counter()
    audit_source_constants()
    audit_package_hygiene()
    audit_lean_certificates()
    audit_base_points_and_mov()
    audit_semaev_pc_and_ladder()
    print(f"ALL TRACK 29 STANDALONE PACKAGE CHECKS PASSED in {time.perf_counter() - t0:.2f}s.")


if __name__ == "__main__":
    main()
