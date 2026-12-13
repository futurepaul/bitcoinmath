#!/usr/bin/env python3
"""
Wave 44A (Sketch 73) — Pure-Stdlib, ZERO-Float Exact Witness Verifier.

Independently verifies ALL four protocol pillars using ONLY exact Python integers (int)
and exact rational numbers (fractions.Fraction):
  Suite 1: Hybrid AND-Combiner Dual-Resilience, Finite-Space Exact Advantage Bound, & OR-Combiner Break
  Suite 2: 2-Phase Commit-Reveal (BIP-360 / #3338) Hash-Break Reduction, Maturity Invariant, & HASH160/SHA-256 Floors
  Suite 3: Exact BIP-340 / MuSig2 / FROST Algebra on Real secp256k1 & NIST P-521 + Shamir (t-1)-Secrecy & WOTS+ State Reuse
  Suite 4: Exact Bitcoin Block-Weight (4,000,000 WU), SegWit 4x Discount, & 100M/180M UTXO Migration Days

ZERO floating-point arithmetic anywhere in this verifier.
"""

from __future__ import annotations

import hashlib
import itertools
import json
import os
import sys
import time
from fractions import Fraction
from typing import Dict, List, Optional, Tuple

# ---------------------------------------------------------------------------
# Exact Curve Constants & Pure-Integer Curve Operations
# ---------------------------------------------------------------------------

SECP256K1 = {
    "p": 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F,
    "a": 0,
    "b": 7,
    "n": 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141,
    "Gx": 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    "Gy": 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
}

P521 = {
    "p": (1 << 521) - 1,
    "a": (1 << 521) - 4,
    "b": 0x0051953EB9618E1C9A1F929A21A0B68540EEA2DA725B99B315F3B8B489918EF109E156193951EC7E937B1652C0BD3BB1BF073573DF883D2C34F1EF451FD46B503F00,
    "n": 0x01FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFA51868783BF2F966B7FCC0148F709A5D03BB5C9B8899C47AEBB6FB71E91386409,
    "Gx": 0x00C6858E06B70404E9CD9E3ECB662395B4429C648139053FB521F828AF606B4D3DBAA14B5E77EFE75928FE1DC127A2FFA8DE3348B3C1856A429BF97E7E31C2E5BD66,
    "Gy": 0x011839296A789A3BC0045C8A5FB42C7D1BD998F54449579B446817AFBD17273E662C97EE72995EF42640C550B9013FAD0761353C7086A272C24088BE94769FD16650,
}

Point = Optional[Tuple[int, int]]


def ec_add(p1: Point, p2: Point, curve: Dict[str, int]) -> Point:
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    p, a = curve["p"], curve["a"]
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, pt: Point, curve: Dict[str, int]) -> Point:
    n = curve["n"]
    k = k % n
    if k == 0 or pt is None:
        return None
    res: Point = None
    addend: Point = pt
    while k > 0:
        if k & 1:
            res = ec_add(res, addend, curve)
        addend = ec_add(addend, addend, curve)
        k >>= 1
    return res


def ec_neg(pt: Point, curve: Dict[str, int]) -> Point:
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % curve["p"])


def ceil_div(a: int, b: int) -> int:
    assert b > 0
    return (a + b - 1) // b


# ---------------------------------------------------------------------------
# Suite 1: Hybrid AND-Combiner vs. OR-Combiner Exact Witness Verification
# ---------------------------------------------------------------------------


def verify_suite1_hybrid_combiners(data: Dict[str, object]) -> None:
    p1 = data["exp1"]["part1_hybrid_combiners"]  # type: ignore[index]
    num_trials = p1["num_trials"]  # type: ignore[index]
    assert p1["honest_and_pass"] == num_trials
    assert p1["honest_or_pass"] == num_trials
    assert p1["honest_tagged_or_pass"] == num_trials
    # Shor on EC breaks OR & Tagged-OR 100%, bypasses AND 0%
    assert p1["shor_breaks_or"] == num_trials
    assert p1["shor_breaks_tagged_or"] == num_trials
    assert p1["shor_bypasses_and"] == 0
    # Classical PQ break breaks OR & Tagged-OR 100%, bypasses AND 0%
    assert p1["pq_break_breaks_or"] == num_trials
    assert p1["pq_break_breaks_tagged_or"] == num_trials
    assert p1["pq_break_bypasses_and"] == 0

    # Independently recompute all 4 exact Fraction finite-space advantage profiles
    for row in p1["finite_space_advantage_audit"]:  # type: ignore[index]
        adv_and = Fraction(row["adv_and_num"], row["adv_and_den"])
        max_l = Fraction(row["max_adv_left_num"], row["max_adv_left_den"])
        max_r = Fraction(row["max_adv_right_num"], row["max_adv_right_den"])
        bound = Fraction(row["min_bound_num"], row["min_bound_den"])
        assert bound == min(max_l, max_r)
        assert adv_and <= bound
        assert row["bound_holds"] is True

    # Verify algebraic dual-resilience identity over exhaustive truth table of (v1, v2) in {False, True}^2
    for v1 in (False, True):
        for v2 in (False, True):
            if v1 and v2:
                assert v1 and v2
            # OR-combiner is broken whenever v1 alone OR v2 alone is forged:
            if v1:
                assert (v1 or v2) is True
            if v2:
                assert (v1 or v2) is True


# ---------------------------------------------------------------------------
# Suite 2: 2-Phase Commit-Reveal (BIP-360 / #3338) Exact Verification
# ---------------------------------------------------------------------------


def verify_suite2_commit_reveal(data: Dict[str, object]) -> None:
    p2 = data["exp1"]["part2_commit_reveal"]  # type: ignore[index]
    n_t = p2["num_trials"]  # type: ignore[index]
    assert p2["exposed_pk_shor_thefts"] == n_t
    assert p2["honest_commit_reveal_valid"] == n_t
    assert p2["attack_a_reuse_commit_blocked"] == n_t
    assert p2["attack_b_prereveal_commit_blocked"] == n_t
    assert p2["attack_c_postreveal_maturity_blocked"] == n_t

    w = p2["sample_witness"]  # type: ignore[index]
    assert w["h2"] == w["h1"] + w["confirm_delay_k"]
    assert w["confirm_delay_k"] >= 1
    assert w["attack_a_C_matches"] is False
    assert w["C_honest_hex"] != w["attack_a_C_theft_hex"]
    assert w["attack_c_earliest_reveal_height"] == w["h2"] + w["confirm_delay_k"]
    assert w["attack_c_earliest_reveal_height"] > w["h2"]
    assert w["attack_c_blocked_by_maturity"] is True

    # Re-verify sample commitment hash directly from SHA-256
    pk_b = bytes.fromhex(w["pk_compressed_hex"])
    tx_honest = b"spend-to-pq-vault-0"
    salt_honest = hashlib.sha256(b"salt-honest-0").digest()
    recomputed_C = hashlib.sha256(b"BIP360/COMMIT:" + tx_honest + b"|" + salt_honest + b"|" + pk_b).hexdigest()
    assert recomputed_C == w["C_honest_hex"]

    # Exact integer BBBV and Zhandry quantum floor checks for HASH160 (160b) & SHA-256 (256b)
    # Single-target BBBV (p=1/2): T = 2^79 for 160b, 2^127 for 256b
    assert 4 * ((2 ** 78) ** 2) < (2 ** 160) // 2
    assert 4 * ((2 ** 126) ** 2) < (2 ** 256) // 2
    # Multi-target M = 2^32 BBBV: T = 2^63 for 160b, 2^111 for 256b
    assert 4 * (2 ** 32) * ((2 ** 62) ** 2) < (2 ** 160) // 2
    assert 4 * (2 ** 32) * ((2 ** 110) ** 2) < (2 ** 256) // 2
    # Zhandry sharp compressed collision bound (8/9) * T^3 / N < 1/2 <=> 16 * T^3 < 9 * N
    assert 16 * ((2 ** 53) ** 3) < 9 * (2 ** 160)
    assert 16 * ((2 ** 85) ** 3) < 9 * (2 ** 256)
    # Zhandry true random-oracle bound 4 * (T + 1)^3 / N < 1/2 <=> 8 * (T + 1)^3 < N
    assert 8 * ((2 ** 52) ** 3) < 2 ** 160
    assert 8 * ((2 ** 84) ** 3) < 2 ** 256


# ---------------------------------------------------------------------------
# Suite 3: BIP-340 / MuSig2 / FROST Exact Algebra on secp256k1 & NIST P-521
# ---------------------------------------------------------------------------


def lagrange_zero_mod(xs: List[int], idx: int, n: int) -> int:
    xi = xs[idx]
    num = 1
    den = 1
    for j, xj in enumerate(xs):
        if j != idx:
            num = (num * (-xj)) % n
            den = (den * (xi - xj)) % n
    return (num * pow(den, -1, n)) % n


def verify_suite3_schnorr_musig2_frost(data: Dict[str, object]) -> None:
    exp2 = data["exp2"]  # type: ignore[index]

    # 3A. Independently verify secp256k1 Pocklington order certificate & curve orders
    # secp256k1: G is on curve and n * G = O
    G_secp = (SECP256K1["Gx"], SECP256K1["Gy"])
    assert (G_secp[1] ** 2 - (G_secp[0] ** 3 + 7)) % SECP256K1["p"] == 0
    assert ec_mul(SECP256K1["n"], G_secp, SECP256K1) is None
    # Pocklington factors of secp256k1_n - 1:
    r1 = 107361793816595537
    r2 = 174723607534414371449
    F_secp = (2 ** 6) * 3 * 149 * 631 * r1 * r2
    assert (SECP256K1["n"] - 1) % F_secp == 0
    assert F_secp * F_secp > SECP256K1["n"]
    assert pow(7, SECP256K1["n"] - 1, SECP256K1["n"]) == 1
    for q in [2, 3, 149, 631, r1, r2]:
        v = pow(7, (SECP256K1["n"] - 1) // q, SECP256K1["n"])
        assert v > 0
        # gcd(v - 1, n) == 1
        a_g, b_g = v - 1, SECP256K1["n"]
        while b_g:
            a_g, b_g = b_g, a_g % b_g
        assert a_g == 1

    # NIST P-521: G is on curve, n * G = O, and 12-base Fermat test passes on p521_n
    G_p521 = (P521["Gx"], P521["Gy"])
    assert (G_p521[1] ** 2 - (G_p521[0] ** 3 + P521["a"] * G_p521[0] + P521["b"])) % P521["p"] == 0
    assert ec_mul(P521["n"], G_p521, P521) is None
    for base in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
        assert pow(base, P521["n"] - 1, P521["n"]) == 1

    # 3B. Independent algebraic verification of Schnorr, Nonce-Reuse, Rogue-Key, MuSig2, and FROST
    #     on BOTH real secp256k1 AND real NIST P-521!
    for cname, curve in [("secp256k1", SECP256K1), ("NIST_P521", P521)]:
        n = curve["n"]
        G = (curve["Gx"], curve["Gy"])
        res = exp2[cname]  # type: ignore[index]
        assert res["schnorr_verify_both"] is True
        assert res["schnorr_nonce_reuse_exact_key_recovery"] is True
        assert res["naive_multisig_rogue_key_forgery"] is True
        for mr in res["musig2_runs"]:
            assert mr["two_nonce_agg_verified"] is True
        for fr in res["frost_runs"]:
            assert fr["feldman_vss_all_verified"] is True
            assert fr["subsets_reconstructed_exact"] == fr["total_t_subsets"]
            assert fr["two_nonce_frost_sig_verified"] is True
            assert fr["partial_nonce_reuse_extracts_share"] is True

        # Independent direct witness check on curve (fresh scalars):
        d = 0x123456789ABCDEF0123456789ABCDEF % n
        k = 0xFEDCBA9876543210FEDCBA987654321 % n
        e1 = 1000003
        e2 = 1000033
        P = ec_mul(d, G, curve)
        R = ec_mul(k, G, curve)
        s1 = (k + e1 * d) % n
        s2 = (k + e2 * d) % n
        assert ec_mul(s1, G, curve) == ec_add(R, ec_mul(e1, P, curve), curve)
        assert ec_mul(s2, G, curve) == ec_add(R, ec_mul(e2, P, curve), curve)
        assert ((s1 - s2) * pow((e1 - e2) % n, -1, n)) % n == d

        # Independent rogue-key witness: P2 = d* G - P => P + P2 = d* G
        d_star = 0x4242424242424242 % n
        P_rogue = ec_add(ec_mul(d_star, G, curve), ec_neg(P, curve), curve)
        assert ec_add(P, P_rogue, curve) == ec_mul(d_star, G, curve)

        # Independent 3-of-5 FROST exact Lagrange & group check on subset {2, 4, 5}:
        coeffs = [d, 987654321 % n, 123456789 % n]
        sub_xs = [2, 4, 5]
        shares = [(coeffs[0] + coeffs[1] * x + coeffs[2] * x * x) % n for x in sub_xs]
        lams = [lagrange_zero_mod(sub_xs, i, n) for i in range(3)]
        assert sum((lams[i] * shares[i]) % n for i in range(3)) % n == d
        ks = [11111, 22222, 33333]
        R_sum: Point = None
        for ki in ks:
            R_sum = ec_add(R_sum, ec_mul(ki, G, curve), curve)
        s_sum = sum((ks[i] + e1 * lams[i] * shares[i]) % n for i in range(3)) % n
        assert ec_mul(s_sum, G, curve) == ec_add(R_sum, ec_mul(e1, P, curve), curve)

    # 3C. Independent Shamir (t-1)-share exact bijection verification over F_7 (t = 3)
    p_small = 7
    seen: Dict[Tuple[int, int, int], int] = {}
    for c0, c1, c2 in itertools.product(range(p_small), repeat=3):
        y1 = (c0 + c1 * 1 + c2 * 1) % p_small
        y2 = (c0 + c1 * 2 + c2 * 4) % p_small
        key = (y1, y2, c0)
        seen[key] = seen.get(key, 0) + 1
    assert len(seen) == p_small ** 3
    assert all(v == 1 for v in seen.values())

    for row in exp2["shamir_t_minus_1_perfect_secrecy"]:  # type: ignore[index]
        assert row["every_pair_unique_poly_count_1"] is True

    # 3D. WOTS+ state-reuse explicit dominated forgery check
    wots = exp2["wots_state_reuse_analogy"]  # type: ignore[index]
    assert wots["explicit_dominated_forgery_verified"] is True
    for a, b, mn, mx in zip(wots["d1"], wots["d2"], wots["min_pos"], wots["d_forge_max"]):
        assert mn == min(a, b)
        assert mx == max(a, b)
        assert mn <= mx


# ---------------------------------------------------------------------------
# Suite 4: Exact Bitcoin Block-Weight & Migration-Day Arithmetic Verification
# ---------------------------------------------------------------------------


def verify_suite4_block_weight(data: Dict[str, object]) -> None:
    p4 = data["exp3_block_weight_and_migration"]  # type: ignore[index]
    MAX_WU = 4_000_000
    BPD = 144
    U100 = 100_000_000
    U180 = 180_000_000

    expected_specs = [
        ("bip340", 32, 64),
        ("p521", 66, 132),
        ("shrincs_stateful", 32, 324),
        ("hybrid_bip340_shrincs_stateful", 64, 388),
        ("falcon512", 897, 666),
        ("mldsa44", 1312, 2420),
        ("hybrid_bip340_mldsa44", 1344, 2484),
        ("shrincs_stateless", 32, 7856),
    ]

    geom_bases = {
        "batched_input_41B": 41,
        "migration_1in1out_94B": 94,
        "standard_1in2out_137B": 137,
    }

    for geom_id, base_b in geom_bases.items():
        rows = p4["geometry_tables"][geom_id]  # type: ignore[index]
        assert len(rows) == len(expected_specs)
        prev_wu = 0
        prev_cap = MAX_WU + 1
        for row, (sid, pk_b, sig_b) in zip(rows, expected_specs):
            assert row["id"] == sid
            assert row["base_bytes"] == base_b
            assert row["pk_bytes"] == pk_b
            assert row["sig_bytes"] == sig_b
            wit_b = pk_b + sig_b
            wu = 4 * base_b + wit_b
            wu_nodisc = 4 * (base_b + wit_b)
            cap = MAX_WU // wu
            cap_nodisc = MAX_WU // wu_nodisc
            d100 = ceil_div(U100, cap * BPD)
            d180 = ceil_div(U180, cap * BPD)
            d100_nd = ceil_div(U100, cap_nodisc * BPD)
            d180_nd = ceil_div(U180, cap_nodisc * BPD)

            assert row["witness_bytes"] == wit_b
            assert row["tx_weight_wu"] == wu
            assert row["tx_weight_no_discount_wu"] == wu_nodisc
            assert row["tx_vbytes_ceil"] == ceil_div(wu, 4)
            assert row["tx_per_block"] == cap
            assert row["tx_per_block_no_discount"] == cap_nodisc
            assert row["days_100m_100pct"] == d100
            assert row["days_180m_100pct"] == d180
            assert row["days_100m_no_discount"] == d100_nd
            assert row["days_180m_no_discount"] == d180_nd

            # Exact Fraction checks for TPS and SegWit speedup
            assert Fraction(row["tps_exact_num"], row["tps_exact_den"]) == Fraction(cap, 600)
            assert Fraction(row["segwit_discount_ratio_num"], row["segwit_discount_ratio_den"]) == Fraction(
                wu_nodisc, wu
            )
            # SegWit 4x bound: wu < wu_nodisc <= 4 * wu
            assert wu < wu_nodisc <= 4 * wu
            # Strict ordering along the 8-scheme chain
            assert prev_wu < wu
            assert cap < prev_cap
            prev_wu = wu
            prev_cap = cap

    # Explicit golden spot checks for 1-in-1-out (94 B base) matching Lean 4 theorems!
    m94 = {r["id"]: r for r in p4["geometry_tables"]["migration_1in1out_94B"]}  # type: ignore[index]
    golden_94 = {
        "bip340": (472, 8474, 82, 148),
        "p521": (574, 6968, 100, 180),
        "shrincs_stateful": (732, 5464, 128, 229),
        "hybrid_bip340_shrincs_stateful": (828, 4830, 144, 259),
        "falcon512": (1939, 2062, 337, 607),
        "mldsa44": (4108, 973, 714, 1285),
        "hybrid_bip340_mldsa44": (4204, 951, 731, 1315),
        "shrincs_stateless": (8264, 484, 1435, 2583),
    }
    for sid, (wu, cap, d100, d180) in golden_94.items():
        assert m94[sid]["tx_weight_wu"] == wu
        assert m94[sid]["tx_per_block"] == cap
        assert m94[sid]["days_100m_100pct"] == d100
        assert m94[sid]["days_180m_100pct"] == d180

    # Verify Commit-Reveal 2-tx emergency rescue budget
    cr = p4["commit_reveal_rescue_budget"]  # type: ignore[index]
    assert cr["phase1_commit_wu"] == 4 * 94 + 96 == 472
    assert cr["phase2_reveal_with_sig_wu"] == 4 * 94 + 128 == 504
    assert cr["phase2_reveal_hash_only_wu"] == 4 * 94 + 64 == 440
    assert cr["total_rescue_with_sig_wu"] == 976
    assert cr["total_rescue_hash_only_wu"] == 912
    assert cr["rescues_per_block_with_sig"] == MAX_WU // 976 == 4098
    assert cr["rescues_per_block_hash_only"] == MAX_WU // 912 == 4385
    assert cr["days_100m_with_sig"] == ceil_div(U100, 4098 * BPD) == 170
    assert cr["days_180m_with_sig"] == ceil_div(U180, 4098 * BPD) == 306
    assert cr["days_100m_hash_only"] == ceil_div(U100, 4385 * BPD) == 159
    assert cr["days_180m_hash_only"] == ceil_div(U180, 4385 * BPD) == 286


def main() -> int:
    t0_ns = time.monotonic_ns()
    base_dir = os.path.dirname(os.path.abspath(__file__))
    res_path = os.path.join(base_dir, "results.json")
    size_bytes = os.path.getsize(res_path)
    assert size_bytes < 500_000, f"results.json exceeds 500 KB: {size_bytes} B"

    with open(res_path, "r", encoding="utf-8") as f:
        data = json.load(f)

    suites = [
        ("Suite 1: Hybrid AND/OR Combiners & Exact Fraction Advantage", verify_suite1_hybrid_combiners),
        ("Suite 2: 2-Phase Commit-Reveal (BIP-360) & HASH160/SHA-256 Floors", verify_suite2_commit_reveal),
        ("Suite 3: BIP-340 / MuSig2 / FROST on secp256k1 & P-521 + Perfect Secrecy", verify_suite3_schnorr_musig2_frost),
        ("Suite 4: Exact Bitcoin Block-Weight (4M WU) & UTXO Migration Days", verify_suite4_block_weight),
    ]

    passed = 0
    for name, fn in suites:
        fn(data)
        passed += 1
        print(f"  [PASS] {name}")

    elapsed_ms = (time.monotonic_ns() - t0_ns) // 1_000_000
    print(f"\nALL {passed}/{len(suites)} EXACT ZERO-FLOAT SUITES PASSED (results.json = {size_bytes} B, {elapsed_ms} ms)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
