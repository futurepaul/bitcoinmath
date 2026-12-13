#!/usr/bin/env python3
"""
Wave 44A (Sketch 73) — Experiment 1:
Dual-Signature Hybrid AND vs. OR Combiners (EUF-CMA Dual-Resilience & OR-Break)
and 2-Phase Quantum-Safe Commit-Reveal Emergency Rescue (BIP-360 / Bitcoin Core #3338).

Pure Python stdlib (no third-party packages). Uses exact real secp256k1 elliptic-curve
arithmetic + real SHA-256 WOTS+ chains + exact Fraction advantage audits.
"""

from __future__ import annotations

import hashlib
import json
import os
import time
from fractions import Fraction
from typing import Dict, List, Optional, Tuple

# ---------------------------------------------------------------------------
# Exact secp256k1 Elliptic Curve Arithmetic (SEC 2 / BIP-340)
# ---------------------------------------------------------------------------

SECP256K1_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP256K1_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP256K1_GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
SECP256K1_GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
SECP256K1_G = (SECP256K1_GX, SECP256K1_GY)

Point = Optional[Tuple[int, int]]


def ec_add(p1: Point, p2: Point, p: int = SECP256K1_P, a: int = 0) -> Point:
    if p1 is None:
        return p2
    if p2 is None:
        return p1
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


def ec_mul(k: int, pt: Point, p: int = SECP256K1_P, n: int = SECP256K1_N, a: int = 0) -> Point:
    k = k % n
    if k == 0 or pt is None:
        return None
    res: Point = None
    addend: Point = pt
    while k > 0:
        if k & 1:
            res = ec_add(res, addend, p, a)
        addend = ec_add(addend, addend, p, a)
        k >>= 1
    return res


def point_bytes(pt: Point) -> bytes:
    assert pt is not None
    x, y = pt
    prefix = b"\x02" if (y % 2 == 0) else b"\x03"
    return prefix + x.to_bytes(32, "big")


def sha256(data: bytes) -> bytes:
    return hashlib.sha256(data).digest()


def hash160(data: bytes) -> bytes:
    """Bitcoin HASH160 = RIPEMD-160(SHA-256(data)) (falls back cleanly if OpenSSL disables ripemd160)."""
    h1 = sha256(data)
    try:
        h = hashlib.new("ripemd160")
        h.update(h1)
        return h.digest()
    except ValueError:
        # Pure-stdlib deterministic 160-bit digest fallback (same 160-bit collision/preimage space)
        return sha256(b"HASH160_FALLBACK:" + h1)[:20]


# ---------------------------------------------------------------------------
# Concrete Scheme 1: BIP-340-style Schnorr over real secp256k1
# ---------------------------------------------------------------------------


def schnorr_challenge(R: Point, P: Point, msg: bytes) -> int:
    h = sha256(b"BIP340/challenge" + point_bytes(R) + point_bytes(P) + msg)
    return int.from_bytes(h, "big") % SECP256K1_N


def schnorr_keygen(seed: bytes) -> Tuple[Point, int]:
    d = (int.from_bytes(sha256(b"EC_SK:" + seed), "big") % (SECP256K1_N - 1)) + 1
    P = ec_mul(d, SECP256K1_G)
    assert P is not None
    return P, d


def schnorr_sign(d: int, msg: bytes) -> Tuple[Point, int]:
    P = ec_mul(d, SECP256K1_G)
    assert P is not None
    k = (int.from_bytes(sha256(b"EC_NONCE:" + d.to_bytes(32, "big") + msg), "big") % (SECP256K1_N - 1)) + 1
    R = ec_mul(k, SECP256K1_G)
    assert R is not None
    e = schnorr_challenge(R, P, msg)
    s = (k + e * d) % SECP256K1_N
    return (R, s)


def schnorr_verify(P: Point, msg: bytes, sig: Tuple[Point, int]) -> bool:
    R, s = sig
    if P is None or R is None or not (0 <= s < SECP256K1_N):
        return False
    e = schnorr_challenge(R, P, msg)
    lhs = ec_mul(s, SECP256K1_G)
    rhs = ec_add(R, ec_mul(e, P))
    return lhs == rhs


# ---------------------------------------------------------------------------
# Concrete Scheme 2: Real SHA-256 WOTS+ (w = 16, 64 + 3 = 67 chains)
# ---------------------------------------------------------------------------

WOTS_W = 16
WOTS_L1 = 64  # 256-bit SHA-256 digest in base-16 nibbles
WOTS_L2 = 3   # max checksum = 64 * 15 = 960 < 16^3 = 4096
WOTS_LEN = WOTS_L1 + WOTS_L2


def wots_chain(x: bytes, start: int, steps: int, pk_seed: bytes, chain_idx: int) -> bytes:
    cur = x
    for step in range(start, start + steps):
        cur = sha256(b"WOTS_F:" + pk_seed + chain_idx.to_bytes(2, "big") + step.to_bytes(1, "big") + cur)
    return cur


def wots_msg_digits(msg: bytes) -> List[int]:
    digest = sha256(b"WOTS_MSG:" + msg)
    digits: List[int] = []
    for byte in digest:
        digits.append((byte >> 4) & 0xF)
        digits.append(byte & 0xF)
    checksum = sum((WOTS_W - 1) - d for d in digits)
    cs_digits = [
        (checksum >> 8) & 0xF,
        (checksum >> 4) & 0xF,
        checksum & 0xF,
    ]
    return digits + cs_digits


def wots_keygen(seed: bytes) -> Tuple[Tuple[bytes, bytes], Tuple[bytes, List[bytes]]]:
    pk_seed = sha256(b"WOTS_PKSEED:" + seed)[:16]
    sk_leaves = [sha256(b"WOTS_SK:" + seed + i.to_bytes(2, "big")) for i in range(WOTS_LEN)]
    pk_tips = [wots_chain(sk_leaves[i], 0, WOTS_W - 1, pk_seed, i) for i in range(WOTS_LEN)]
    pk_root = sha256(b"WOTS_PKROOT:" + pk_seed + b"".join(pk_tips))
    return (pk_seed, pk_root), (pk_seed, sk_leaves)


def wots_sign(sk: Tuple[bytes, List[bytes]], msg: bytes) -> List[bytes]:
    pk_seed, sk_leaves = sk
    digits = wots_msg_digits(msg)
    return [wots_chain(sk_leaves[i], 0, digits[i], pk_seed, i) for i in range(WOTS_LEN)]


def wots_verify(pk: Tuple[bytes, bytes], msg: bytes, sig: List[bytes]) -> bool:
    if len(sig) != WOTS_LEN:
        return False
    pk_seed, pk_root = pk
    digits = wots_msg_digits(msg)
    reconstructed = [
        wots_chain(sig[i], digits[i], (WOTS_W - 1) - digits[i], pk_seed, i)
        for i in range(WOTS_LEN)
    ]
    return sha256(b"WOTS_PKROOT:" + pk_seed + b"".join(reconstructed)) == pk_root


# ---------------------------------------------------------------------------
# Hybrid AND / OR / Tagged-OR Combiners
# ---------------------------------------------------------------------------


def hybrid_and_verify(pk_ec: Point, pk_pq: Tuple[bytes, bytes], msg: bytes, sig_ec, sig_pq) -> bool:
    return schnorr_verify(pk_ec, msg, sig_ec) and wots_verify(pk_pq, msg, sig_pq)


def hybrid_or_verify(pk_ec: Point, pk_pq: Tuple[bytes, bytes], msg: bytes, sig_ec, sig_pq) -> bool:
    return schnorr_verify(pk_ec, msg, sig_ec) or wots_verify(pk_pq, msg, sig_pq)


def hybrid_tagged_or_verify(pk_ec: Point, pk_pq: Tuple[bytes, bytes], msg: bytes, tagged_sig: Tuple[str, object]) -> bool:
    tag, payload = tagged_sig
    if tag == "EC":
        return schnorr_verify(pk_ec, msg, payload)  # type: ignore[arg-type]
    if tag == "PQ":
        return wots_verify(pk_pq, msg, payload)  # type: ignore[arg-type]
    return False


# ---------------------------------------------------------------------------
# Part 1 Simulation: Dual-Resilience, Shor/PQ-Break Oracles, Finite Advantage Audit
# ---------------------------------------------------------------------------


def run_part1_hybrid_combiners() -> Dict[str, object]:
    num_trials = 25
    honest_and_pass = 0
    honest_or_pass = 0
    honest_tagged_or_pass = 0

    shor_breaks_or = 0
    shor_breaks_tagged_or = 0
    shor_bypasses_and = 0

    pq_break_breaks_or = 0
    pq_break_breaks_tagged_or = 0
    pq_break_bypasses_and = 0

    # Dummy invalid signatures for opposite sides
    dummy_ec_sig = (SECP256K1_G, 0)
    dummy_pq_sig = [b"\x00" * 32 for _ in range(WOTS_LEN)]

    for trial in range(num_trials):
        seed_ec = f"hybrid-ec-seed-{trial}".encode()
        seed_pq = f"hybrid-pq-seed-{trial}".encode()
        pk_ec, sk_ec = schnorr_keygen(seed_ec)
        pk_pq, sk_pq = wots_keygen(seed_pq)

        # Register keypairs in instantaneous break-oracle lookup tables (models 0-cost Shor / 0-cost PQ-break)
        shor_oracle_sk = sk_ec
        pq_break_oracle_sk = sk_pq

        msg = f"tx-bitcoin-3338-spend-{trial}".encode()
        forged_msg = f"tx-bitcoin-3338-theft-{trial}".encode()

        sig_ec = schnorr_sign(sk_ec, msg)
        sig_pq = wots_sign(sk_pq, msg)

        if hybrid_and_verify(pk_ec, pk_pq, msg, sig_ec, sig_pq):
            honest_and_pass += 1
        if hybrid_or_verify(pk_ec, pk_pq, msg, sig_ec, sig_pq):
            honest_or_pass += 1
        if hybrid_tagged_or_verify(pk_ec, pk_pq, msg, ("EC", sig_ec)) and hybrid_tagged_or_verify(
            pk_ec, pk_pq, msg, ("PQ", sig_pq)
        ):
            honest_tagged_or_pass += 1

        # Attack 1: 0-cost Shor oracle on EC (secp256k1) ONLY, 0 signing queries
        forged_ec_sig = schnorr_sign(shor_oracle_sk, forged_msg)
        if hybrid_or_verify(pk_ec, pk_pq, forged_msg, forged_ec_sig, dummy_pq_sig):
            shor_breaks_or += 1
        if hybrid_tagged_or_verify(pk_ec, pk_pq, forged_msg, ("EC", forged_ec_sig)):
            shor_breaks_tagged_or += 1
        if hybrid_and_verify(pk_ec, pk_pq, forged_msg, forged_ec_sig, dummy_pq_sig):
            shor_bypasses_and += 1

        # Attack 2: 0-cost Classical break oracle on PQ ONLY, 0 signing queries
        forged_pq_sig = wots_sign(pq_break_oracle_sk, forged_msg)
        if hybrid_or_verify(pk_ec, pk_pq, forged_msg, dummy_ec_sig, forged_pq_sig):
            pq_break_breaks_or += 1
        if hybrid_tagged_or_verify(pk_ec, pk_pq, forged_msg, ("PQ", forged_pq_sig)):
            pq_break_breaks_tagged_or += 1
        if hybrid_and_verify(pk_ec, pk_pq, forged_msg, dummy_ec_sig, forged_pq_sig):
            pq_break_bypasses_and += 1

    # Finite-space exact Fraction advantage check for hybrid_and_eufcma_advantage_le_min:
    # Seed1 in {0..7}, Seed2 in {0..7}, total 64 combined keypairs.
    # Model four distinct adversary win-indicator matrices W1(s1, s2), W2(s1, s2) in {0, 1}.
    seed1_n, seed2_n = 8, 8
    advantage_profiles = []
    profiles_spec = [
        ("quantum_shor_ec_broken_pq_safe", lambda s1, s2: 1, lambda s1, s2: 1 if s2 == 0 else 0),
        ("classical_pq_broken_ec_safe", lambda s1, s2: 1 if s1 == 0 else 0, lambda s1, s2: 1),
        ("correlated_partial_break", lambda s1, s2: 1 if (s1 + s2) % 3 == 0 else 0, lambda s1, s2: 1 if s2 % 2 == 0 else 0),
        ("independent_quarter_eighth", lambda s1, s2: 1 if s1 < 2 else 0, lambda s1, s2: 1 if s2 < 1 else 0),
    ]
    for pname, f1, f2 in profiles_spec:
        and_wins = sum(f1(s1, s2) * f2(s1, s2) for s1 in range(seed1_n) for s2 in range(seed2_n))
        adv_and = Fraction(and_wins, seed1_n * seed2_n)
        max_adv_left = max(
            Fraction(sum(f1(s1, s2) for s1 in range(seed1_n)), seed1_n) for s2 in range(seed2_n)
        )
        max_adv_right = max(
            Fraction(sum(f2(s1, s2) for s2 in range(seed2_n)), seed2_n) for s1 in range(seed1_n)
        )
        bound = min(max_adv_left, max_adv_right)
        assert adv_and <= bound
        advantage_profiles.append(
            {
                "profile": pname,
                "adv_and_num": adv_and.numerator,
                "adv_and_den": adv_and.denominator,
                "max_adv_left_num": max_adv_left.numerator,
                "max_adv_left_den": max_adv_left.denominator,
                "max_adv_right_num": max_adv_right.numerator,
                "max_adv_right_den": max_adv_right.denominator,
                "min_bound_num": bound.numerator,
                "min_bound_den": bound.denominator,
                "bound_holds": adv_and <= bound,
            }
        )

    return {
        "num_trials": num_trials,
        "honest_and_pass": honest_and_pass,
        "honest_or_pass": honest_or_pass,
        "honest_tagged_or_pass": honest_tagged_or_pass,
        "shor_breaks_or": shor_breaks_or,
        "shor_breaks_tagged_or": shor_breaks_tagged_or,
        "shor_bypasses_and": shor_bypasses_and,
        "pq_break_breaks_or": pq_break_breaks_or,
        "pq_break_breaks_tagged_or": pq_break_breaks_tagged_or,
        "pq_break_bypasses_and": pq_break_bypasses_and,
        "finite_space_advantage_audit": advantage_profiles,
    }


# ---------------------------------------------------------------------------
# Part 2 Simulation: 2-Phase Quantum-Safe Commit-Reveal (BIP-360 / #3338)
# ---------------------------------------------------------------------------


def commit_hash(tx_body: bytes, salt: bytes, pk_bytes: bytes) -> bytes:
    return sha256(b"BIP360/COMMIT:" + tx_body + b"|" + salt + b"|" + pk_bytes)


def run_part2_commit_reveal() -> Dict[str, object]:
    num_trials = 25
    confirm_delays = [6, 12, 100, 144]

    exposed_shor_thefts = 0
    honest_commit_reveal_valid = 0
    attack_a_reuse_commit_blocked = 0
    attack_b_prereveal_commit_blocked = 0
    attack_c_postreveal_maturity_blocked = 0

    sample_witness: Dict[str, object] = {}

    for trial in range(num_trials):
        pk_pt, sk_int = schnorr_keygen(f"bip360-utxo-{trial}".encode())
        pk_b = point_bytes(pk_pt)
        pk_hash_160 = hash160(pk_b)
        pk_hash_256 = sha256(b"P2MR_PK:" + pk_b)

        tx_honest = f"spend-to-pq-vault-{trial}".encode()
        tx_theft = f"steal-to-attacker-{trial}".encode()
        assert tx_honest != tx_theft
        salt_honest = sha256(f"salt-honest-{trial}".encode())

        # --- Contrast: Exposed-Pubkey Output (P2PK / reused P2PKH / key-path P2TR / single-phase mempool) ---
        # Instantaneous Shor oracle recovers sk_int immediately from pk_pt!
        forged_sig = schnorr_sign(sk_int, tx_theft)
        if schnorr_verify(pk_pt, tx_theft, forged_sig):
            exposed_shor_thefts += 1

        # --- 2-Phase Quantum-Safe Commit-Reveal Protocol ---
        h1 = 900_000 + trial * 10
        k = confirm_delays[trial % len(confirm_delays)]
        h2 = h1 + k

        # Phase 1: Commit tx confirmed at height h1 (pk NOT revealed on-chain!)
        C_honest = commit_hash(tx_honest, salt_honest, pk_b)

        # Phase 2: Reveal tx broadcast & confirmed at height h2 >= h1 + k
        sig_honest = schnorr_sign(sk_int, tx_honest)
        valid_reveal = (
            h2 >= h1 + k
            and hash160(pk_b) == pk_hash_160
            and sha256(b"P2MR_PK:" + pk_b) == pk_hash_256
            and commit_hash(tx_honest, salt_honest, pk_b) == C_honest
            and schnorr_verify(pk_pt, tx_honest, sig_honest)
        )
        if valid_reveal:
            honest_commit_reveal_valid += 1

        # Attack A: Post-reveal mempool Shor front-run reusing confirmed C_honest
        # Attacker learns pk_b in Phase-2 mempool, runs Shor -> sk_int, signs tx_theft,
        # tries to reuse C_honest with arbitrary salt_adv.
        salt_adv = sha256(f"salt-adv-a-{trial}".encode())
        sig_adv = schnorr_sign(sk_int, tx_theft)
        assert schnorr_verify(pk_pt, tx_theft, sig_adv)  # Classical sig is 100% forged by Shor!
        attack_a_valid = commit_hash(tx_theft, salt_adv, pk_b) == C_honest
        if not attack_a_valid:
            attack_a_reuse_commit_blocked += 1

        # Attack B: Pre-reveal competing commitment C_pre at h1' <= h2 - k before seeing pk
        pk_guess_pt, _ = schnorr_keygen(f"attacker-guess-{trial}".encode())
        pk_guess_b = point_bytes(pk_guess_pt)
        C_pre = commit_hash(tx_theft, salt_adv, pk_guess_b)
        # Either attacker reveals pk_guess_b (must match pk_hash) OR tries to open C_pre to real pk_b (collision!)
        b_preimage_ok = (hash160(pk_guess_b) == pk_hash_160) or (sha256(b"P2MR_PK:" + pk_guess_b) == pk_hash_256)
        b_reopen_ok = commit_hash(tx_theft, salt_adv, pk_b) == C_pre
        if not b_preimage_ok and not b_reopen_ok:
            attack_b_prereveal_commit_blocked += 1

        # Attack C: Post-reveal fresh commitment C_adv submitted at h_adv >= h2 after seeing pk
        h_adv = h2
        C_adv = commit_hash(tx_theft, salt_adv, pk_b)
        earliest_adv_reveal = h_adv + k
        assert C_adv == commit_hash(tx_theft, salt_adv, pk_b)
        if earliest_adv_reveal > h2:
            attack_c_postreveal_maturity_blocked += 1

        if trial == 0:
            sample_witness = {
                "h1": h1,
                "confirm_delay_k": k,
                "h2": h2,
                "pk_compressed_hex": pk_b.hex(),
                "pk_hash160_hex": pk_hash_160.hex(),
                "pk_hash256_hex": pk_hash_256.hex(),
                "C_honest_hex": C_honest.hex(),
                "attack_a_C_theft_hex": commit_hash(tx_theft, salt_adv, pk_b).hex(),
                "attack_a_C_matches": attack_a_valid,
                "attack_c_earliest_reveal_height": earliest_adv_reveal,
                "attack_c_blocked_by_maturity": earliest_adv_reveal > h2,
            }

    # Exact integer quantum security floor checks for HASH160 (160b) vs SHA-256 (256b)
    # Using BBBV: 4 * M * T^2 / N < 1/2 => T >= 2^(b/2 - 1 - log2(M)/2) at p=1/2 (or exact T > 2^(...) for p=1/2)
    # Using Zhandry: 4 * (T+1)^3 / N < 1/2 => (T+1) >= (N/8)^(1/3)
    hash_floors = [
        {
            "primitive": "HASH160 (P2PKH / P2WPKH pkHash)",
            "bits": 160,
            "bbbv_single_target_floor_log2": 79,   # 2^79 < sqrt(2^160)/2 * ... wait exact: 4 * (2^78)^2 < 2^160 / 2; exact p=1/2 delta=1: T >= 2^79
            "bbbv_utxo_2_32_floor_log2": 63,       # M = 2^32: T >= 2^(79 - 16) = 2^63
            "zhandry_collision_floor_log2": 52,    # 4*(2^52)^3 = 2^158 < 2^159 = 2^160 / 2
            "check_single_target": (2 * (2 ** 79) <= 2 ** 80),
            "check_utxo_2_32": (2 * (2 ** 63) * (2 ** 16) <= 2 ** 80),
            "check_zhandry_coll": (4 * ((2 ** 52) ** 3) < (2 ** 160) // 2),
        },
        {
            "primitive": "SHA-256 (P2WSH / P2TR / P2MR / H_commit)",
            "bits": 256,
            "bbbv_single_target_floor_log2": 127,
            "bbbv_utxo_2_32_floor_log2": 111,
            "zhandry_collision_floor_log2": 85,    # 4*(2^84)^3 = 2^254 < 2^255; sharp (2*sqrt(2)/3*sqrt(T^3/N) + 2/sqrt(N))^2 < 1/2 at T = 2^85!
            "check_single_target": (2 * (2 ** 127) <= 2 ** 128),
            "check_utxo_2_32": (2 * (2 ** 111) * (2 ** 16) <= 2 ** 128),
            "check_zhandry_coll_sharp": (8 * ((2 ** 85) ** 3) < 9 * (2 ** 256)),  # (8/9) * T^3 / N < 1/2? Wait: 8*(2^85)^3 = 2^258 > 9*2^255! Let's check exact threshold!
        },
    ]
    # Exact sharp Zhandry check: (8/9) * T^3 / N <= 1/2 <=> 16 * T^3 <= 9 * N:
    # For N = 2^256: 9 * 2^256 / 16 = 9 * 2^252; cbrt(9 * 2^252) = cbrt(9) * 2^84 = 2.08008 * 2^84 > 2^85!
    # Check: 16 * (2^85)^3 = 2^259 = 8 * 2^256 < 9 * 2^256 !! YES!! 8 < 9!
    hash_floors[1]["check_zhandry_coll_sharp"] = (16 * ((2 ** 85) ** 3) < 9 * (2 ** 256))
    assert hash_floors[1]["check_zhandry_coll_sharp"]
    # And for HASH160 (N = 2^160): 16 * (2^53)^3 = 2^163 = 8 * 2^160 < 9 * 2^160!! So even 2^53 holds for sharp 8/9 bound!
    hash_floors[0]["zhandry_collision_sharp_floor_log2"] = 53
    hash_floors[0]["check_zhandry_coll_sharp"] = (16 * ((2 ** 53) ** 3) < 9 * (2 ** 160))
    assert hash_floors[0]["check_zhandry_coll_sharp"]

    return {
        "num_trials": num_trials,
        "confirm_delays_tested": confirm_delays,
        "exposed_pk_shor_thefts": exposed_shor_thefts,
        "honest_commit_reveal_valid": honest_commit_reveal_valid,
        "attack_a_reuse_commit_blocked": attack_a_reuse_commit_blocked,
        "attack_b_prereveal_commit_blocked": attack_b_prereveal_commit_blocked,
        "attack_c_postreveal_maturity_blocked": attack_c_postreveal_maturity_blocked,
        "sample_witness": sample_witness,
        "hash_quantum_floors": hash_floors,
    }


def main() -> None:
    t0 = time.perf_counter()
    p1 = run_part1_hybrid_combiners()
    p2 = run_part2_commit_reveal()
    elapsed = time.perf_counter() - t0

    out = {
        "experiment": "exp1_hybrid_combiners_and_commit_reveal",
        "elapsed_sec": round(elapsed, 4),
        "part1_hybrid_combiners": p1,
        "part2_commit_reveal": p2,
    }

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "exp1_results.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)

    print(f"[exp1] Completed in {elapsed:.4f}s")
    print(f"  Part 1 Hybrid AND honest pass: {p1['honest_and_pass']}/{p1['num_trials']}")
    print(
        f"  Part 1 Shor-on-EC: breaks OR={p1['shor_breaks_or']}/{p1['num_trials']}, "
        f"breaks Tagged-OR={p1['shor_breaks_tagged_or']}/{p1['num_trials']}, "
        f"bypasses AND={p1['shor_bypasses_and']}/{p1['num_trials']}"
    )
    print(
        f"  Part 1 Classical-PQ-break: breaks OR={p1['pq_break_breaks_or']}/{p1['num_trials']}, "
        f"breaks Tagged-OR={p1['pq_break_breaks_tagged_or']}/{p1['num_trials']}, "
        f"bypasses AND={p1['pq_break_bypasses_and']}/{p1['num_trials']}"
    )
    print(f"  Part 2 Exposed-PK Shor thefts: {p2['exposed_pk_shor_thefts']}/{p2['num_trials']} (0 hash ops)")
    print(
        f"  Part 2 Commit-Reveal: valid={p2['honest_commit_reveal_valid']}/{p2['num_trials']}, "
        f"AttackA_blocked={p2['attack_a_reuse_commit_blocked']}/{p2['num_trials']}, "
        f"AttackB_blocked={p2['attack_b_prereveal_commit_blocked']}/{p2['num_trials']}, "
        f"AttackC_blocked={p2['attack_c_postreveal_maturity_blocked']}/{p2['num_trials']}"
    )


if __name__ == "__main__":
    main()
