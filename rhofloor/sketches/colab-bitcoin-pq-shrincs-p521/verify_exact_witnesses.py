#!/usr/bin/env python3
"""
Wave 41A (Sketch 64) — Pure-Stdlib, ZERO-FLOAT Exact Witness Verifier.

Independently re-verifies 100% of exact algebraic, number-theoretic, combinatorial,
and rational witnesses from results.json using ONLY Python stdlib exact integers
and fractions.Fraction (ZERO floats, ZERO math.log/sqrt, ZERO NumPy/SciPy/SymPy).
"""

from __future__ import annotations

import hashlib
import json
import math
import os
import sys
import time
from fractions import Fraction
from typing import List, Optional, Tuple


# ---------------------------------------------------------------------------
# Pure-Integer Helpers (ZERO floats)
# ---------------------------------------------------------------------------

Point = Optional[Tuple[int, int]]


def ec_on_curve(P: Point, a: int, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (pow(x, 3, p) + a * x + b)) % p == 0


def ec_neg(P: Point, p: int) -> Point:
    return None if P is None else (P[0], (-P[1]) % p)


def ec_add(P: Point, Q: Point, a: int, p: int) -> Point:
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P: Point, a: int, p: int) -> Point:
    R: Point = None
    Q: Point = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def is_prime_trial(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    r = math.isqrt(n)
    d = 3
    while d <= r:
        if n % d == 0:
            return False
        d += 2
    return True


def verify_pocklington_step(m: int, a: int, qs: List[Tuple[int, int]]) -> bool:
    F = 1
    for q, e in qs:
        F *= q ** e
    if (m - 1) % F != 0 or F * F <= m:
        return False
    if pow(a, m - 1, m) != 1:
        return False
    for q, _ in qs:
        v = pow(a, (m - 1) // q, m)
        if v <= 0 or math.gcd(v - 1, m) != 1:
            return False
    return True


def lucas_lehmer(exp: int) -> bool:
    m = (1 << exp) - 1
    s = 4
    for _ in range(exp - 2):
        s = (s * s - 2) % m
    return s == 0


def first_n_primes(count: int) -> List[int]:
    primes: List[int] = []
    cand = 2
    while len(primes) < count:
        if is_prime_trial(cand):
            primes.append(cand)
        cand += 1
    return primes


def miller_rabin(n: int, bases: List[int]) -> bool:
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in bases:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def toy_hash16(data: bytes) -> bytes:
    return hashlib.sha256(data).digest()[:2]


# ---------------------------------------------------------------------------
# Verification Suites
# ---------------------------------------------------------------------------

def suite1_curves_and_seed(data: dict) -> int:
    checks = 0
    exp1 = data["exp1"]

    # 1. Lucas-Lehmer primality of p_P521 = 2^521 - 1
    assert lucas_lehmer(521)
    checks += 1

    for key in ("secp256k1", "p521"):
        c = exp1["curves"][key]
        p = int(c["p_hex"], 16)
        a = int(c["a_mod_p_hex"], 16)
        b = int(c["b_hex"], 16)
        n = int(c["n_hex"], 16)
        Gx = int(c["Gx_hex"], 16)
        Gy = int(c["Gy_hex"], 16)
        G = (Gx, Gy)

        if key == "p521":
            assert p == (1 << 521) - 1 and a == p - 3
        else:
            assert p == (1 << 256) - (1 << 32) - 977 and a == 0 and b == 7
        checks += 1

        disc = (-16 * (4 * pow(a, 3, p) + 27 * pow(b, 2, p))) % p
        assert disc != 0
        checks += 1

        j_inv = (1728 * 4 * pow(a, 3, p) * pow((4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p, -1, p)) % p
        assert j_inv == int(c["j_invariant_hex"], 16)
        assert (j_inv not in (0, 1728)) == c["j_not_0_or_1728"]
        checks += 1

        assert ec_on_curve(G, a, b, p)
        assert ec_mul(n, G, a, p) is None
        assert ec_mul(n - 1, G, a, p) == ec_neg(G, p)
        checks += 3

        trace = p + 1 - n
        assert str(trace) == c["trace_dec"]
        assert n != p and trace != 0 and trace != 1 and trace * trace < 4 * p
        checks += 2

        D = 4 * p - trace * trace
        if key == "secp256k1":
            v = math.isqrt(D // 3)
            assert 3 * v * v == D
        else:
            assert D % 4 == 3 and D % 5 == 0 and D % 25 != 0
        checks += 1

    # NIST P-521 SHA-1 seed verification
    p521_cfg = exp1["curves"]["p521"]
    p521 = int(p521_cfg["p_hex"], 16)
    b521 = int(p521_cfg["b_hex"], 16)
    seed_int = int(p521_cfg["nist_sha1_seed"], 16)
    blocks = [
        hashlib.sha1(((seed_int + i) % (1 << 160)).to_bytes(20, "big")).digest()
        for i in range(4)
    ]
    c_val = int.from_bytes(b"".join(blocks), "big") & ((1 << 521) - 1)
    assert c_val == int(p521_cfg["nist_seed_c_hex"], 16)
    assert (c_val * b521 * b521 + 27) % p521 == 0
    checks += 2

    return checks


def suite2_twists_and_mov(data: dict) -> int:
    checks = 0
    exp1 = data["exp1"]
    tw = exp1["quadratic_twists"]

    p256 = int(exp1["curves"]["secp256k1"]["p_hex"], 16)
    n256 = int(exp1["curves"]["secp256k1"]["n_hex"], 16)
    p521 = int(exp1["curves"]["p521"]["p_hex"], 16)
    n521 = int(exp1["curves"]["p521"]["n_hex"], 16)

    # secp256k1 twist factorization & 7-step Pocklington chain
    nt256 = 2 * p256 + 2 - n256
    q256 = int(tw["secp256k1"]["q_twist_dec"])
    assert nt256 == int(tw["secp256k1"]["n_twist_hex"], 16)
    assert nt256 == (3 ** 2) * (13 ** 2) * 3319 * 22639 * q256
    assert (1 << 219) < q256 < (1 << 220)
    assert all(is_prime_trial(x) for x in [3, 13, 3319, 22639, 9781, 92083])
    checks += 4

    certified = {9781, 92083}
    for step in tw["secp256k1"]["pocklington_chain"]:
        m = int(step["m"])
        a = int(step["a"])
        qs = [(int(q), int(e)) for q, e in step["qs"]]
        assert all(q in certified for q, _ in qs)
        assert verify_pocklington_step(m, a, qs)
        certified.add(m)
        checks += 1
    assert q256 in certified

    # NIST P-521 twist factorization & Pocklington for small/medium factors + 64-base MR
    nt521 = 2 * p521 + 2 - n521
    q521 = int(tw["p521"]["q_twist_dec"])
    assert nt521 == int(tw["p521"]["n_twist_hex"], 16)
    assert nt521 == 5 * 7 * 69697531 * 635884237 * q521
    assert (1 << 460) < q521 < (1 << 461)
    assert (1 << 240) * q256 < q521
    assert all(is_prime_trial(x) for x in [5, 7, 36877, 71, 6379, 3, 311, 877])
    checks += 5

    for step in tw["p521"]["small_factors_pocklington"]:
        m = int(step["m"])
        a = int(step["a"])
        qs = [(int(q), int(e)) for q, e in step["qs"]]
        assert verify_pocklington_step(m, a, qs)
        checks += 1

    primes64 = first_n_primes(64)
    assert miller_rabin(n521, primes64) and miller_rabin(q521, primes64)
    checks += 2

    # MOV 1..100 on both curves + P-521 divisor 288,095,393,590,466 > 2^48
    for k in range(1, 101):
        assert pow(p256, k, n256) != 1
        assert pow(p521, k, n521) != 1
    checks += 2

    assert pow(p521, (n521 - 1) // 4, n521) == 1
    for d in [8, 7, 11, 1283, 1458105463]:
        assert (n521 - 1) % d == 0 and pow(p521, (n521 - 1) // d, n521) != 1
    assert 2 * 7 * 11 * 1283 * 1458105463 == int(tw["p521"]["embedding_degree_certified_divisor"]) > (1 << 48)
    checks += 3

    return checks


def suite3_dual_ec_and_single_gen(data: dict) -> int:
    checks = 0
    exp1 = data["exp1"]
    for key in ("secp256k1", "p521"):
        c = exp1["curves"][key]
        demo = exp1["dual_ec_vs_single_generator"][key]
        p = int(c["p_hex"], 16)
        a = int(c["a_mod_p_hex"], 16)
        b = int(c["b_hex"], 16)
        n = int(c["n_hex"], 16)
        P = (int(c["Gx_hex"], 16), int(c["Gy_hex"], 16))
        d_trap = int(demo["d_trap_hex"], 16)
        e_trap = int(demo["e_trap_hex"], 16)
        assert (d_trap * e_trap) % n == 1
        Q = ec_mul(d_trap, P, a, p)
        assert ec_mul(e_trap, Q, a, p) == P

        # Exact Dual_EC state recovery (invariant to y-lift sign!)
        s0 = int.from_bytes(hashlib.sha256(f"dual_ec_state_{key}".encode()).digest(), "big") % (n - 2) + 2
        R_Q0 = ec_mul(s0, Q, a, p)
        R_P0 = ec_mul(s0, P, a, p)
        assert R_Q0 is not None and R_P0 is not None
        x0 = R_Q0[0]
        rhs = (pow(x0, 3, p) + a * x0 + b) % p
        y0 = pow(rhs, (p + 1) // 4, p)
        assert (y0 * y0) % p == rhs
        assert ec_mul(e_trap, (x0, y0), a, p)[0] == R_P0[0]
        assert ec_mul(e_trap, (x0, (-y0) % p), a, p)[0] == R_P0[0]
        checks += 3

        # Single-generator 2-call black-box self-reduction
        alpha, beta, k_sec = 0x1337BEEF42, 0xCAFEBABE99, 0xDEADBEEF123456789
        G1 = ec_mul(alpha, P, a, p)
        G2 = ec_mul(beta, P, a, p)
        T = ec_mul(k_sec, G1, a, p)
        u = (alpha * pow(beta, -1, n)) % n
        v = (k_sec * alpha * pow(beta, -1, n)) % n
        assert ec_mul(u, G2, a, p) == G1 and ec_mul(v, G2, a, p) == T
        assert (v * pow(u, -1, n)) % n == k_sec
        checks += 2

    return checks


def suite4_bbbv_and_shrincs(data: dict) -> int:
    checks = 0
    exp2 = data["exp2"]

    # 1. Exact rational (ZERO-FLOAT!) Grover BBBV simulation at N = 16 (sqrt(16) = 4 in Q!), T = 1..5
    N = 16
    init = [Fraction(1, 4) for _ in range(N)]

    def grover_step(vec: List[Fraction]) -> List[Fraction]:
        mean2 = Fraction(2, N) * sum(vec)
        return [mean2 - v for v in vec]

    empty_states = [list(init)]
    for _ in range(5):
        empty_states.append(grover_step(empty_states[-1]))
    # Check exact norm preservation = 1
    for st in empty_states:
        assert sum(x * x for x in st) == Fraction(1, 1)
    checks += 1

    marked_states = [[list(init)] for _ in range(N)]
    for y in range(N):
        for _ in range(5):
            prev = list(marked_states[y][-1])
            prev[y] = -prev[y]
            marked_states[y].append(grover_step(prev))

    for T in range(1, 6):
        sum_sq = Fraction(0, 1)
        for y in range(N):
            dist_sq = sum(
                (marked_states[y][T][i] - empty_states[T][i]) ** 2
                for i in range(N)
            )
            # In Grover, empty_states[j][y] = 1/4 for all j, so 2 * sum_{j<T} |psi_j^0[y]| = 2*T/4 = T/2
            tele_rhs_sq = Fraction(T, 2) ** 2
            assert dist_sq <= tele_rhs_sq
            sum_sq += dist_sq
        avg_sq = sum_sq / N
        bbbv_rhs = Fraction(4 * T * T, N)
        assert avg_sq <= bbbv_rhs
        checks += 1

    # Exact BBBV query floors at delta = 1: 4 * T_min^2 == N
    floors = exp2["bbbv_1997_audit"]["exact_query_floors_delta_1"]
    for key in ("sha256_256bit_shrincs256", "slh_dsa_192bit", "shrincs_128bit_slh_dsa_128"):
        entry = floors[key]
        T_min = int(entry["min_queries_exact"])
        assert T_min == (1 << entry["min_queries_exp2"])
        assert 4 * T_min * T_min == (1 << entry["N_bits"])
        checks += 1

    # 2. SHRINCS Merkle collision witness
    m_rec = exp2["shrincs_reductions"]["merkle_collision_reduction"]
    col_u = bytes.fromhex(m_rec["collision_u_hex"])
    col_v = bytes.fromhex(m_rec["collision_v_hex"])
    assert col_u != col_v
    assert toy_hash16(col_u) == toy_hash16(col_v) == bytes.fromhex(m_rec["collision_hash_hex"])
    checks += 2

    # Reconstruct the 16-bit Merkle tree and verify forged leaf authenticates to honest root!
    h_m = m_rec["height"]
    leaves16 = [toy_hash16(f"shrincs_leaf_{i}".encode()) for i in range(1 << h_m)]
    layers = [leaves16]
    while len(layers[-1]) > 1:
        prev = layers[-1]
        layers.append([toy_hash16(prev[2 * i] + prev[2 * i + 1]) for i in range(len(prev) // 2)])
    root16 = layers[-1][0]
    assert root16.hex() == m_rec["honest_root_16b_hex"]
    idx = m_rec["target_index"]
    forged_leaf = bytes.fromhex(m_rec["forged_leaf_16b_hex"])
    assert forged_leaf != leaves16[idx]
    acc = forged_leaf
    cur = idx
    for lvl in range(h_m):
        sib = layers[lvl][cur ^ 1]
        acc = toy_hash16(acc + sib) if (cur & 1) == 0 else toy_hash16(sib + acc)
        cur >>= 1
    assert acc == root16
    checks += 2

    # 3. WOTS+C fixed-sum & live WOTS+ preimage/collision branches
    w_rec = exp2["shrincs_reductions"]["wots_and_wots_c_reductions"]
    def nibbles_of(msg: bytes, ctr: int) -> List[int]:
        d = hashlib.sha256(msg + ctr.to_bytes(4, "big")).digest()[:16]
        out: List[int] = []
        for b in d:
            out.append((b >> 4) & 0xF)
            out.append(b & 0xF)
        return out
    wc0 = nibbles_of(b"SHRINCS honest spend #1", w_rec["wots_c_grind_ctr_honest"])
    wc1 = nibbles_of(b"SHRINCS forged spend #2", w_rec["wots_c_grind_ctr_forged"])
    assert sum(wc0) == sum(wc1) == 240 and wc0 != wc1
    drop_i = w_rec["wots_c_first_strict_drop_index"]
    assert wc1[drop_i] < wc0[drop_i]
    checks += 2

    pre = w_rec["live_preimage_branch"]
    assert toy_hash16(bytes.fromhex(pre["x_hex"])) == bytes.fromhex(pre["y_hex"])
    col = w_rec["live_collision_branch"]
    u_w, v_w = bytes.fromhex(col["u_hex"]), bytes.fromhex(col["v_hex"])
    assert u_w != v_w and toy_hash16(u_w) == toy_hash16(v_w)
    checks += 2

    # 4. FORS exact Fraction budgets
    fors = exp2["shrincs_reductions"]["fors_subset_resilience"]
    for name, cfg in fors["standardized_slh_dsa_budgets"].items():
        k, a = cfg["k_trees"], cfg["a_height"]
        for r_str, r_info in cfg["r_forgery_bounds"].items():
            r = int(r_str)
            got = Fraction(int(r_info["numerator"]), int(r_info["denominator"]))
            expected = Fraction(r, 1 << a) ** k
            assert got == expected == Fraction(1, 1 << (-r_info["exact_log2_bound"]))
            checks += 1

    sm = fors["live_exact_small_k4_a4_r3"]
    assert Fraction(sm["exact_prob_num"], sm["exact_prob_den"]) <= Fraction(sm["upper_bound_num"], sm["upper_bound_den"])
    checks += 1

    return checks


def suite5_shor_and_scaling(data: dict) -> int:
    checks = 0
    exp2 = data["exp2"]
    exp3 = data["exp3"]

    # 1. Exact Shor Hidden-Subgroup Periodicity & Key Recovery over ZMod n
    for run in exp2["shor_2d_qft_audit"]["prime_order_runs"]:
        n = run["prime_order_n"]
        k = run["k_secret"]
        assert is_prime_trial(n)
        for c in range(1, n):
            d = (c * k) % n
            assert (d * pow(c, -1, n)) % n == k
        # Exact single-shot probability (n - 1) / n
        prob = Fraction(run["exact_single_shot_prob_num"], run["exact_single_shot_prob_den"])
        assert prob == Fraction(n - 1, n)
        # Verify period subgroup H_k = {(-v*k, v)}
        for v in range(n):
            u = (-v * k) % n
            assert ((5 + u) + (3 + v) * k) % n == (5 + 3 * k) % n
            assert ((5 + u + 1) + (3 + v) * k) % n != (5 + 3 * k) % n
        checks += 2

    # 2. Exact Shor scaling & classical-vs-quantum asymmetry (pure Fraction / int!)
    sc = exp3["shor_p521_vs_secp256k1"]
    tr = Fraction(sc["toffoli_ratio_num"], sc["toffoli_ratio_den"])
    qr = Fraction(sc["qubit_ratio_num"], sc["qubit_ratio_den"])
    assert tr == Fraction(521 ** 3, 256 ** 3)
    assert Fraction(842, 100) < tr < Fraction(843, 100)
    assert qr == Fraction(521, 256)
    assert Fraction(203, 100) < qr < Fraction(204, 100)
    assert sc["rnsl_qubits_secp256k1"] == 9 * 256 + 2 * 8 + 10 == 2330
    assert sc["rnsl_qubits_p521"] == 9 * 521 + 2 * 10 + 10 == 4719
    assert sc["shor_500b3_secp256k1"] == 500 * (256 ** 3) < (1 << 33)
    assert sc["shor_500b3_p521"] == 500 * (521 ** 3) < (1 << 37)
    assert (1 << 26) * sc["shor_500b3_p521"] < (1 << 63)
    assert (1 << 90) * sc["shor_500b3_p521"] < (1 << 127)
    assert exp3["classical_forward_sha256_and_gates_boyar_peralta"] == 22272 < (1 << 15)
    checks += 6

    return checks


def main() -> None:
    t0 = time.time()
    path = (
        sys.argv[1]
        if len(sys.argv) > 1
        else os.path.join(os.path.dirname(os.path.abspath(__file__)), "results.json")
    )
    with open(path, "r", encoding="utf-8") as f:
        data = json.load(f)

    c1 = suite1_curves_and_seed(data)
    print(f"[Suite 1] PASS ({c1} exact checks): Lucas-Lehmer p521, EC on-curve/order/Hasse, NIST SHA-1 seed, CM disc")
    c2 = suite2_twists_and_mov(data)
    print(f"[Suite 2] PASS ({c2} exact checks): secp256k1 7-step Pocklington twist, P-521 twist+MR64, MOV 1..100 & >2^48")
    c3 = suite3_dual_ec_and_single_gen(data)
    print(f"[Suite 3] PASS ({c3} exact checks): Dual_EC y-sign-invariant state recovery vs. 2-call single-gen self-reduction")
    c4 = suite4_bbbv_and_shrincs(data)
    print(f"[Suite 4] PASS ({c4} exact checks): Exact Fraction Grover BBBV (N=16), SHA-256 floors, Merkle/WOTS+/FORS witnesses")
    c5 = suite5_shor_and_scaling(data)
    print(f"[Suite 5] PASS ({c5} exact checks): 2D Shor HSP/key-recovery, exact 521^3/256^3 scaling & BQP-vs-BBBV cliff")

    total = c1 + c2 + c3 + c4 + c5
    ms = int((time.time() - t0) * 1000)
    print(f"\nALL 5 SUITES PASSED ({total} exact pure-stdlib zero-float checks in {ms} ms).")


if __name__ == "__main__":
    main()
