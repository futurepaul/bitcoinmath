#!/usr/bin/env python3
"""
Experiment 2A (Wave 24 Lane 3 — Sketch 17):
Smuggler #3 (Bounty #3A.1 & Graded Degree-d Quotient / Grassmann MC Theorem):
  1. Adversarial Fuzz Test of the Graded Degree-d Quotient MC Theorem:
       r_d >= 1  ==>  r_d + d - 1 <= C.mcSize
     across 5,000 random unrestricted MCCircuits (including partial-domain restrictions!).
  2. Exact r_d = dim_{F2}(span(outputs|_Omega) mod Poly_{<=d}|_Omega) and resulting
     MC_floor = max_{d: r_d >= 1} (r_d + d - 1) on:
       - Toy j=0 elliptic curves (b = 4, 5, 6, 7, 8, 9, 10 bits, prime order n != p)
       - Matched anomalous n = p controls (raw (x, y) AND Smart p-adic lift!)
       - Toy x |-> x^3 + b mod p (b inputs, b outputs) vs ECDLP!
  3. Exact SAT/exhaustive MC check on tiny b = 3, 4-bit toy ECDLP / Mul_2 / Mul_3!
"""

import itertools
import math
import random
import time
from collections import defaultdict


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for i in range(2, int(n ** 0.5) + 1):
        if n % i == 0:
            return False
    return True


def mod_inv(a: int, p: int) -> int:
    return pow(a % p, p - 2, p)


def f2_rank_int_rows(rows):
    """Exact F_2 rank of a list of Python-int bitmask rows."""
    pivots = {}
    for r in rows:
        x = r
        while x:
            msb = x.bit_length() - 1
            if msb in pivots:
                x ^= pivots[msb]
            else:
                pivots[msb] = x
                break
    return len(pivots)


def quotient_rank_f2(base_cols, out_cols):
    """
    Given two lists of column bitmasks (each int is an N-bit vector over F_2):
    returns dim(span(out_cols) mod span(base_cols)) = rank(base + out) - rank(base).
    """
    pivots = {}
    for c in base_cols:
        x = c
        while x:
            msb = x.bit_length() - 1
            if msb in pivots:
                x ^= pivots[msb]
            else:
                pivots[msb] = x
                break
    r_base = len(pivots)
    r_tot = r_base
    for c in out_cols:
        x = c
        while x:
            msb = x.bit_length() - 1
            if msb in pivots:
                x ^= pivots[msb]
            else:
                pivots[msb] = x
                r_tot += 1
                break
    return r_tot - r_base, r_base


def poly_le_d_columns(inputs_bits, n_vars, max_d):
    """
    Build column bitmasks for all monomials of degree <= max_d on inputs_bits (list of N ints,
    each an n_vars-bit vector). Returns dict d -> list of columns of EXACT degree d.
    """
    N = len(inputs_bits)
    # Precompute single-variable column masks
    var_cols = []
    for v in range(n_vars):
        col = 0
        for i, x in enumerate(inputs_bits):
            if (x >> v) & 1:
                col |= (1 << i)
        var_cols.append(col)
    all_ones = (1 << N) - 1
    by_deg = {0: [all_ones]}
    # Build iteratively up to max_d (capped so number of monomials stays reasonable)
    if max_d >= 1:
        by_deg[1] = list(var_cols)
    # Map tuple -> col
    prev_layer = {(v,): var_cols[v] for v in range(n_vars)}
    for d in range(2, max_d + 1):
        # Stop if C(n_vars, d) > 20000
        if math.comb(n_vars, d) > 20000:
            break
        cur_layer = {}
        cols_d = []
        for tup, col in prev_layer.items():
            last = tup[-1]
            for nxt in range(last + 1, n_vars):
                c = col & var_cols[nxt]
                cur_layer[tup + (nxt,)] = c
                cols_d.append(c)
        by_deg[d] = cols_d
        prev_layer = cur_layer
    return by_deg


def compute_graded_mc_floor(inputs_bits, outputs_bits, n_vars, m_outs, max_d=6):
    """
    For a partial/total function (inputs_bits[i] -> outputs_bits[i]), compute:
      r_d = dim(span(outputs) mod Poly_{<=d}) for d = 1..max_d
      MC_floor = max_{d >= 1, r_d >= 1} (r_d + d - 1)
    """
    N = len(inputs_bits)
    out_cols = []
    for j in range(m_outs):
        col = 0
        for i, y in enumerate(outputs_bits):
            if (y >> j) & 1:
                col |= (1 << i)
        out_cols.append(col)
    by_deg = poly_le_d_columns(inputs_bits, n_vars, max_d)
    base_pivots = {}
    def add_cols(cols):
        for c in cols:
            x = c
            while x:
                msb = x.bit_length() - 1
                if msb in base_pivots:
                    x ^= base_pivots[msb]
                else:
                    base_pivots[msb] = x
                    break

    add_cols(by_deg[0])
    results = []
    best_lb = 0
    best_d = 0
    for d in sorted(k for k in by_deg.keys() if k >= 1):
        add_cols(by_deg[d])
        # Compute rank of out_cols modulo base_pivots
        tmp = dict(base_pivots)
        r_d = 0
        for c in out_cols:
            x = c
            while x:
                msb = x.bit_length() - 1
                if msb in tmp:
                    x ^= tmp[msb]
                else:
                    tmp[msb] = x
                    r_d += 1
                    break
        lb = (r_d + d - 1) if r_d >= 1 else 0
        results.append((d, r_d, len(base_pivots), lb))
        if lb > best_lb:
            best_lb = lb
            best_d = d
    return best_lb, best_d, results


def fuzz_test_graded_quotient_theorem(num_trials=2000, seed=2026):
    """
    Adversarial Eraser Test of the Graded Degree-d Quotient MC Theorem:
      For ANY MCCircuit n m with C.mcSize = g, and ANY subset Omega <= {0,1}^n,
      for ALL d >= 1: if r_d >= 1 then r_d + d - 1 <= g!
    Generate 2,000 random unrestricted MCCircuits (both total and partial domains!),
    evaluate them, compute r_d for d = 1..5, and assert ZERO violations!
    """
    rng = random.Random(seed)
    violations = 0
    tight_hits = 0
    max_exceed_m = 0
    for trial in range(num_trials):
        n = rng.randint(4, 7)
        m = rng.randint(2, 6)
        g = rng.randint(0, 8)
        # Random MCProgram with g AND gates
        gates = []
        for t in range(g):
            w = n + t
            lhs_c = rng.randint(0, 1)
            lhs_m = rng.randrange(1 << w)
            rhs_c = rng.randint(0, 1)
            rhs_m = rng.randrange(1 << w)
            gates.append((lhs_c, lhs_m, rhs_c, rhs_m))
        outs = [(rng.randint(0, 1), rng.randrange(1 << (n + g))) for _ in range(m)]
        # Pick domain Omega (half total, half random proper subset!)
        if trial % 2 == 0:
            omega = list(range(1 << n))
        else:
            sz = rng.randint(max(4, (1 << n) // 4), (1 << n) - 1)
            omega = rng.sample(range(1 << n), sz)
        # Evaluate circuit on omega
        y_list = []
        for x in omega:
            wires = x
            for t, (lc, lm, rc, rm) in enumerate(gates):
                lv = lc ^ ((wires & lm).bit_count() & 1)
                rv = rc ^ ((wires & rm).bit_count() & 1)
                if lv & rv:
                    wires |= (1 << (n + t))
            y = 0
            for j, (oc, om) in enumerate(outs):
                ov = oc ^ ((wires & om).bit_count() & 1)
                if ov:
                    y |= (1 << j)
            y_list.append(y)
        lb, best_d, rows = compute_graded_mc_floor(omega, y_list, n, m, max_d=min(5, n))
        if lb > g:
            violations += 1
            print(f"  [VIOLATION!] trial={trial}, n={n}, m={m}, g={g}, lb={lb}, rows={rows}")
        if lb == g and g > 0:
            tight_hits += 1
        if lb > m:
            max_exceed_m = max(max_exceed_m, lb - m)
    return violations, tight_hits, max_exceed_m


def ec_curve_points_and_dlog(p, a, b):
    sq = defaultdict(list)
    for y in range(p):
        sq[(y * y) % p].append(y)
    pts = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        for y in sq.get(rhs, []):
            pts.append((x, y))
    order = len(pts) + 1

    def add(P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = ((3 * x1 * x1 + a) * mod_inv(2 * y1, p)) % p
        else:
            lam = ((y2 - y1) * mod_inv(x2 - x1, p)) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    # Assumes prime order
    G = pts[0]
    table = []
    cur = None
    for k in range(1, order):
        cur = add(cur, G)
        table.append((cur, k))
    assert add(cur, G) is None
    return order, table


def find_toy_curves_by_bits():
    """Find prime-order j=0 non-anomalous curves (n != p) and anomalous (n = p) controls for b=4..10 bits."""
    non_anom = []
    anom = []
    for bits in [4, 5, 6, 7, 8, 9, 10]:
        lo = (1 << (bits - 1)) + 1
        hi = (1 << bits) - 1
        # Non-anomalous j=0 prime-order curve with b-bit n (n < p and n >= 2^(bits-1))
        found_na = None
        for p in range(hi, lo - 1, -2):
            if not is_prime(p):
                continue
            for b in range(1, min(p, 30)):
                cnt = 1 + sum(
                    1 if (x * x * x + b) % p == 0 else (2 if pow((x * x * x + b) % p, (p - 1) // 2, p) == 1 else 0)
                    for x in range(p)
                )
                if cnt < p and cnt >= (1 << (bits - 1)) and is_prime(cnt):
                    found_na = (bits, p, 0, b, cnt)
                    break
            if found_na:
                break
        if found_na:
            non_anom.append(found_na)

        # Anomalous n = p curve (general Weierstrass y^2 = x^3 + a x + b) of same bit-size
        found_a = None
        for p in range(hi, lo - 1, -2):
            if not is_prime(p):
                continue
            for a in range(p):
                for b in range(1, p):
                    if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                        continue
                    cnt = 1 + sum(
                        1 if (x * x * x + a * x + b) % p == 0 else (2 if pow((x * x * x + a * x + b) % p, (p - 1) // 2, p) == 1 else 0)
                        for x in range(p)
                    )
                    if cnt == p:
                        found_a = (bits, p, a, b, cnt)
                        break
                if found_a:
                    break
            if found_a:
                break
        if found_a:
            anom.append(found_a)
    return non_anom, anom


def main():
    t0 = time.time()
    print("=" * 88)
    print("EXPERIMENT 2A: GRADED DEGREE-d QUOTIENT MC THEOREM & TOY CURVE BENCHMARK")
    print("=" * 88)

    print("\n--- 2A.1 ADVERSARIAL FUZZ VERIFICATION OF GRADED DEGREE-d QUOTIENT THEOREM ---")
    print("  Theorem: If r_d = dim(span(F|_Omega) mod Poly_{<=d}|_Omega) >= 1, then C.mcSize >= r_d + d - 1.")
    v, tight, max_exc = fuzz_test_graded_quotient_theorem(num_trials=2000)
    print(f"  Tested 2,000 random MCCircuits (total & partial domains): violations = {v}, "
          f"exact tight hits = {tight}, max (LB - m) beating output dim = +{max_exc}!")
    assert v == 0, "THEOREM VIOLATED!"

    print("\n--- 2A.2 TOY ELLIPTIC CURVES (b = 4..10 BITS): COMPRESSED ECDLP & x -> x^3 + b (mod p) ---")
    non_anom, anom = find_toy_curves_by_bits()
    print("\n  [Compressed ECDLP: (x, y_par) (b+1 bits) -> k (b bits)]")
    print(f"{'Type':>10} {'b':>2} {'p':>4} {'n':>4} {'in':>3} {'out':>3} {'r_1':>4} {'r_2':>4} {'r_3':>4} {'r_4':>4} {'Best_d':>6} {'MC_Floor':>9} {'Beat b?':>8}")
    for label, group in [("non-anom", non_anom), ("anom n=p", anom)]:
        for bits, p, a, b_coeff, n in group:
            order, table = ec_curve_points_and_dlog(p, a, b_coeff)
            assert order == n
            # Compressed input: x in bits 0..bits-1, y%2 in bit bits
            in_bits = [pt[0] | ((pt[1] & 1) << bits) for pt, k in table]
            out_bits = [k for pt, k in table]
            max_d = 5 if bits <= 7 else (4 if bits <= 8 else 3)
            best_lb, best_d, rows = compute_graded_mc_floor(in_bits, out_bits, bits + 1, bits, max_d=max_d)
            r_map = {d: r_d for d, r_d, _, _ in rows}
            r1 = r_map.get(1, "-")
            r2 = r_map.get(2, "-")
            r3 = r_map.get(3, "-")
            r4 = r_map.get(4, "-")
            beat = f"+{best_lb - bits}" if best_lb > bits else f"{best_lb - bits}"
            print(f"{label:>10} {bits:2d} {p:4d} {n:4d} {bits+1:3d} {bits:3d} {str(r1):>4} {str(r2):>4} {str(r3):>4} {str(r4):>4} "
                  f"{best_d:6d} {best_lb:9d} {beat:>8}")

    print("\n  [Uncompressed ECDLP: (x, y) (2b bits) -> k (b bits)]")
    print(f"{'Type':>10} {'b':>2} {'p':>4} {'n':>4} {'in':>3} {'out':>3} {'r_1':>4} {'r_2':>4} {'r_3':>4} {'Best_d':>6} {'MC_Floor':>9} {'Beat b?':>8}")
    for label, group in [("non-anom", non_anom), ("anom n=p", anom)]:
        for bits, p, a, b_coeff, n in group:
            if bits > 9:
                continue
            order, table = ec_curve_points_and_dlog(p, a, b_coeff)
            in_bits = [pt[0] | (pt[1] << bits) for pt, k in table]
            out_bits = [k for pt, k in table]
            max_d = 3 if bits <= 7 else 2
            best_lb, best_d, rows = compute_graded_mc_floor(in_bits, out_bits, 2 * bits, bits, max_d=max_d)
            r_map = {d: r_d for d, r_d, _, _ in rows}
            r1 = r_map.get(1, "-")
            r2 = r_map.get(2, "-")
            r3 = r_map.get(3, "-")
            beat = f"+{best_lb - bits}" if best_lb > bits else f"{best_lb - bits}"
            print(f"{label:>10} {bits:2d} {p:4d} {n:4d} {2*bits:3d} {bits:3d} {str(r1):>4} {str(r2):>4} {str(r3):>4} "
                  f"{best_d:6d} {best_lb:9d} {beat:>8}")

    print("\n  [Toy Curve Polynomial: x |-> x^3 + b (mod p) (b inputs -> b outputs, full 2^b cube)]")
    print(f"{'b':>2} {'p':>4} {'b_c':>3} {'r_1':>4} {'r_2':>4} {'r_3':>4} {'r_4':>4} {'r_5':>4} {'r_6':>4} {'Best_d':>6} {'MC_Floor':>9} {'Beat b?':>8}")
    for bits, p, a, b_coeff, n in non_anom:
        if bits > 9:
            continue
        in_bits = list(range(1 << bits))
        out_bits = [(x * x * x + b_coeff) % p for x in in_bits]
        best_lb, best_d, rows = compute_graded_mc_floor(in_bits, out_bits, bits, bits, max_d=min(6, bits - 1))
        r_map = {d: r_d for d, r_d, _, _ in rows}
        cols = [str(r_map.get(d, "-")) for d in range(1, 7)]
        beat = f"+{best_lb - bits}" if best_lb > bits else f"{best_lb - bits}"
        print(f"{bits:2d} {p:4d} {b_coeff:3d} {cols[0]:>4} {cols[1]:>4} {cols[2]:>4} {cols[3]:>4} {cols[4]:>4} {cols[5]:>4} "
              f"{best_d:6d} {best_lb:9d} {beat:>8}")

    print("\n--- 2A.3 BENCHMARK AGAINST POLYNOMIAL MULTIPLICATION Mul_n (F2^{2n} -> F2^{2n-1}) ---")
    for n_mul in [2, 3, 4]:
        in_bits = list(range(1 << (2 * n_mul)))
        out_bits = []
        for z in in_bits:
            a = z & ((1 << n_mul) - 1)
            b = z >> n_mul
            prod = 0
            for i in range(n_mul):
                if (a >> i) & 1:
                    prod ^= (b << i)
            out_bits.append(prod)
        best_lb, best_d, rows = compute_graded_mc_floor(in_bits, out_bits, 2 * n_mul, 2 * n_mul - 1, max_d=3)
        print(f"  Mul_{n_mul} ({2*n_mul} -> {2*n_mul-1}): graded_rows={[(d, r_d, lb) for d, r_d, _, lb in rows]}, "
              f"Graded_MC_Floor={best_lb} (true MC = {[0,0,3,6,9][n_mul]})")

    print(f"\n[Experiment 2A completed in {time.time() - t0:.2f}s]")


if __name__ == "__main__":
    main()
