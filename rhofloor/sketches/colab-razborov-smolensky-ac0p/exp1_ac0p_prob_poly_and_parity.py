#!/usr/bin/env python3
"""
Wave 44D / Sketch 76 — Experiment 1 (Pure Stdlib, ZERO Floats):
Exact finite-seed verification of:
  1. Exact MOD_p Fermat lift: (sum y_i)^(p-1) mod p == (sum y_i mod p != 0)
  2. Exact finite-seed OR / AND probabilistic polynomials over ZMod p
  3. Exact central-binomial bound (2k+1)*C(2k,k)^2 <= 4^(2k) & hypercube binomTail floor
     (including honest continuity-correction counterexamples to naive 4*D^2 <= n vs
      100%-passing 16*(2D+1)^2 <= 9*(n+1) and 16*D^2 <= n)
  4. Exact Smolensky two-point monomial-flip & Gaussian-elimination rank check over ZMod 3, ZMod 5
  5. Concrete Parity_n not-in AC^0[p] quantitative milestones matching Lean 4 theorems.
"""

from __future__ import annotations

import itertools
import json
import math
from fractions import Fraction
from pathlib import Path


def binom_tail(n: int, d: int) -> int:
    """Exact sum_{k > n // 2 + d} C(n, k)."""
    lo = n // 2 + d + 1
    return sum(math.comb(n, k) for k in range(lo, n + 1))


def low_deg_count(n: int, b: int) -> int:
    """Exact sum_{k <= b} C(n, k)."""
    return sum(math.comb(n, k) for k in range(0, min(n, b) + 1))


def verify_modp_fermat_lift() -> dict:
    cases = []
    for p in (2, 3, 5, 7):
        for m in range(1, 6):
            total = 1 << m
            errors = 0
            for bits in itertools.product((0, 1), repeat=m):
                s = sum(bits)
                expected = 1 if (s % p != 0) else 0
                poly_val = pow(s % p, p - 1, p) if (s % p != 0) else 0
                if poly_val != expected:
                    errors += 1
            assert errors == 0, f"MOD_{p} Fermat lift failed for m={m}"
            cases.append({"p": p, "m": m, "inputs_checked": total, "errors": errors})
    return {"all_zero_error": True, "cases": cases}


def verify_or_and_prob_poly() -> dict:
    configs = [
        (2, 3, 1),
        (2, 3, 2),
        (2, 3, 3),
        (2, 4, 1),
        (2, 4, 2),
        (3, 3, 1),
        (3, 3, 2),
        (5, 2, 1),
        (5, 2, 2),
    ]
    records = []
    for p, m, ell in configs:
        # Enumerate all vectors r_vec in (ZMod p)^m once; count zeros of inner product per y.
        # Since the ell coordinates are independent, P_r(y) = 1 - prod_{j=1}^ell (1 - (r_j . y)^(p-1))
        # errs iff for ALL j in 1..ell, r_j . y == 0 (mod p).
        # We ALSO directly enumerate all p^(ell*m) seeds when p^(ell*m) <= 1024 to double-check!
        all_r_single = list(itertools.product(range(p), repeat=m))
        single_zero_counts_or = {}
        for y in itertools.product((0, 1), repeat=m):
            z = sum(
                1 for r in all_r_single if sum(r[i] * y[i] for i in range(m)) % p == 0
            )
            single_zero_counts_or[y] = z

        total_seeds = p ** (ell * m)
        expected_nonzero_bad = p ** (ell * (m - 1))

        # Direct exhaustive multi-seed check when total_seeds <= 1024
        direct_checked = False
        or_zero_input_bad = None
        or_max_nonzero_bad = 0
        or_min_nonzero_bad = total_seeds
        and_all_one_bad = None
        and_max_nonallone_bad = 0
        and_min_nonallone_bad = total_seeds

        if total_seeds <= 1024:
            direct_checked = True
            all_multi_seeds = list(itertools.product(all_r_single, repeat=ell))
            assert len(all_multi_seeds) == total_seeds
            for y in itertools.product((0, 1), repeat=m):
                or_target = 1 if any(y) else 0
                and_target = 1 if all(y) else 0
                or_bad = 0
                and_bad = 0
                for seed in all_multi_seeds:
                    # OR_seed(y) = 1 - prod_j (1 - (r_j . y)^(p-1)) mod p
                    prod_or = 1
                    prod_and = 1
                    for r in seed:
                        ip_or = sum(r[i] * y[i] for i in range(m)) % p
                        ip_and = sum(r[i] * (1 - y[i]) for i in range(m)) % p
                        f_or = pow(ip_or, p - 1, p) if ip_or != 0 else 0
                        f_and = pow(ip_and, p - 1, p) if ip_and != 0 else 0
                        prod_or = (prod_or * (1 - f_or)) % p
                        prod_and = (prod_and * (1 - f_and)) % p
                    val_or = (1 - prod_or) % p
                    val_and = prod_and % p  # 1 - OR(1 - y) = prod_j (1 - (r_j . (1-y))^(p-1))
                    if val_or != or_target:
                        or_bad += 1
                    if val_and != and_target:
                        and_bad += 1
                if not any(y):
                    or_zero_input_bad = or_bad
                    assert or_bad == 0
                else:
                    assert or_bad == expected_nonzero_bad
                    or_max_nonzero_bad = max(or_max_nonzero_bad, or_bad)
                    or_min_nonzero_bad = min(or_min_nonzero_bad, or_bad)
                if all(y):
                    and_all_one_bad = and_bad
                    assert and_bad == 0
                else:
                    assert and_bad == expected_nonzero_bad
                    and_max_nonallone_bad = max(and_max_nonallone_bad, and_bad)
                    and_min_nonallone_bad = min(and_min_nonallone_bad, and_bad)
        else:
            # Verify via exact product identity on single-seed counts
            for y, z in single_zero_counts_or.items():
                if not any(y):
                    assert z == p**m
                    or_zero_input_bad = 0
                else:
                    assert z == p ** (m - 1)
                    bad = z**ell
                    assert bad == expected_nonzero_bad
                    or_max_nonzero_bad = max(or_max_nonzero_bad, bad)
                    or_min_nonzero_bad = min(or_min_nonzero_bad, bad)
            and_all_one_bad = 0
            and_max_nonallone_bad = expected_nonzero_bad
            and_min_nonallone_bad = expected_nonzero_bad

        err_frac = Fraction(expected_nonzero_bad, total_seeds)
        assert err_frac == Fraction(1, p**ell)
        records.append(
            {
                "p": p,
                "m": m,
                "ell": ell,
                "degree_bound": (p - 1) * ell,
                "total_seeds": total_seeds,
                "direct_multi_seed_enumeration": direct_checked,
                "or_all_zero_bad": or_zero_input_bad,
                "or_nonzero_bad_exact": or_max_nonzero_bad,
                "and_all_one_bad": and_all_one_bad,
                "and_non_all_one_bad_exact": and_max_nonallone_bad,
                "exact_error_fraction": f"{err_frac.numerator}/{err_frac.denominator}",
            }
        )
    return {"all_passed": True, "records": records}


def verify_central_binomial_and_tails() -> dict:
    # 1. Exact central binomial inequality (2k+1) * C(2k,k)^2 <= 4^(2k) for k = 0..200
    for k in range(201):
        c = math.comb(2 * k, k)
        assert (2 * k + 1) * c * c <= 4 ** (2 * k)

    # 2. Universal middle binomial inequality (n+1) * C(n, n//2)^2 <= 2^(2n) for n = 0..400
    for n in range(401):
        c = math.comb(n, n // 2)
        assert (n + 1) * c * c <= 2 ** (2 * n)

    # 3. Audit naive 4*D^2 <= n vs sharp 16*(2D+1)^2 <= 9*(n+1) vs clean 16*D^2 <= n
    naive_counterexamples = []
    sharp_checked = 0
    clean_checked = 0
    for n in range(1, 257):
        two_n = 1 << n
        for d in range(0, n // 2 + 1):
            bt = binom_tail(n, d)
            passes_eighth = two_n <= 8 * bt
            if 4 * d * d <= n and not passes_eighth:
                naive_counterexamples.append(
                    {
                        "n": n,
                        "D": d,
                        "4*D^2": 4 * d * d,
                        "binomTail": bt,
                        "8*binomTail": 8 * bt,
                        "2^n": two_n,
                        "shortfall": two_n - 8 * bt,
                    }
                )
            if 16 * (2 * d + 1) ** 2 <= 9 * (n + 1):
                sharp_checked += 1
                assert passes_eighth, f"Sharp bound failed at n={n}, D={d}"
            if 16 * d * d <= n:
                clean_checked += 1
                assert passes_eighth, f"Clean 16*D^2<=n bound failed at n={n}, D={d}"

    return {
        "central_binom_k_0_to_200_passed": True,
        "universal_middle_binom_n_0_to_400_passed": True,
        "sharp_condition_pairs_checked": sharp_checked,
        "sharp_condition_failures": 0,
        "clean_16D2_pairs_checked": clean_checked,
        "clean_16D2_failures": 0,
        "naive_4D2_counterexample_count_n_le_256": len(naive_counterexamples),
        "naive_4D2_first_counterexamples": naive_counterexamples[:10],
    }


def gf_p_rank(rows: list[list[int]], p: int) -> int:
    """Exact Gaussian elimination rank over ZMod p (zero floats)."""
    if not rows:
        return 0
    mat = [r[:] for r in rows]
    nrows = len(mat)
    ncols = len(mat[0])
    rank = 0
    for col in range(ncols):
        pivot = None
        for r in range(rank, nrows):
            if mat[r][col] % p != 0:
                pivot = r
                break
        if pivot is None:
            continue
        mat[rank], mat[pivot] = mat[pivot], mat[rank]
        inv_pv = pow(mat[rank][col] % p, -1, p)
        mat[rank] = [(x * inv_pv) % p for x in mat[rank]]
        for r in range(rank + 1, nrows):
            factor = mat[r][col] % p
            if factor != 0:
                mat[r] = [(mat[r][c] - factor * mat[rank][c]) % p for c in range(ncols)]
        rank += 1
    return rank


def verify_smolensky_two_point_rank() -> dict:
    """
    For n in {4, 5, 6}, p in {3, 5}, and explicit test polynomials Q of degree D in {1, 2}
    over ZMod p on {1, -1}^n:
      - Compute agreement set U = {x in {0,1}^n : Q(phi(x)) == prod_i phi(x)_i}
      - Verify exact error |E| = 2^n - |U| >= binomTail(n, D)
      - Explicitly build evaluation matrix of all multilinear monomials of degree <= n//2 + D
        restricted to U, compute its EXACT ZMod p rank, and verify rank == |U| <= sum_{k<=n//2+D} C(n,k)!
    """
    records = []
    for p in (3, 5):
        for n in (4, 5, 6):
            xs = list(itertools.product((0, 1), repeat=n))
            # Test polynomials Q on y in {1, p-1}^n:
            # D=0: Q(y) = 1
            # D=1: Q(y) = y_0 + y_1 (or sum y_i)
            # D=2: Q(y) = y_0 * y_1 + y_2 (when n >= 3)
            polys = [
                ("const_1", 0, lambda y: 1 % p),
                ("linear_sum", 1, lambda y: sum(y) % p),
                ("quad_y0y1_plus_y2", 2, lambda y: (y[0] * y[1] + y[2]) % p),
            ]
            for name, d, q_fn in polys:
                u_pts = []
                for x in xs:
                    y = [p - 1 if bit else 1 for bit in x]
                    prod_y = 1
                    for val in y:
                        prod_y = (prod_y * val) % p
                    if q_fn(y) == prod_y:
                        u_pts.append(y)
                err = (1 << n) - len(u_pts)
                bt = binom_tail(n, d)
                assert err >= bt, f"Smolensky lower bound violated for p={p}, n={n}, {name}"

                # Build monomial evaluation matrix for degree <= n//2 + d on U
                deg_cap = n // 2 + d
                monomials = []
                for k in range(0, min(n, deg_cap) + 1):
                    monomials.extend(itertools.combinations(range(n), k))
                assert len(monomials) == low_deg_count(n, deg_cap)

                rows = []
                for mon in monomials:
                    row = []
                    for y in u_pts:
                        val = 1
                        for idx in mon:
                            val = (val * y[idx]) % p
                        row.append(val)
                    rows.append(row)
                rank = gf_p_rank(rows, p)
                # Smolensky theorem guarantees the span covers ALL functions U -> F_p, so rank == |U|!
                assert rank == len(u_pts), f"Span failed to cover U: rank={rank}, |U|={len(u_pts)}"
                assert len(u_pts) <= len(monomials)
                records.append(
                    {
                        "p": p,
                        "n": n,
                        "poly": name,
                        "D": d,
                        "U_card": len(u_pts),
                        "span_rank": rank,
                        "monomial_cap": len(monomials),
                        "error_count": err,
                        "binomTail_floor": bt,
                    }
                )
    return {"all_passed": True, "records": records}


def compute_parity_milestones() -> list[dict]:
    """Exact integer verification of Lean-certified Parity_n not-in AC^0[p] milestones."""
    specs = [
        # (p, d, ell, n_exact_or_min)
        (3, 2, 10, 16 * ((2 * 10) ** 2) ** 2),      # n = 2,560,000, size >= ceil(3^10 / 8) = 7,382
        (3, 2, 15, 16 * ((2 * 15) ** 2) ** 2),      # n = 12,960,000, size >= ceil(3^15 / 8) = 1,793,614
        (3, 2, 20, 16 * ((2 * 20) ** 2) ** 2),      # n = 40,960,000, size >= 435,848,051
        (3, 3, 10, 16 * ((2 * 10) ** 3) ** 2),      # n = 1,024,000,000, size >= 7,382
        (5, 2, 10, 16 * ((4 * 10) ** 2) ** 2),      # n = 40,960,000, size >= 1,220,704
        (7, 2, 8, 16 * ((6 * 8) ** 2) ** 2),        # n = 84,934,656, size >= 720,601
    ]
    out = []
    for p, d, ell, n in specs:
        deg = ((p - 1) * ell) ** d
        assert 16 * deg * deg <= n
        p_pow = p**ell
        min_size = (p_pow + 7) // 8  # ceil(p^ell / 8), since p^ell <= 8 * size
        assert p_pow <= 8 * min_size
        assert p_pow > 8 * (min_size - 1)
        out.append(
            {
                "p": p,
                "depth": d,
                "ell": ell,
                "degree_D": deg,
                "n": n,
                "p_pow_ell": p_pow,
                "size_lower_bound": min_size,
            }
        )
    return out


def run_exp1() -> dict:
    return {
        "experiment": "exp1_ac0p_prob_poly_and_parity",
        "modp_fermat_lift": verify_modp_fermat_lift(),
        "or_and_prob_poly": verify_or_and_prob_poly(),
        "central_binomial_and_tails": verify_central_binomial_and_tails(),
        "smolensky_two_point_rank": verify_smolensky_two_point_rank(),
        "parity_milestones": compute_parity_milestones(),
    }


if __name__ == "__main__":
    res = run_exp1()
    print(
        json.dumps(
            {
                "modp_cases": len(res["modp_fermat_lift"]["cases"]),
                "or_and_configs": len(res["or_and_prob_poly"]["records"]),
                "sharp_tail_pairs": res["central_binomial_and_tails"][
                    "sharp_condition_pairs_checked"
                ],
                "clean_16D2_pairs": res["central_binomial_and_tails"][
                    "clean_16D2_pairs_checked"
                ],
                "naive_4D2_counterexamples": res["central_binomial_and_tails"][
                    "naive_4D2_counterexample_count_n_le_256"
                ],
                "smolensky_rank_checks": len(res["smolensky_two_point_rank"]["records"]),
                "parity_milestones": len(res["parity_milestones"]),
            },
            indent=2,
        )
    )
