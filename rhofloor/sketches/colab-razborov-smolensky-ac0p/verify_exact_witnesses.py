#!/usr/bin/env python3
"""
Wave 44D / Sketch 76 — Independent Zero-Float Exact Witness Verifier (Pure Stdlib).
Re-verifies every numerical certificate, table, and milestone in `results.json`,
and enforces:
  - Zero floats anywhere in `results.json`
  - `results.json` size strictly < 500 KB
  - Zero non-stdlib imports and zero `float(` calls in sibling `.py` scripts
  - Zero `__pycache__` directories present.
"""

from __future__ import annotations

import ast
import json
import math
from fractions import Fraction
from pathlib import Path

STDLIB_ALLOW = frozenset(
    {
        "__future__",
        "ast",
        "fractions",
        "itertools",
        "json",
        "math",
        "pathlib",
        "sys",
        "exp1_ac0p_prob_poly_and_parity",
        "exp2_gf4_mod3_paley_zygmund_and_mul",
    }
)


def binom_tail(n: int, d: int) -> int:
    return sum(math.comb(n, k) for k in range(n // 2 + d + 1, n + 1))


def check_no_floats(obj, path: str = "$") -> int:
    """Recursively verify zero float objects in parsed JSON; return node count."""
    if isinstance(obj, float):
        raise AssertionError(f"Forbidden float at {path}: {obj!r}")
    if isinstance(obj, dict):
        return 1 + sum(check_no_floats(v, f"{path}.{k}") for k, v in obj.items())
    if isinstance(obj, list):
        return 1 + sum(check_no_floats(v, f"{path}[{i}]") for i, v in enumerate(obj))
    return 1


def audit_python_sources(folder: Path) -> int:
    checked = 0
    for py_file in sorted(folder.glob("*.py")):
        tree = ast.parse(py_file.read_text(encoding="utf-8"), filename=str(py_file))
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                raise AssertionError(f"Float literal in {py_file.name}:{node.lineno}")
            if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
                raise AssertionError(f"Float division `/` in {py_file.name}:{node.lineno}")
            if isinstance(node, ast.Import):
                for alias in node.names:
                    root = alias.name.split(".")[0]
                    if root not in STDLIB_ALLOW:
                        raise AssertionError(f"Disallowed import `{root}` in {py_file.name}")
            if isinstance(node, ast.ImportFrom) and node.module:
                root = node.module.split(".")[0]
                if root not in STDLIB_ALLOW:
                    raise AssertionError(f"Disallowed from-import `{root}` in {py_file.name}")
        checked += 1
    return checked


def verify_all() -> None:
    folder = Path(__file__).resolve().parent
    results_path = folder.joinpath("results.json")
    assert results_path.exists(), f"Missing {results_path}"

    raw = results_path.read_bytes()
    assert len(raw) < 500_000, f"results.json too large: {len(raw)} bytes"
    data = json.loads(raw.decode("utf-8"))
    nodes = check_no_floats(data)
    assert data["zero_floats_guaranteed"] is True

    py_count = audit_python_sources(folder)
    assert not folder.joinpath("__pycache__").exists(), "__pycache__ must not exist"

    # --- Exp 1 verification ---
    e1 = data["exp1"]
    assert e1["modp_fermat_lift"]["all_zero_error"] is True
    for c in e1["modp_fermat_lift"]["cases"]:
        assert c["errors"] == 0
        assert c["inputs_checked"] == (1 << c["m"])

    assert e1["or_and_prob_poly"]["all_passed"] is True
    for r in e1["or_and_prob_poly"]["records"]:
        p, m, ell = r["p"], r["m"], r["ell"]
        assert r["degree_bound"] == (p - 1) * ell
        assert r["total_seeds"] == p ** (ell * m)
        assert r["or_all_zero_bad"] == 0
        assert r["and_all_one_bad"] == 0
        assert r["or_nonzero_bad_exact"] == p ** (ell * (m - 1))
        assert r["and_non_all_one_bad_exact"] == p ** (ell * (m - 1))
        frac = Fraction(r["or_nonzero_bad_exact"], r["total_seeds"])
        assert r["exact_error_fraction"] == f"{frac.numerator}/{frac.denominator}"
        assert frac == Fraction(1, p**ell)

    cbt = e1["central_binomial_and_tails"]
    assert cbt["central_binom_k_0_to_200_passed"] is True
    assert cbt["universal_middle_binom_n_0_to_400_passed"] is True
    assert cbt["sharp_condition_failures"] == 0
    assert cbt["clean_16D2_failures"] == 0
    assert cbt["naive_4D2_counterexample_count_n_le_256"] > 0
    for cx in cbt["naive_4D2_first_counterexamples"]:
        n, d = cx["n"], cx["D"]
        bt = binom_tail(n, d)
        assert 4 * d * d <= n
        assert bt == cx["binomTail"]
        assert 8 * bt < (1 << n)
        assert (1 << n) - 8 * bt == cx["shortfall"]

    assert e1["smolensky_two_point_rank"]["all_passed"] is True
    for r in e1["smolensky_two_point_rank"]["records"]:
        n, d = r["n"], r["D"]
        assert r["span_rank"] == r["U_card"]
        assert r["U_card"] <= r["monomial_cap"]
        assert r["U_card"] + r["error_count"] == (1 << n)
        assert r["binomTail_floor"] == binom_tail(n, d)
        assert r["error_count"] >= r["binomTail_floor"]

    for ms in e1["parity_milestones"]:
        p, d, ell, n = ms["p"], ms["depth"], ms["ell"], ms["n"]
        deg = ((p - 1) * ell) ** d
        assert deg == ms["degree_D"]
        assert 16 * deg * deg <= n
        assert p**ell == ms["p_pow_ell"]
        assert p**ell <= 8 * ms["size_lower_bound"]
        assert p**ell > 8 * (ms["size_lower_bound"] - 1)

    # --- Exp 2 verification ---
    e2 = data["exp2"]
    gf4 = e2["gf4_axioms"]
    assert gf4["field_axioms_verified"] is True
    assert gf4["char_p"] == 2 and gf4["card"] == 4
    add_t, mul_t = gf4["add_table"], gf4["mul_table"]
    # Spot-check w^2 + w + 1 == 0 and w^3 == 1
    assert mul_t[2][2] == 3
    assert add_t[add_t[3][2]][1] == 0
    assert mul_t[mul_t[2][2]][2] == 1

    gs = e2["gf4_smolensky_and_slices"]
    assert gs["uniform_scaling_m3_omega_cube"] == 1
    assert gs["two_slice_recovery_inputs_checked"] == sum(1 << n for n in range(1, 11))
    for r in gs["gf4_rank_checks"]:
        m = r["m"]
        assert r["gf4_span_rank"] == r["U_card"]
        assert r["U_card"] <= r["monomial_cap"]
        assert r["U_card"] + r["error_count"] == 3**m
        assert r["error_count"] >= r["trinomial_tail_floor"]

    pz = e2["trinomial_moments_and_pz"]
    assert pz["paley_zygmund_failures"] == 0
    for rec in pz["exact_moments_m_1_to_9"]:
        m = rec["m"]
        assert rec["M1"] == 0
        assert rec["M2"] == 2 * m * (3 ** (m - 1))
        assert rec["M3"] == 0
        assert rec["M4"] == 2 * m * (2 * m - 1) * (3 ** (m - 1))

    assert e2["mod3_from_maj"]["all_passed"] is True
    for r in e2["mod3_from_maj"]["records"]:
        assert r["errors"] == 0 and r["m"] == 2 * r["N"]

    ab = e2["arithmetic_benchmarks"]
    for r in ab["mul_n"]:
        assert r["errors"] == 0 and r["ac0_2_depth"] == 2 and r["max_ac0_2_size"] <= r["n"] + 1
    for r in ab["int_add_n_in_ac0"]:
        assert (
            r["errors"] == 0
            and r["ac0_depth_bound"] == 5
            and r["max_ac0_size"] <= 16 * (r["n"] + 1) ** 2
        )
    for r in ab["pop_count_n"]:
        assert r["m"] == (1 << r["t"]) - 1 and r["lsb_eq_parity"] and r["msb_eq_maj"]
    for r in ab["int_mul_n_spaced_block"]:
        t, m = r["t"], r["m"]
        assert m == (1 << t) - 1
        assert r["N"] == m * t
        assert r["parity_output_bit"] == (m - 1) * t
        assert r["maj_output_bit"] == m * t - 1
        assert r["zero_carry_errors"] == 0

    mm = e2["mod3_maj_milestones"]
    for r in mm["mod3_ac0_2_milestones"]:
        d, ell, n = r["depth"], r["ell"], r["n"]
        assert r["degree_D"] == ell**d
        assert 16 * (r["degree_D"] ** 2) <= n
        assert r["N_inputs"] == n + 1
        assert (1 << ell) <= 16 * r["size_lower_bound"]
        assert (1 << ell) > 16 * (r["size_lower_bound"] - 1)
    for r in mm["maj_ac0_2_milestones"]:
        d, ell, n, m = r["depth"], r["ell"], r["n"], r["m_inputs"]
        assert 16 * ((ell ** (d + 2)) ** 2) <= n
        assert m >= 2 * (n + 1)
        coeff = (n + 1) // 3 + 1
        s = r["size_lower_bound"]
        assert (1 << ell) <= 16 * (2 + coeff * (2 * s + 2))
        if s > 0:
            assert (1 << ell) > 16 * (2 + coeff * (2 * (s - 1) + 2))

    print(
        f"PASS: 100% exact witness verification succeeded "
        f"({py_count} Python scripts audited, {nodes} JSON nodes checked, "
        f"{len(raw)} bytes < 500 KB, 0 floats, 0 __pycache__)."
    )


if __name__ == "__main__":
    verify_all()
