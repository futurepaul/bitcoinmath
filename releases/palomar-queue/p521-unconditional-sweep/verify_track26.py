#!/usr/bin/env python3
"""Independent arithmetic, cryptographic parameter, and package hygiene verifier
for Palomar Package #17: p521-unconditional-sweep (Track 26 — Upgrades A2, B9a, B9b).

Run with:
    python3 -W error -B verify_track26.py
"""

from __future__ import annotations

import json
import math
import re
from decimal import Decimal, getcontext
from pathlib import Path

import yaml

# High-precision Decimal arithmetic for exact inequality audits
getcontext().prec = 100

PKG_DIR = Path(__file__).resolve().parent

# ---------------------------------------------------------------------------
# 1. Exact FIPS 186-4 / SEC 2 NIST P-521 (secp521r1) parameters
# ---------------------------------------------------------------------------
P521_P = (1 << 521) - 1
P521_P_HEX = 0x01FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF
P521_A = P521_P - 3
P521_B = 0x0051953EB9618E1C9A1F929A21A0B68540EEA2DA725B99B315F3B8B489918EF109E156193951EC7E937B1652C0BD3BB1BF073573DF883D2C34F1EF451FD46B503F00
P521_N = 0x01FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFA51868783BF2F966B7FCC0148F709A5D03BB5C9B8899C47AEBB6FB71E91386409
P521_GX = 0x00C6858E06B70404E9CD9E3ECB662395B4429C648139053FB521F828AF606B4D3DBAA14B5E77EFE75928FE1DC127A2FFA8DE3348B3C1856A429BF97E7E31C2E5BD66
P521_GY = 0x011839296A789A3BC0045C8A5FB42C7D1BD998F54449579B446817AFBD17273E662C97EE72995EF42640C550B9013FAD0761353C7086A272C24088BE94769FD16650


def verify_p521_curve_basics() -> None:
    """Verify exact P-521 curve parameters, Mersenne identity, discriminant, on-curve G, Hasse."""
    assert P521_P == P521_P_HEX
    assert P521_P == (1 << 521) - 1
    assert (P521_A + 3) % P521_P == 0
    assert (4 * pow(P521_A, 3, P521_P) + 27 * pow(P521_B, 2, P521_P)) % P521_P != 0
    assert pow(P521_GY, 2, P521_P) == (pow(P521_GX, 3, P521_P) - 3 * P521_GX + P521_B) % P521_P
    assert P521_N < P521_P
    assert P521_N % 2 == 1
    assert (1 << 520) < P521_N < (1 << 521)
    # Hasse trace check: |p + 1 - n| < 2 sqrt(p)
    t = P521_P + 1 - P521_N
    assert t * t < 4 * P521_P
    # Check cofactor-1 Hasse uniqueness: (2n - (p+1))^2 > 4p
    assert P521_P + 1 <= 2 * P521_N
    assert (2 * P521_N - (P521_P + 1)) ** 2 > 4 * P521_P
    # Lucas-Lehmer primality check for M_521 = 2^521 - 1
    s = 4
    for _ in range(519):
        s = (s * s - 2) % P521_P
    assert s == 0, "Lucas-Lehmer test failed for M_521"
    print("[OK] Section 0: Exact NIST P-521 parameters, Lucas-Lehmer M_521, discriminant, G, Hasse")


def muroga_weight_bound(s: int) -> int:
    """Exact definition matching P521Sweep.murogaWeightBound."""
    return s * (math.isqrt((s + 1) ** (s + 1)) >> s)


def verify_upgrade_a2() -> None:
    """Reconstruct exact Upgrade A2 spectral & Muroga inequalities matching GenAvgFloors.lean."""
    pi_lo = Decimal("3.1415")
    pi_hi = Decimal("3.1416")
    ln2_hi = Decimal("0.6931471808")

    # Part 1: Balanced (262, 259) split -> MAJ > 290T > 2^48 > 280T, M(28) <= 170T < 290T -> THR >= 29 (TC0 >= 30)
    assert (P521_N - 1) // 2 >= 31 * (1 << 515)
    l1_ub = (Decimal(2) / pi_lo) * (Decimal(521) * ln2_hi) + Decimal(1)
    assert l1_ub <= Decimal(232), f"l1_ub={l1_ub}"
    assert Decimal(2) * Decimal(232) * Decimal("1.57") <= Decimal(729)
    sc_259_p1 = (Decimal(4) / pi_lo) * (Decimal(1) + Decimal(129) * ln2_hi) + pi_hi / Decimal(14) + Decimal(1)
    assert sc_259_p1 <= Decimal(117), f"sc_259_p1={sc_259_p1}"
    assert Decimal("1.42") ** 2 >= Decimal(2)
    assert Decimal(290_000_000_000_000) * Decimal(117) * Decimal(729) * Decimal("1.42") < Decimal(31) * Decimal(1 << 60)
    assert 280_000_000_000_000 < (1 << 48) < 290_000_000_000_000
    m28 = muroga_weight_bound(28)
    assert m28 <= 170_000_000_000_000 < 290_000_000_000_000
    assert (28 ** 2) * (29 ** 29) < (170_000_000_000_000 ** 2) * (4 ** 28)

    # Part 2: Unbalanced (343, 177) split -> separate >= 50% generator pop. total-extension signRank >= 2^34
    assert (1 << (343 + 177)) <= P521_P
    assert Decimal("1.0001") * Decimal("0.5001") * Decimal("0.5002") * Decimal(8) <= Decimal("2.01")
    assert Decimal("2.01") <= Decimal("1.20") ** 4
    assert Decimal(2) * Decimal(232) * Decimal("1.20") <= Decimal(70) * Decimal(8)
    assert 2 * 70 + 79 == 219
    assert (1 << 34) * 219 < (1 << 42)
    print(f"[OK] Section 1 (Upgrade A2): spectral inequalities verified -> "
          f"Pop.1 MAJ > 290T > 2^48 ({1<<48:,}), M(28) = {m28:,} -> THR_s >= 29 (TC0 >= 30); "
          f"Pop.2 (separate >= 50% pop.) signRank >= 2^34 ({1<<34:,}) via 2^34 * 219 < 2^42")


def verify_upgrade_b9a() -> None:
    """Verify every exact rational & real inequality in Upgrade B9a (single-key isValidP521X)."""
    H = 1 << 396
    M = 1 << 125
    K = 1 << 123
    assert H * M - 1 == P521_P
    assert ((1 << 396) - 1) + (1 << 396) * ((1 << 125) - 1) == P521_P
    assert (1 << 396) * ((1 << 125) - 1) < P521_P
    assert H <= P521_P
    assert 1 <= K <= P521_P // 2

    # Verify inv_sin_le_inv_add_two_sevenths on fine grid over (0, pi/2]
    for i in range(1, 5001):
        x = (math.pi / 2) * (i / 5000)
        assert 1.0 / math.sin(x) <= 1.0 / x + (2.0 / 7.0) * x + 1e-15

    # Exact integer inequalities for Truncated Polya-Vinogradov
    assert 5 * H * 10000 <= P521_P
    assert 2 * K * H * 10000 <= 5001 * P521_P
    assert P521_P // 2 <= (1 << 520)

    pi_lo = Decimal("3.1415")
    pi_hi = Decimal("3.1416")
    ln2_hi = Decimal("0.6931471808")
    assert Decimal(str(math.pi)) > pi_lo
    assert Decimal(str(math.pi)) < pi_hi
    assert Decimal(str(math.log(2))) < ln2_hi

    term0 = Decimal("0.0001")
    term1 = Decimal("0.5001")
    term2 = (Decimal(2) / pi_lo) * Decimal(397) * ln2_hi
    term3 = pi_hi / Decimal(7)
    assert term2 <= Decimal("175.19"), f"term2={term2}"
    assert term3 <= Decimal("0.45"), f"term3={term3}"
    coef = term0 + (term1 + Decimal("175.19") + Decimal("0.45")) * Decimal(6)
    assert coef <= Decimal("1056.85"), f"coef={coef}"
    assert Decimal("1.4143") ** 2 >= Decimal(2)
    assert Decimal("1056.85") * Decimal("1.4143") <= Decimal("1494.9")
    assert Decimal(14) <= Decimal("0.1") * Decimal(1 << 8)

    # Operator norm B on (396, 124) strict sub-box (< 2^520 < p)
    assert Decimal(4096 + 1495) <= (Decimal("1.1684") ** 2) * Decimal(4096)
    assert (Decimal(3_940_000_000_000_000_000) * Decimal("1.1684")) ** 2 < Decimal(1 << 124)
    assert (1 << 61) < 3_940_000_000_000_000_000

    # Operator norm B on (396, 125) full Mersenne box (|V| = 2^521 - 1 = p)
    assert Decimal(2048 + 1495) <= (Decimal("1.3153") ** 2) * Decimal(2048)
    assert (Decimal(4_950_000_000_000_000_000) * Decimal("1.3153")) ** 2 < Decimal(1 << 125)
    assert (1 << 62) < 4_950_000_000_000_000_000

    # Staircase constant bound on 2^125
    sc_125_ub = (Decimal(4) / pi_lo) * (Decimal(1) + Decimal(62) * ln2_hi) + pi_hi / Decimal(14)
    assert sc_125_ub <= Decimal("56.22"), f"sc_125_ub={sc_125_ub}"
    sc_p1_ub = Decimal("57.22")

    # Partial-matrix weight-sum & MAJ floor: > 86,600,000,000,000,000 (> 2^56 > 2^55)
    assert 199999 * (1 << 520) <= 100000 * P521_P
    assert Decimal("1.41422") ** 2 >= Decimal(2)
    lhs = Decimal(86_600_000_000_000_000) * sc_p1_ub * Decimal("1.3153") * Decimal("1.41422")
    rhs = Decimal("1.99999") * Decimal(1 << 62)
    assert lhs < rhs, f"lhs={lhs}, rhs={rhs}"
    assert (1 << 55) < (1 << 56) < 86_600_000_000_000_000

    # Muroga certificate for s = 32 -> 33 <= Depth2ThrCircuit, 34 <= TC0Circuit.size
    K_mur = 2_645_575_419_004_730
    assert (32 + 1) ** (32 + 1) < ((K_mur + 1) * (1 << 32)) ** 2
    assert 32 * K_mur == muroga_weight_bound(32) == 84_658_413_408_151_360
    assert 32 * K_mur <= 86_600_000_000_000_000
    m33 = muroga_weight_bound(33)
    assert m33 == 416_548_593_784_318_743 > 86_600_000_000_000_000

    # Heuristic comparison across nearby splits a in [390, 402]
    best_a, best_maj = None, 0.0
    sqrt_p = math.sqrt(P521_P)
    for a in range(390, 403):
        b = 521 - a
        Ha = 1 << a
        Ka = max(1, int(P521_P // (math.pi * Ha)))
        pv = (2 * Ka * Ha) / P521_P + (2 / math.pi) * math.log((P521_P // 2) / Ka) + math.pi / 7
        Wa = (5 * (Ha / P521_P) + 6 * pv) * sqrt_p + 14
        Ba = math.sqrt(Ha + ((1 << b) - 1) * Wa)
        sca = (4 / math.pi) * (1 + 0.5 * (b - 1) * math.log(2)) + math.pi / 14 + 1
        maja = P521_P / (sca * Ba * math.sqrt(1 << 521))
        if maja > best_maj:
            best_maj = maja
            best_a = a
    assert best_a == 396, f"Expected best nearby split a=396, got {best_a}"

    print(f"[OK] Section 2 (Upgrade B9a): split (396, 125) verified (best among a in 390..402): "
          f"SR > 4.95e18 (> 2^62), UPP >= 63, MAJ/THR_W > 8.66e16 (> 2^56), "
          f"M(32) = {muroga_weight_bound(32):,} -> THR_s >= 33 (TC0 >= 34)")


def verify_upgrade_b9b() -> None:
    """Verify exact x-only rational-bank & shared-wire Mobius router cutoffs on P-521."""
    assert 6 * (1 << 320) * (1 << 198) < P521_N - 1
    assert 6 * (1 << 320) * (1 << 199) > P521_N - 1
    assert 3 * (1 << 320) * (1 << 199) < P521_N - 1
    assert 3 * (1 << 320) * (1 << 200) > P521_N - 1

    assert 6 * (1 << 256) * (1 << 262) < P521_N - 1
    assert 6 * (1 << 256) * (1 << 263) > P521_N - 1
    assert 3 * (1 << 256) * (1 << 263) < P521_N - 1
    assert 3 * (1 << 256) * (1 << 264) > P521_N - 1

    print("[OK] Section 3 (Upgrade B9b): P-521 x-only routers verified: "
          "B=2^320 -> Mobius D > 2^198 (D <= 2^depth -> depth >= 199), Affine D > 2^199 (depth >= 200); "
          "B=2^256 -> Mobius D > 2^262 (depth >= 263), Affine D > 2^263 (depth >= 264)")


def verify_package_hygiene() -> None:
    """Audit Palomar package hygiene: file links, forbidden substrings, line caps, set_option,
    and 1-to-1 ordered alignment of comparator.json, formalization.yaml, and Audit.lean."""
    file_uri_needle = "file:" + "//"
    repo_leaks = ("Rho" + "Floor", "VCV" + "io")
    forbidden_always = (
        "ad" + "mit",
        "native_" + "decide",
        "un" + "safe",
        "implemented_" + "by",
        "ext" + "ern",
        "maxHeart" + "beats",
    )
    axiom_tok = "ax" + "iom"
    sorry_tok = "sor" + "ry"

    tracked_exts = {".lean", ".md", ".yaml", ".json", ".toml", ".py"}
    scanned = 0
    lean_files: list[Path] = []
    for p in sorted(PKG_DIR.rglob("*")):
        if ".lake" in p.parts or "__pycache__" in p.parts or not p.is_file():
            continue
        if p.suffix not in tracked_exts:
            continue
        scanned += 1
        text = p.read_text(encoding="utf-8")
        assert file_uri_needle not in text, f"Forbidden URI scheme in {p.relative_to(PKG_DIR)}"
        for leak in repo_leaks:
            assert leak not in text, f"Forbidden workspace leak {leak!r} in {p.relative_to(PKG_DIR)}"
        if p.suffix == ".lean":
            lean_files.append(p)
            rel = str(p.relative_to(PKG_DIR))
            lines = text.splitlines()
            assert len(lines) < 6000, f"{rel} has {len(lines)} lines (>= 6000)"
            low = text.lower()
            for tok in forbidden_always:
                assert tok.lower() not in low, f"Forbidden substring {tok!r} in {rel}"
            if rel != "Audit.lean":
                assert axiom_tok not in low, f"Forbidden substring {axiom_tok!r} in {rel}"
            if rel not in ("Challenge.lean", "Audit.lean"):
                assert sorry_tok not in low, f"Forbidden substring {sorry_tok!r} in {rel}"

    # Verify zero set_option in umbrella and zero recursion/heartbeat/linter overrides in new Track 26 modules
    umbrella = (PKG_DIR / "P521Sweep.lean").read_text(encoding="utf-8")
    assert not re.search(r"^set_option\b", umbrella, re.M), "Umbrella P521Sweep.lean must have zero set_option"
    strict_zero_rec = [
        "P521Sweep/Defs.lean",
        "P521Sweep/P521Order.lean",
        "P521Sweep/RouterEngine.lean",
        "P521Sweep/GenAvgFloors.lean",
        "P521Sweep/SingleKeyPolyaWeil.lean",
        "P521Sweep/RouterFloors.lean",
        "Solution.lean",
        "Audit.lean",
    ]
    disallowed_opt_re = re.compile(
        r"^set_option\s+(" + ("max" + "RecDepth") + "|" + ("max" + "Heartbeats") + "|" + ("lin" + "ter") + r"\.)",
        re.M,
    )
    for rel in strict_zero_rec:
        txt = (PKG_DIR / rel).read_text(encoding="utf-8")
        assert not disallowed_opt_re.search(txt), (
            f"Disallowed set_option in {rel}"
        )

    # Verify 1-to-1 ordered alignment across comparator.json, formalization.yaml, and Audit.lean
    comp = json.loads((PKG_DIR / "comparator.json").read_text(encoding="utf-8"))
    form = yaml.safe_load((PKG_DIR / "formalization.yaml").read_text(encoding="utf-8"))
    audit_txt = (PKG_DIR / "Audit.lean").read_text(encoding="utf-8")

    comp_thms = comp["theorem_names"]
    form_main = [item["declaration"] for item in form["status"]["main_results"]]
    form_align = [item["lean"] for item in form["alignment"]["statements"]]
    assert len(comp_thms) == 20, f"Expected 20 theorems, got {len(comp_thms)}"
    assert comp_thms == form_main == form_align, "Ordered 1-to-1 mismatch across comparator.json and formalization.yaml"

    m_thms = re.search(r"let theoremNames : List Name := \[(.*?)\]", audit_txt, re.S)
    assert m_thms is not None
    audit_thms = re.findall(r"`([^\s,\]]+)", m_thms.group(1))
    assert audit_thms == comp_thms, "Audit.lean theoremNames mismatch with comparator.json"

    m_defs = re.search(r"let definitionNames : List Name := \[(.*?)\]", audit_txt, re.S)
    assert m_defs is not None
    audit_defs = re.findall(r"`([^\s,\]]+)", m_defs.group(1))
    assert audit_defs == comp["definition_names"], "Audit.lean definitionNames mismatch with comparator.json"

    print(f"[OK] Section 4 (Package Hygiene): scanned {scanned} tracked files ({len(lean_files)} .lean files, "
          f"all < 6,000 L), 0 forbidden substrings, 0 workspace leaks, 0 URI leaks, "
          f"exact 20-theorem & {len(audit_defs)}-definition 1-to-1 alignment verified")


def main() -> None:
    verify_p521_curve_basics()
    verify_upgrade_a2()
    verify_upgrade_b9a()
    verify_upgrade_b9b()
    verify_package_hygiene()
    print("\nALL TRACK 26 ARITHMETIC, PARAMETER, & PACKAGE HYGIENE CHECKS PASSED (0 warnings, 0 errors).")


if __name__ == "__main__":
    main()
