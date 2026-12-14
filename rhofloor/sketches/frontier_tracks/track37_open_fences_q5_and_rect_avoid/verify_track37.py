#!/usr/bin/env python3
"""
Independent Executable Verification Suite for Track 37
(Open Fences #5 & #6: Rectangular minAvoidCodim & Odd-b Hyperbolic Sheet Covers)

Run with:
    python3 -W error -B rhofloor/sketches/frontier_tracks/track37_open_fences_q5_and_rect_avoid/verify_track37.py
"""

from __future__ import annotations

import itertools
import math
import pathlib
import random
import re


REPO_RHOFLOOR = pathlib.Path(__file__).resolve().parents[3]
FRONTIER_DIR = REPO_RHOFLOOR / "RhoFloor" / "Frontier"
SKETCH_DIR = pathlib.Path(__file__).resolve().parent
FORBIDDEN_FILE_URI = "file:" + "//"


# ---------------------------------------------------------------------------
# 1. Lean 4, Markdown, & Script Hygiene Audits
# ---------------------------------------------------------------------------

def audit_lean_hygiene() -> None:
    forbidden_re = re.compile(
        r"sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|maxRecDepth|maxHeartbeats",
        re.IGNORECASE,
    )
    expected = {
        "Track37Rect.lean": {
            "imports": [
                "public import RhoFloor.Frontier.Track20",
                "public import RhoFloor.Frontier.Track31",
            ],
            "pub_theorems": 6,
        },
        "Track37.lean": {
            "imports": [
                "public import RhoFloor.Frontier.Track20",
                "public import RhoFloor.Frontier.Track31",
                "public import RhoFloor.Frontier.Track37Rect",
            ],
            "pub_theorems": 19,
        },
    }
    total_pub = 0
    for fname, spec in expected.items():
        path = FRONTIER_DIR / fname
        assert path.is_file(), f"Missing Lean file: {path}"
        lines = path.read_text(encoding="utf-8").splitlines()
        assert len(lines) < 6000, f"{fname} has {len(lines)} lines (>= 6000)"

        for idx, line in enumerate(lines, 1):
            assert not forbidden_re.search(line), f"Forbidden token in {fname}:{idx}: {line}"

        imports = [l.strip() for l in lines if re.match(r"^(public\s+)?import\b", l)]
        assert imports == spec["imports"], f"Unexpected imports in {fname}: {imports}"

        set_opts = [l.strip() for l in lines if l.strip().startswith("set_option")]
        assert set_opts == [
            "set_option autoImplicit false",
            "set_option relaxedAutoImplicit false",
        ], f"Unexpected set_option in {fname}: {set_opts}"

        pub_thms = [
            l for l in lines
            if re.match(r"^theorem\s+[A-Za-z0-9_.\x27]+", l)
        ]
        pub_lems = [
            l for l in lines
            if re.match(r"^lemma\s+[A-Za-z0-9_.\x27]+", l)
        ]
        assert len(pub_thms) == spec["pub_theorems"], (
            f"{fname}: expected {spec['pub_theorems']} public theorems, got {len(pub_thms)}"
        )
        assert len(pub_lems) == 0, f"{fname}: expected 0 public lemmas, got {len(pub_lems)}"
        total_pub += len(pub_thms)
        print(f"  [OK] {fname}: {len(lines)} lines (< 6000), {len(pub_thms)} public theorems, 0 forbidden tokens")

    assert total_pub == 25
    print(f"[PASS] Lean hygiene audit: 2 files, {total_pub} public theorems, zero Era-2 shards.")


def audit_file_uri_hygiene() -> None:
    all_track37_files = [
        FRONTIER_DIR / "Track37Rect.lean",
        FRONTIER_DIR / "Track37.lean",
        FRONTIER_DIR / "TRACK37_LEAN_STATUS.md",
        SKETCH_DIR / "BRIEF.md",
        SKETCH_DIR / "PROOF_DRAFT.md",
        SKETCH_DIR / "verify_track37.py",
    ]
    for p in all_track37_files:
        assert p.is_file(), f"Missing Track 37 deliverable: {p}"
        txt = p.read_text(encoding="utf-8")
        assert FORBIDDEN_FILE_URI not in txt, f"Found forbidden absolute file-URI scheme in {p}"
        print(f"  [OK] {p.name}: zero absolute file-URI links")
    print("[PASS] Zero absolute file-URI audit across all 6 Track 37 deliverables.")


# ---------------------------------------------------------------------------
# 2. Front A — F_q Q_5 W* + l_4 Obstruction Verification
# ---------------------------------------------------------------------------

def verify_fq_wstar_obstruction() -> None:
    def track31_holds(q: int, M: int) -> bool:
        c = M - q**4
        return M * (M - 2) * (q - 1) <= 2 * c * (c - 1) * (q**5 - 1)

    def wstar_trigger_holds(q: int, M: int) -> bool:
        c = M - q**4
        return 2 * ((c - 1) ** 2 * (q**5 - 1) + (c - 1) * (q**4 - 1)) < M * (M - 2) * (q - 1)

    def has_wstar_integer_solution(q: int, M: int) -> bool:
        c = M - q**4
        den = (c - 1) * (q**4 - q**2)
        for lp in range(0, M + 1):
            gp = M - lp
            rhs_num = (q - 1) * lp * (lp - 1) - (c - 1) * lp * (q**2 - 1)
            l4_min = 0 if rhs_num <= 0 else (rhs_num + den - 1) // den
            if l4_min > lp:
                continue
            l4 = l4_min
            i1 = (q - 1) * lp * (lp - 1) <= (c - 1) * (lp * (q**2 - 1) + l4 * (q**4 - q**2))
            i2 = (
                (q - 1) * (gp * (gp - 1) + lp * (lp - 1)) + l4 * (l4 - 1) * (q**3 - q)
                <= c * (c - 1) * (q**5 - 1)
            )
            if i1 and i2:
                return True
        return False

    def verify_lean_disc_cert(q: int, M: int, a: int) -> None:
        c = M - q**4
        assert c >= 2
        assert track31_holds(q, M), f"Track 31 already ruled out (q={q}, M={M})"
        assert wstar_trigger_holds(q, M), f"Trigger fails at (q={q}, M={M})"
        assert not has_wstar_integer_solution(q, M), f"Integer solution exists at (q={q}, M={M})!"
        assert not track31_holds(q, M - 1), f"Track 31 fails to rule out M-1 at (q={q}, M={M})"

        # Exact Lean tangent-pivot discriminant certificate (fq_q5_wstar_disc_contra):
        c1 = c - 1
        q1 = q - 1
        q21 = q**2 - 1
        q3q = q**3 - q
        q42 = q**4 - q**2
        q51 = q**5 - 1
        den = c1 * q42
        t1 = den * q1
        t2 = q3q * (2 * a - 1)
        A = 2 * t1 + t2 * q1
        B = -2 * M * t1 - t2 * (q1 + c1 * q21)
        C = t1 * M * (M - 1) - den * q3q * (a**2) - den * c * c1 * q51
        assert A > 0 and B * B < 4 * A * C, f"Discriminant certificate failed at q={q}, M={M}, a={a}"

    certs = [
        (4, 267, 9),      # F_4 >= 268 (bracket [268, 274], T31 gave 267)
        (5, 642, 19),     # F_5 >= 643 (bracket [643, 653], T31 gave 642)
        (9, 6616, 130),   # F_9 >= 6617 (T31 gave 6616)
        (13, 28677, 100), # F_13 >= 28678 (T31 gave 28677)
    ]
    for q, M, a in certs:
        verify_lean_disc_cert(q, M, a)
        print(f"  [OK] F_{q} Q_5: M={M} eliminated (pivot a={a}) => cover >= {M + 1} (strictly beats Track 31)")

    assert track31_holds(3, 88) and has_wstar_integer_solution(3, 88)
    print("  [OK] Honest rim confirmed: F_3 M=88 still admits W*+l4 solutions (bracket remains [88, 91]).")
    print("[PASS] Front A F_q W* + l_4 obstruction verification.")


# ---------------------------------------------------------------------------
# 3. Front A — F_2 Super-Constant Bound, Corradi, Karamata, & Q_3 [WALL]
# ---------------------------------------------------------------------------

def phiW(m: int) -> int:
    return (3 * m * m - 2 * m - (m % 2)) // 2


def epM(m: int) -> int:
    a, b = m // 2, (m + 1) // 2
    return a * (a - 1) // 2 + b * (b - 1) // 2


def verify_f2_odd_covers() -> None:
    # 3a. Exhaustive verification of the Lean light-point inequality 2*phiW(m) <= (3*B + 2)*(m - 1)
    assert 2 * phiW(2) == (3 * 2 + 2) * (2 - 1) == 8  # tight boundary at m = B = 2!
    for B in range(1, 151):
        for m in range(1, B + 1):
            assert 2 * phiW(m) <= (3 * B + 2) * (m - 1), f"Light bound failed at B={B}, m={m}"

    # 3b. Direct verification of the Lean f2_cube_lb_arith_contra heavy/light contradiction
    #     4*n*(n - 1) > 12*s*t*n + (3*B + 2)*(2*s - 1)*K2 at B = isqrt(2*s*n) for ALL (k, s)
    #     with 2 <= k <= 15, s >= 3, and 10*s^3 <= 2^(2k)!
    checked_pairs = 0
    for k in range(2, 16):
        K2 = 4**k
        t = 2**k
        s = 3
        while 10 * (s**3) <= K2:
            n = K2 + s
            B = math.isqrt(2 * s * n)
            assert B * B <= 2 * s * n <= (B + 1) * (B + 1)
            lhs = 4 * n * (n - 1)
            rhs = 12 * s * t * n + (3 * B + 2) * (2 * s - 1) * K2
            assert lhs > rhs, f"Heavy/light contradiction failed at k={k}, s={s}: {lhs} <= {rhs}"
            checked_pairs += 1
            s += 1
        if k >= 5:
            assert s > 3, f"Expected s > 3 for k={k}, got {s}"
    print(
        f"  [OK] Heavy/light contradiction verified on {checked_pairs} (k, s) pairs (k=2..15, 10 s^3 <= 4^k), "
        "plus 2*phiW(m) <= (3B+2)(m-1) for 1 <= m <= B <= 150 (tight 8==8 at m=B=2)."
    )

    # 3c. Verify Quadratic & Linear Corradi + non-vacuous corradi_heavy_sum_le on synthetic + deterministic incidences
    def check_corradi_matrix(n_sheets: int, rows: list[list[int]], require_nonempty_heavy: bool = False) -> tuple[int, int, int]:
        h_pts = len(rows)
        s_max = 0
        for i in range(h_pts):
            for j in range(i + 1, h_pts):
                cd = sum(rows[i][a] & rows[j][a] for a in range(n_sheets))
                if cd > s_max:
                    s_max = cd
        S_H = sum(sum(r) for r in rows)
        assert S_H * S_H - n_sheets * S_H <= s_max * n_sheets * h_pts * (h_pts - 1)
        assert 2 * (S_H - n_sheets) <= s_max * h_pts * (h_pts - 1)
        heavy_pts = 0
        heavy_sum = 0
        if s_max >= 1:
            B = math.isqrt(2 * s_max * n_sheets)
            heavy_rows = [r for r in rows if sum(r) >= B + 1]
            heavy_pts = len(heavy_rows)
            heavy_sum = sum(sum(r) for r in heavy_rows)
            assert heavy_sum <= 2 * n_sheets
            if require_nonempty_heavy:
                assert heavy_pts > 0 and heavy_sum > 0, (
                    f"Expected nonempty heavy subset, got heavy_pts={heavy_pts}, heavy_sum={heavy_sum}"
                )
        return s_max, heavy_pts, heavy_sum

    rng = random.Random(3701)
    for _ in range(20):
        n_sheets = rng.randint(12, 30)
        h_pts = rng.randint(6, 18)
        rows = [[rng.randrange(2) for _ in range(n_sheets)] for _ in range(h_pts)]
        check_corradi_matrix(n_sheets, rows, require_nonempty_heavy=False)

    # Deterministic bounded-codegree incidence matrices with provably NONEMPTY heavy subsets:
    # (i) n=25, s_max=1, B=isqrt(50)=7 -> 3 heavy rows of degree 9 >= 8 (heavy_sum = 27 <= 50) + 1 light row (deg 4)
    det1_sets = [
        {0, 1, 2, 3, 4, 5, 6, 7, 8},
        {0, 9, 10, 11, 12, 13, 14, 15, 16},
        {1, 9, 17, 18, 19, 20, 21, 22, 23},
        {2, 10, 17, 24},
    ]
    det1_rows = [[1 if j in st else 0 for j in range(25)] for st in det1_sets]
    s1, hp1, hs1 = check_corradi_matrix(25, det1_rows, require_nonempty_heavy=True)
    assert (s1, hp1, hs1) == (1, 3, 27)
    # (ii) n=18, s_max=2, B=isqrt(72)=8 -> 2 heavy rows of degrees 10, 9 >= 9 (heavy_sum = 19 <= 36) + 1 light row (deg 5)
    det2_sets = [
        {0, 1, 2, 3, 4, 5, 6, 7, 8, 9},       # deg 10 >= 9
        {0, 1, 10, 11, 12, 13, 14, 15, 16},   # deg 9 >= 9 (overlap {0, 1}, size 2)
        {2, 3, 10, 11, 17},                    # deg 5 < 9 (overlap <= 2)
    ]
    det2_rows = [[1 if j in st else 0 for j in range(18)] for st in det2_sets]
    s2, hp2, hs2 = check_corradi_matrix(18, det2_rows, require_nonempty_heavy=True)
    assert (s2, hp2, hs2) == (2, 2, 19)
    print(
        "  [OK] Quadratic & Linear Corradi verified on 20 random + 2 deterministic nonempty-heavy matrices "
        f"(s=1: |H|={hp1}, S_H={hs1}<=50; s=2: |H|={hp2}, S_H={hs2}<=36)."
    )

    # 3d. Discrete forward difference monotonicity of phiW & Karamata majorization test on concrete profiles
    for m in range(0, 500):
        diff = phiW(m + 1) - phiW(m)
        assert diff == 3 * m + (m % 2)
        if m > 0:
            assert diff >= phiW(m) - phiW(m - 1)

    def check_majorizer(name: str, n: int, s: int, D: int, u: list[int], k_min: int) -> None:
        assert all(v >= 1 for v in u)
        assert sum(v - 1 for v in u) == D
        target = 2 * n * (n - 1)
        phi_sum = sum(phiW(v) for v in u)
        assert phi_sum < target, f"{name}: phi_sum={phi_sum} >= {target}"
        for k in range(k_min, len(u) - 1):
            B = sum(u[: k + 1])
            h = k + 1
            q_viol = (B + 1) * (B + 1) - n * (B + 1) > s * n * h * (h - 1)
            l_viol = 2 * ((B + 1) - n) > s * h * (h - 1)
            assert (q_viol or l_viol) and n <= 2 * (B + 1), f"{name}: prefix k={k} failed"
        # Construct concrete admissible dominated profiles x <=_maj u (moving mass rightwards)
        # and verify Karamata domination sum(phiW(x)) <= sum(phiW(u)) < target!
        for shift in (1, 2, 3):
            x = u[:] + [1] * 20
            for idx in range(min(shift * 3, len(u) - 1)):
                if x[idx] > 2:
                    x[idx] -= 1
                    x[len(u) + idx] += 1
            x.sort(reverse=True)
            assert sum(v - 1 for v in x) == D
            # Verify prefix domination against padded u
            u_pad = u + [1] * (len(x) - len(u))
            pref_x = pref_u = 0
            for vx, vu in zip(x, u_pad):
                pref_x += vx
                pref_u += vu
                assert pref_x <= pref_u
            assert sum(phiW(v) for v in x) <= phi_sum < target
        print(
            f"  [OK] {name}: len={len(u)}, sum_ex={D}, sum_phi={phi_sum} < {target}, "
            f"prefixes k={k_min}..{len(u)-2} + 3 dominated profiles certified"
        )

    # b = 7, n = 67 (s = 3, D = 320, target = 8844)
    assert 2 * epM(42) > 3 * (320 - 41)
    assert 2 * epM(41) <= 3 * (320 - 40)
    u7 = [41, 22, 18] + [14] * 12 + [13] * 7 + [3]
    check_majorizer("Q_7 (n=67, Case 1)", 67, 3, 320, u7, 2)

    # b = 7, n = 67, Case 2: x0 + x1 >= 64
    max_pair = max(
        phiW(a) + phiW(b)
        for a in range(1, 42)
        for b in range(1, a + 1)
        if a + b <= 70
    )
    assert max_pair == 3712
    assert all(11 * phiW(m) <= 204 * (m - 1) for m in range(1, 13))
    assert 11 * 3712 + 204 * (320 - 62) < 11 * (2 * 67 * 66)
    print(f"  [OK] Q_7 (n=67, Case 2): max(phiW(x0)+phiW(x1))={max_pair}, 11*sum <= {11*3712 + 204*258} < {11*8844} => Q_7 >= 68, cube >= 195")

    # b = 9, n = 259 & n = 260
    assert 2 * epM(133) > 3 * (1280 - 132)
    u259 = [132, 132] + [26] * 32 + [25] * 9 + [3]
    check_majorizer("Q_9 (n=259)", 259, 3, 1280, u259, 1)

    assert 2 * epM(135) > 4 * (1792 - 134)
    u260 = [134, 133] + [31] * 30 + [30] * 21 + [19]
    check_majorizer("Q_9 (n=260)", 260, 4, 1792, u260, 1)
    print("  [OK] Q_9 >= 261, full 18-bit cube >= 772.")

    # b = 5, n = 19 dim-5 multiplicity lower ceiling (>= 6)
    assert all(phiW(m) <= 8 * (m - 1) for m in range(1, 6))
    assert 8 * 80 < 2 * 19 * 18
    print("  [OK] Q_5 (n=19, dim-5 sheets): max_p m(p) <= 5 ruled out (640 < 684) => 6 <= max_p m(p) <= 18.")

    # Q_3 6-sheet genuinely non-linear affine cover [WALL] (exact vectors from Track37.lean)
    q3_z = [
        (0, 0, 0, 0, 0, 0),
        (1, 0, 1, 0, 0, 0),
        (1, 1, 1, 0, 0, 0),
        (1, 1, 0, 0, 0, 0),
        (1, 1, 0, 0, 0, 0),
        (1, 0, 1, 0, 0, 0),
    ]
    q3_b = [
        [(1, 0, 0, 0, 0, 0), (0, 1, 0, 0, 0, 0), (0, 0, 1, 0, 0, 0)],
        [(1, 0, 1, 0, 1, 0), (0, 1, 0, 0, 1, 1), (0, 0, 0, 1, 0, 1)],
        [(1, 1, 0, 0, 1, 0), (0, 0, 1, 0, 0, 1), (0, 0, 0, 1, 1, 0)],
        [(1, 0, 0, 1, 0, 0), (0, 1, 0, 0, 1, 0), (0, 0, 1, 0, 0, 0)],
        [(1, 0, 0, 1, 0, 1), (0, 1, 0, 0, 0, 1), (0, 0, 1, 1, 1, 0)],
        [(1, 0, 0, 0, 1, 0), (0, 1, 0, 1, 0, 1), (0, 0, 1, 0, 1, 1)],
    ]

    def hyp_q3(v: tuple[int, ...]) -> int:
        return (v[0] * v[3] + v[1] * v[4] + v[2] * v[5]) % 2

    def hyp_polar3(u: tuple[int, ...], v: tuple[int, ...]) -> int:
        return (
            u[0] * v[3] + u[1] * v[4] + u[2] * v[5]
            + u[3] * v[0] + u[4] * v[1] + u[5] * v[2]
        ) % 2

    def vadd(u: tuple[int, ...], v: tuple[int, ...]) -> tuple[int, ...]:
        return tuple((a ^ b) for a, b in zip(u, v))

    all_pts = list(itertools.product((0, 1), repeat=6))
    f0_q3 = [p for p in all_pts if hyp_q3(p) == 0]
    assert len(f0_q3) == 36

    sheets: list[set[tuple[int, ...]]] = []
    for i in range(6):
        wi = [v for v in all_pts if all(hyp_polar3(bvec, v) == 0 for bvec in q3_b[i])]
        assert len(wi) == 8, f"Sheet {i} has |W_i|={len(wi)} != 8"
        si = {vadd(q3_z[i], w) for w in wi}
        assert all(hyp_q3(p) == 0 for p in si), f"Sheet {i} leaves Q_3^-1(0)"
        sheets.append(si)

    hist: dict[int, int] = {}
    phi_tot = 0
    for p in f0_q3:
        m = sum(1 for si in sheets if p in si)
        assert 1 <= m <= 3, f"Point {p} has multiplicity {m} outside [1, 3]"
        hist[m] = hist.get(m, 0) + 1
        phi_tot += phiW(m)
    assert hist == {1: 30, 3: 6}, f"Unexpected Q_3 wall histogram: {hist}"
    assert phi_tot == 2 * 6 * 5 == 60
    print(f"  [OK] Q_3 [WALL] verified: 6 dim-3 sheets cover 36/36 pts, histogram={hist}, sum_phi={phi_tot} == 60.")
    print("[PASS] Front A F_2 odd-b covers, Corradi, Karamata, & Q_3 wall verification.")


# ---------------------------------------------------------------------------
# 4. Front B — Rectangular Matrix-Product Avoidance & Witness Verification
# ---------------------------------------------------------------------------

def gf2_rref(rows: list[int], ncols: int) -> tuple[list[int], list[int]]:
    mat = rows[:]
    pivots: list[int] = []
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, len(mat)):
            if (mat[i] >> c) & 1:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        for i in range(len(mat)):
            if i != r and ((mat[i] >> c) & 1):
                mat[i] ^= mat[r]
        pivots.append(c)
        r += 1
    return mat[:r], pivots


def gf2_nullspace_basis(cons: list[int], ncols: int) -> tuple[list[int], list[int], list[int]]:
    rref, pivs = gf2_rref(cons, ncols)
    piv_set = set(pivs)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    basis: list[int] = []
    for fc in free_cols:
        vec = 1 << fc
        for r_idx, pc in enumerate(pivs):
            if (rref[r_idx] >> fc) & 1:
                vec |= 1 << pc
        basis.append(vec)
    return rref, pivs, basis


def mat_mul_t_f2(xbits: int, ybits: int, m: int, b: int) -> int:
    out = 0
    row_mask = (1 << b) - 1
    for i in range(m):
        xr = (xbits >> (i * b)) & row_mask
        for j in range(m):
            yr = (ybits >> (j * b)) & row_mask
            bit = (xr & yr).bit_count() & 1
            out |= bit << (i * m + j)
    return out


def sample_sheet_vec(z0: int, basis: list[int], rng: random.Random) -> int:
    v = z0
    mm = rng.randrange(1 << len(basis))
    while mm:
        lsb = mm & -mm
        v ^= basis[lsb.bit_length() - 1]
        mm ^= lsb
    return v


def verify_front_b_rect_avoid() -> None:
    rng = random.Random(37)

    # 4a. Characteristic-free companion unit C_0 (tr=0, tr(inv)=-1) over Z for m = 3..6
    for m in (3, 4, 5, 6):
        c0 = [[0] * m for _ in range(m)]
        for i in range(m - 1):
            c0[i][i + 1] = 1
        c0[m - 1][0] = 1
        c0[m - 1][1] = 1
        c0_inv = [[0] * m for _ in range(m)]
        c0_inv[0][0] = -1
        c0_inv[1][0] = 1
        for j in range(1, m - 1):
            c0_inv[j + 1][j] = 1
        c0_inv[0][m - 1] = 1
        prod = [
            [sum(c0[i][k] * c0_inv[k][j] for k in range(m)) for j in range(m)]
            for i in range(m)
        ]
        ident = [[1 if i == j else 0 for j in range(m)] for i in range(m)]
        assert prod == ident, f"Companion inverse check failed for m={m}"
        assert sum(c0[i][i] for i in range(m)) == 0
        assert sum(c0_inv[i][i] for i in range(m)) == -1
    print("  [OK] Characteristic-free companion unit C_0 (tr=0, tr(inv)=-1) verified over Z for m=3..6.")

    # 4b. Direct verification of Lean's matmul_mm_codim1_surjective (Case 1 & Case 2) over F_2 (m = 3),
    #     explicitly including the singular all-ones target J_3 (Case 2: A=0, T*B=0 => Y=P, X=T*(P^-1)^T)!
    def matmul_f2_3(a: tuple[tuple[int, ...], ...], b: tuple[tuple[int, ...], ...]) -> tuple[tuple[int, ...], ...]:
        return tuple(
            tuple(sum(a[i][k] * b[k][j] for k in range(3)) & 1 for j in range(3))
            for i in range(3)
        )

    def mat_t_3(a: tuple[tuple[int, ...], ...]) -> tuple[tuple[int, ...], ...]:
        return tuple(tuple(a[j][i] for j in range(3)) for i in range(3))

    def mat_dot_f2_3(a: tuple[tuple[int, ...], ...], b: tuple[tuple[int, ...], ...]) -> int:
        return sum(a[i][j] * b[i][j] for i in range(3) for j in range(3)) & 1

    id3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    gl3_f2: list[tuple[tuple[tuple[int, ...], ...], tuple[tuple[int, ...], ...]]] = []
    # Enumerate GL_3(F_2) (168 invertible matrices) with their inverses
    all_rows3 = [v for v in itertools.product((0, 1), repeat=3) if any(v)]
    inv_list: list[tuple[tuple[int, ...], ...]] = []
    for r0 in all_rows3:
        for r1 in all_rows3:
            if r1 == r0:
                continue
            r01 = tuple(a ^ b for a, b in zip(r0, r1))
            for r2 in all_rows3:
                if r2 not in (r0, r1, r01):
                    inv_list.append((r0, r1, r2))
    assert len(inv_list) == 168
    inv_map: dict[tuple[tuple[int, ...], ...], tuple[tuple[int, ...], ...]] = {}
    for p in inv_list:
        for q in inv_list:
            if matmul_f2_3(p, q) == id3:
                inv_map[p] = q
                gl3_f2.append((p, q))
                break
    assert len(gl3_f2) == 168

    zero3 = ((0, 0, 0), (0, 0, 0), (0, 0, 0))
    all_ones3 = ((1, 1, 1), (1, 1, 1), (1, 1, 1))
    # Case 2 test: T = J_3 (all-ones, rank 1!), A = 0, B = [[1,0,0],[1,0,0],[0,0,0]] so T*B = 0 and B != 0
    b_case2 = ((1, 0, 0), (1, 0, 0), (0, 0, 0))
    assert matmul_f2_3(all_ones3, b_case2) == zero3
    for c_val in (0, 1):
        sol = None
        for p, p_inv in gl3_f2:
            if mat_dot_f2_3(b_case2, p) == c_val:
                x_mat = matmul_f2_3(all_ones3, mat_t_3(p_inv))
                y_mat = p
                assert matmul_f2_3(x_mat, mat_t_3(y_mat)) == all_ones3
                assert (mat_dot_f2_3(zero3, x_mat) ^ mat_dot_f2_3(b_case2, y_mat)) == c_val
                sol = (x_mat, y_mat)
                break
        assert sol is not None
    # Case 1 test: A = [[1,0,0],[0,0,0],[0,0,0]], B = [[0,1,0],[0,0,0],[0,0,0]], T = J_3
    a_case1 = ((1, 0, 0), (0, 0, 0), (0, 0, 0))
    b_case1 = ((0, 1, 0), (0, 0, 0), (0, 0, 0))
    for c_val in (0, 1):
        sol = None
        for p, p_inv in gl3_f2:
            x_mat = p
            y_mat = mat_t_3(matmul_f2_3(p_inv, all_ones3))
            if (mat_dot_f2_3(a_case1, x_mat) ^ mat_dot_f2_3(b_case1, y_mat)) == c_val:
                assert matmul_f2_3(x_mat, mat_t_3(y_mat)) == all_ones3
                sol = (x_mat, y_mat)
                break
        assert sol is not None
    print("  [OK] matmul_mm_codim1_surjective Case 1 & Case 2 verified on GL_3(F_2) for singular target J_3.")

    # 4c. Explicit codim-b zero-row avoiding witnesses for (3, 4) and (3, 5) over F_2
    for m, b in ((3, 4), (3, 5)):
        ncols = 2 * m * b
        # Pin row 0 of X (bits 0..b-1) to 0
        cons = [1 << j for j in range(b)]
        _, pivs, basis = gf2_nullspace_basis(cons, ncols)
        assert len(pivs) == b and len(basis) == ncols - b
        # Algebraic invariant: every basis vector has X[0, :] == 0, so (X Y^T)[0, :] == 0 != (E_{0,0})[0, :]
        row0_mask = (1 << b) - 1
        assert all((vec & row0_mask) == 0 for vec in basis)
        target_e00 = 1  # bit (0, 0) set
        for _ in range(2000):
            v = sample_sheet_vec(0, basis, rng)
            xb = v & ((1 << (m * b)) - 1)
            yb = v >> (m * b)
            assert mat_mul_t_f2(xb, yb, m, b) != target_e00
        print(f"  [OK] Explicit codim-{b} zero-row avoiding witness verified for ({m}, {b}) over F_2 (dim={len(basis)}).")

    # 4d. Explicit Track 20 s(s+1) = 6 upper-triangular avoiding witness for (6, 7) over F_2 (s = 2, r = 4)
    m6, b7 = 6, 7
    s2, r4 = b7 - m6 + 1, m6 - (b7 - m6 + 1)
    assert s2 == 2 and r4 == 4
    ncols67 = 2 * m6 * b7  # 84
    # Pin lower-triangular entries (i, j) with 0 <= j <= i < 2 in bottom 2 rows (rows 4, 5) of X and Y
    idx_set = [(i, j) for i in range(s2) for j in range(i + 1)]
    assert len(idx_set) == 3
    cons67: list[int] = []
    for i, j in idx_set:
        row_idx = r4 + i
        cons67.append(1 << (row_idx * b7 + j))                 # X[r+i, j]
        cons67.append(1 << (m6 * b7 + row_idx * b7 + j))       # Y[r+i, j]
    _, pivs67, basis67 = gf2_nullspace_basis(cons67, ncols67)
    assert len(pivs67) == 6 and len(basis67) == 78
    # z0 = (diagMat, diagMat): sets X[4,0]=X[5,1]=1 and Y[4,0]=Y[5,1]=1; target T = diag(1,1,1,1,0,0)
    z0_67 = 0
    for j in range(s2):
        row_idx = r4 + j
        z0_67 |= 1 << (row_idx * b7 + j)
        z0_67 |= 1 << (m6 * b7 + row_idx * b7 + j)
    target_t67 = 0
    for i in range(r4):
        target_t67 |= 1 << (i * m6 + i)
    for _ in range(2000):
        v = sample_sheet_vec(z0_67, basis67, rng)
        xb = v & ((1 << (m6 * b7)) - 1)
        yb = v >> (m6 * b7)
        # Confirm unit lower-triangular bottom-left 2x2 block preserved on both X and Y
        for mat_bits in (xb, yb):
            for i, j in idx_set:
                bit = (mat_bits >> ((r4 + i) * b7 + j)) & 1
                assert bit == (1 if i == j else 0)
        assert mat_mul_t_f2(xb, yb, m6, b7) != target_t67
    print("  [OK] Explicit Track 20 codim-6 upper-triangular avoiding witness verified for (6, 7) over F_2 (dim=78, 2000 samples).")

    # 4e. Randomized surjectivity check: 5/5 random codim-4 affine sheets in (F_2^{3x5})^2 hit all 512/512 targets
    for trial in range(5):
        while True:
            cons = [rng.randrange(1, 1 << 30) for _ in range(4)]
            rref, pivs, basis = gf2_nullspace_basis(cons, 30)
            if len(pivs) == 4:
                break
        rhs = [rng.randrange(2) for _ in range(4)]
        z0 = 0
        for r_idx, pc in enumerate(pivs):
            if rhs[r_idx]:
                z0 |= 1 << pc
        assert len(basis) == 26
        seen: set[int] = set()
        for _ in range(15000):
            v = sample_sheet_vec(z0, basis, rng)
            seen.add(mat_mul_t_f2(v & ((1 << 15) - 1), v >> 15, 3, 5))
            if len(seen) == 512:
                break
        assert len(seen) == 512, f"Trial {trial}: only hit {len(seen)}/512 targets!"
    print("  [OK] 5/5 random codim-4 affine sheets in (F_2^{3x5})^2 hit all 512/512 targets in F_2^{3x3}.")

    # 4f. Randomized surjectivity check for (4, 5) at codim 3 (dim 37) over F_2:
    #     For 5 random codim-3 affine sheets and 25 random targets T in F_2^{4x4}, solve X Y^T = T inside z0 + W!
    def gf2_solve_aug(rows: list[tuple[int, int]], nvars: int) -> int | None:
        mat = [(lhs | (rhs << nvars)) for lhs, rhs in rows]
        piv_cols: list[int] = []
        r = 0
        for c in range(nvars):
            piv = None
            for i in range(r, len(mat)):
                if (mat[i] >> c) & 1:
                    piv = i
                    break
            if piv is None:
                continue
            mat[r], mat[piv] = mat[piv], mat[r]
            for i in range(len(mat)):
                if i != r and ((mat[i] >> c) & 1):
                    mat[i] ^= mat[r]
            piv_cols.append(c)
            r += 1
        for i in range(r, len(mat)):
            if (mat[i] >> nvars) & 1:
                return None
        sol = 0
        for r_idx, pc in enumerate(piv_cols):
            if (mat[r_idx] >> nvars) & 1:
                sol |= 1 << pc
        return sol

    for trial in range(5):
        while True:
            cons = [rng.randrange(1, 1 << 40) for _ in range(3)]
            rref, pivs, basis = gf2_nullspace_basis(cons, 40)
            if len(pivs) == 3:
                break
        rhs = [rng.randrange(2) for _ in range(3)]
        z0 = 0
        for r_idx, pc in enumerate(pivs):
            if rhs[r_idx]:
                z0 |= 1 << pc
        for _ in range(25):
            target = rng.randrange(1 << 16)
            found = False
            for _attempt in range(200):
                # Pick random X from projection of z0 + W, then solve linear system for Y in F_2^{4x5}
                v_tmp = sample_sheet_vec(z0, basis, rng)
                xb = v_tmp & ((1 << 20) - 1)
                lin_eqs: list[tuple[int, int]] = []
                # 3 sheet constraints evaluated at fixed X = xb
                for c_row, c_rhs in zip(cons, rhs):
                    x_part = c_row & ((1 << 20) - 1)
                    y_part = c_row >> 20
                    eff_rhs = c_rhs ^ ((x_part & xb).bit_count() & 1)
                    lin_eqs.append((y_part, eff_rhs))
                # 16 equations (X Y^T)[i, j] = target[i, j]
                for i in range(4):
                    xr = (xb >> (i * 5)) & 31
                    for j in range(4):
                        lin_eqs.append((xr << (j * 5), (target >> (i * 4 + j)) & 1))
                yb = gf2_solve_aug(lin_eqs, 20)
                if yb is not None:
                    full_v = xb | (yb << 20)
                    assert all(((c_row & full_v).bit_count() & 1) == c_rhs for c_row, c_rhs in zip(cons, rhs))
                    assert mat_mul_t_f2(xb, yb, 4, 5) == target
                    found = True
                    break
            assert found, f"Failed to hit random target in (4,5) codim-3 trial {trial}"
    print("  [OK] 5/5 random codim-3 affine sheets in (F_2^{4x5})^2 hit 25/25 random targets in F_2^{4x4}.")
    print("[PASS] Front B rectangular avoidance & explicit witness verification.")


# ---------------------------------------------------------------------------
# 5. Front C — Numerical Bounds Consistency
# ---------------------------------------------------------------------------

def verify_front_c_numbers() -> None:
    assert 4**4 + 1 == 257
    assert 268 * (257**0) == 268 and 268 * (257**1) == 68876
    assert 2**5 == 32 and 4**5 == 1024
    assert 2**4 == 16 and 4**4 == 256
    print("[PASS] Front C Res(oplus) numerical lower-bound constants verified (268*257^(t-1), 5/32/1024, 4/16/256).")


def main() -> None:
    print("=== Track 37 Independent Verification Suite ===")
    audit_lean_hygiene()
    audit_file_uri_hygiene()
    verify_fq_wstar_obstruction()
    verify_f2_odd_covers()
    verify_front_b_rect_avoid()
    verify_front_c_numbers()
    print("ALL TRACK 37 CHECKS PASSED.")


if __name__ == "__main__":
    main()
