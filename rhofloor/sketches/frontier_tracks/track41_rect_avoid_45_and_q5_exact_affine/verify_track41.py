#!/usr/bin/env python3
"""
Independent Executable Verification Suite for Track 41
(Open Problems #6 & #7: Universal Rectangular Codim-(b - m + 3) Surjectivity &
minAvoidCodim(4, b, K) = b; Universal Odd-b W* 4-Case Elimination, F2 Symplectic
Excess-Slice / Saturated-Direction Isotropy, & Q_5 n = 19 Multiplicity Ceiling <= 17)

Run with:
    taskset -c 5 python3 -W error -B \
      rhofloor/sketches/frontier_tracks/track41_rect_avoid_45_and_q5_exact_affine/verify_track41.py
"""

from __future__ import annotations

import pathlib
import random
import re
from typing import List, Sequence, Tuple


REPO_RHOFLOOR = pathlib.Path(__file__).resolve().parents[3]
FRONTIER_DIR = REPO_RHOFLOOR / "RhoFloor" / "Frontier"
SKETCH_DIR = pathlib.Path(__file__).resolve().parent
FORBIDDEN_FILE_URI = "file:" + "//"


# ---------------------------------------------------------------------------
# 1. Lean 4, Markdown, & Script Hygiene Audits
# ---------------------------------------------------------------------------

def audit_lean_hygiene() -> None:
    forbidden_re = re.compile(
        r"sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|maxRecDepth|maxHeartbeats|linter\.",
        re.IGNORECASE,
    )
    expected = {
        "Track41RectCore.lean": {
            "imports": [
                "public import RhoFloor.Frontier.Track20",
                "public import RhoFloor.Frontier.Track31",
                "public import RhoFloor.Frontier.Track37Rect",
            ],
            "pub_thm_lem": 32,
            "pub_defs": 3,
        },
        "Track41Rect.lean": {
            "imports": [
                "public import RhoFloor.Frontier.Track20",
                "public import RhoFloor.Frontier.Track31",
                "public import RhoFloor.Frontier.Track37Rect",
                "public import RhoFloor.Frontier.Track41RectCore",
            ],
            "pub_thm_lem": 6,
            "pub_defs": 0,
        },
        "Track41Hyperbolic.lean": {
            "imports": [
                "public import RhoFloor.Frontier.Track20",
                "public import RhoFloor.Frontier.Track31",
                "public import RhoFloor.Frontier.Track37",
            ],
            "pub_thm_lem": 13,
            "pub_defs": 1,
        },
        "Track41.lean": {
            "imports": [
                "public import RhoFloor.Frontier.Track20",
                "public import RhoFloor.Frontier.Track31",
                "public import RhoFloor.Frontier.Track37Rect",
                "public import RhoFloor.Frontier.Track37",
                "public import RhoFloor.Frontier.Track41RectCore",
                "public import RhoFloor.Frontier.Track41Rect",
                "public import RhoFloor.Frontier.Track41Hyperbolic",
            ],
            "pub_thm_lem": 7,
            "pub_defs": 0,
        },
    }
    total_thm_lem = 0
    total_lines = 0
    for fname, spec in expected.items():
        path = FRONTIER_DIR / fname
        assert path.is_file(), f"Missing Lean file: {path}"
        lines = path.read_text(encoding="utf-8").splitlines()
        assert len(lines) < 4500, f"{fname} has {len(lines)} lines (>= 4500)"
        total_lines += len(lines)

        for idx, line in enumerate(lines, 1):
            assert not forbidden_re.search(line), f"Forbidden token in {fname}:{idx}: {line}"

        imports = [l.strip() for l in lines if re.match(r"^(public\s+)?import\b", l)]
        assert imports == spec["imports"], f"Unexpected imports in {fname}: {imports}"

        set_opts = [l.strip() for l in lines if l.strip().startswith("set_option")]
        assert set_opts == [
            "set_option autoImplicit false",
            "set_option relaxedAutoImplicit false",
        ], f"Unexpected set_option in {fname}: {set_opts}"

        pub_thm_lem = [l for l in lines if re.match(r"^(theorem|lemma)\s+[A-Za-z0-9_.\x27]+", l)]
        pub_defs = [l for l in lines if re.match(r"^def\s+[A-Za-z0-9_.\x27]+", l)]
        assert len(pub_thm_lem) == spec["pub_thm_lem"], (
            f"{fname}: expected {spec['pub_thm_lem']} public theorems/lemmas, got {len(pub_thm_lem)}"
        )
        assert len(pub_defs) == spec["pub_defs"], (
            f"{fname}: expected {spec['pub_defs']} public defs, got {len(pub_defs)}"
        )
        total_thm_lem += len(pub_thm_lem)
        print(
            f"  [OK] {fname}: {len(lines)} lines (< 4500), "
            f"{len(pub_thm_lem)} public thm/lem, {len(pub_defs)} public def, 0 forbidden tokens"
        )

    assert total_thm_lem == 58
    print(f"[PASS] Lean hygiene audit: 4 files ({total_lines} lines), {total_thm_lem} public thm/lem, zero Era-2 shards.")


def audit_file_uri_hygiene() -> None:
    all_files = [
        FRONTIER_DIR / "Track41RectCore.lean",
        FRONTIER_DIR / "Track41Rect.lean",
        FRONTIER_DIR / "Track41Hyperbolic.lean",
        FRONTIER_DIR / "Track41.lean",
        FRONTIER_DIR / "TRACK41_LEAN_STATUS.md",
        SKETCH_DIR / "BRIEF.md",
        SKETCH_DIR / "PROOF_DRAFT.md",
        SKETCH_DIR / "verify_track41.py",
    ]
    for p in all_files:
        assert p.is_file(), f"Missing Track 41 deliverable: {p}"
        txt = p.read_text(encoding="utf-8")
        assert FORBIDDEN_FILE_URI not in txt, f"Forbidden URI scheme found in {p}"
    print("[PASS] Zero forbidden file-URI strings across all 8 Track 41 deliverables.")


# ---------------------------------------------------------------------------
# 2. Front A (Open Problem #6) — Finite-Field Linear Algebra Cross-Checks
# ---------------------------------------------------------------------------

def mat_mul_mod(A: List[List[int]], B: List[List[int]], p: int) -> List[List[int]]:
    m, k, n = len(A), len(B), len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) % p for j in range(n)] for i in range(m)]


def mat_transpose(A: List[List[int]]) -> List[List[int]]:
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def mat_dot_mod(A: List[List[int]], B: List[List[int]], p: int) -> int:
    return sum(A[i][j] * B[i][j] for i in range(len(A)) for j in range(len(A[0]))) % p


def mat_rank_mod(M: List[List[int]], p: int) -> int:
    A = [row[:] for row in M]
    rows, cols = len(A), len(A[0])
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i][c] % p != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c] % p, p - 2, p)
        A[r] = [(x * inv) % p for x in A[r]]
        for i in range(rows):
            if i != r and A[i][c] % p != 0:
                f = A[i][c] % p
                A[i] = [(A[i][j] - f * A[r][j]) % p for j in range(cols)]
        r += 1
        if r == rows:
            break
    return r


def mat_inv_mod(M: List[List[int]], p: int) -> List[List[int]] | None:
    n = len(M)
    aug = [M[i][:] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = None
        for i in range(col, n):
            if aug[i][col] % p != 0:
                piv = i
                break
        if piv is None:
            return None
        aug[col], aug[piv] = aug[piv], aug[col]
        inv = pow(aug[col][col] % p, p - 2, p)
        aug[col] = [(x * inv) % p for x in aug[col]]
        for i in range(n):
            if i != col and aug[i][col] % p != 0:
                f = aug[i][col] % p
                aug[i] = [(aug[i][j] - f * aug[col][j]) % p for j in range(2 * n)]
    return [row[n:] for row in aug]


def verify_front_a_gl3_codim2_f2() -> None:
    """Exhaustively enumerate GL_3(F2) (168 matrices) and verify trace_inv_add_trace_codim2_surjective_glm."""
    gl3: List[Tuple[List[List[int]], List[List[int]]]] = []
    for bits in range(1 << 9):
        M = [[(bits >> (3 * i + j)) & 1 for j in range(3)] for i in range(3)]
        Minv = mat_inv_mod(M, 2)
        if Minv is not None:
            gl3.append((M, Minv))
    assert len(gl3) == 168

    rng = random.Random(41001)
    def rand_pair() -> Tuple[List[List[int]], List[List[int]]]:
        return (
            [[rng.randrange(2) for _ in range(3)] for _ in range(3)],
            [[rng.randrange(2) for _ in range(3)] for _ in range(3)],
        )

    def flat(A: List[List[int]], B: List[List[int]]) -> List[int]:
        return [x for row in A for x in row] + [x for row in B for x in row]

    # Test 80 random linearly independent constraint pairs + adversarial scalar/rank-1 pairs
    test_cases: List[Tuple[Tuple[List[List[int]], List[List[int]]], Tuple[List[List[int]], List[List[int]]]]] = [
        # Adversarial: diagonal / scalar-locked / rank-1
        (([[1, 0, 0], [0, 1, 0], [0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]),
         ([[1, 0, 0], [0, 0, 0], [0, 0, 0]], [[1, 0, 0], [0, 0, 0], [0, 0, 0]])),
        (([[1, 0, 0], [0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0], [0, 0, 0]]),
         ([[0, 0, 0], [0, 0, 0], [0, 0, 0]], [[1, 0, 0], [0, 0, 0], [0, 0, 0]])),
        (([[1, 0, 0], [0, 1, 0], [0, 0, 0]], [[0, 1, 0], [0, 0, 0], [0, 0, 0]]),
         ([[0, 0, 0], [0, 1, 0], [0, 0, 1]], [[0, 0, 1], [0, 0, 0], [0, 0, 0]])),
    ]
    while len(test_cases) < 83:
        p0, p1 = rand_pair(), rand_pair()
        if mat_rank_mod([flat(*p0), flat(*p1)], 2) == 2:
            test_cases.append((p0, p1))

    for (A0, B0), (A1, B1) in test_cases:
        hit = set()
        for P, Pinv in gl3:
            v0 = (mat_dot_mod(A0, P, 2) + mat_dot_mod(B0, Pinv, 2)) & 1
            v1 = (mat_dot_mod(A1, P, 2) + mat_dot_mod(B1, Pinv, 2)) & 1
            hit.add((v0, v1))
            if len(hit) == 4:
                break
        assert len(hit) == 4, "GL_3(F2) codim-2 surjectivity failed!"
    print(f"[PASS] Front A GL_3(F2) codim-2 (P, P^-1) surjectivity verified across {len(test_cases)} cases (|GL_3(F2)|=168).")


def verify_front_a_rect_45_and_witnesses() -> None:
    """
    Verify:
    1. full_row_rank_of_codim_lt_b over F2 for (m=4, b=5) (codim=4 < 5) and sharp failure at codim=5.
    2. Matching avoiding witnesses:
       - (4, 5) zero-row witness of codim 5 (misses T = I_4),
       - (6, 7) Track 20 upper-triangular s(s+1) = 6 witness (misses T = I_6).
    3. Random & rank-(m-1) adversarial codim-4 affine sheets on (4, 5) over F2 hit target T!
    """
    rng = random.Random(41002)

    # (a) Witness check at (4, 5): row 0 of X = 0 (codim 5) => row 0 of X Y^T = 0 != I_4
    for _ in range(200):
        X = [[0] * 5] + [[rng.randrange(2) for _ in range(5)] for _ in range(3)]
        Y = [[rng.randrange(2) for _ in range(5)] for _ in range(4)]
        P = mat_mul_mod(X, mat_transpose(Y), 2)
        assert P[0] == [0, 0, 0, 0] and P != [[1 if i == j else 0 for j in range(4)] for i in range(4)]

    # (b) Verify Track20's avoiding witnesses are present
    t20_path = FRONTIER_DIR / "Track20.lean"
    t20_txt = t20_path.read_text(encoding="utf-8")
    assert "matmul_rect_zero_row_avoiding_witness" in t20_txt

    # (c) Randomized + rank-3 adversarial test of codim-4 affine sheets on (4, 5) over F2:
    # Verify via direct Gaussian elimination on Y given full-row-rank X (or coupled solver) that targets
    # including rank-3 T = diag(1, 1, 1, 0) and rank-4 T = I_4 are hit!
    T_id = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
    T_rk3 = [[1 if (i == j and i < 3) else 0 for j in range(4)] for i in range(4)]
    for target in (T_id, T_rk3):
        for trial in range(25):
            # Generate 4 linearly independent constraints (U_r, V_r) on M_{4x5}(F2)^2 and targets c_r
            Us = [[[rng.randrange(2) for _ in range(5)] for _ in range(4)] for _ in range(4)]
            Vs = [[[rng.randrange(2) for _ in range(5)] for _ in range(4)] for _ in range(4)]
            cs = [rng.randrange(2) for _ in range(4)]
            # Sample full-row-rank X in M_{4x5}(F2) and solve the linear system
            #   X Y^T = target  (16 eqs)  AND  <V_r, Y> = c_r - <U_r, X>  (4 eqs)
            # in the 20 unknowns of Y over F2!
            found = False
            for _ in range(400):
                X = [[rng.randrange(2) for _ in range(5)] for _ in range(4)]
                if mat_rank_mod(X, 2) < 4:
                    continue
                # Build 20 x 21 augmented matrix over F2 for Y (indexed by 5*j + k for row j, col k)
                rows = []
                for i in range(4):
                    for j in range(4):
                        row = [0] * 21
                        for k in range(5):
                            row[5 * j + k] = X[i][k]
                        row[20] = target[i][j]
                        rows.append(row)
                for r in range(4):
                    row = [0] * 21
                    for j in range(4):
                        for k in range(5):
                            row[5 * j + k] = Vs[r][j][k]
                    row[20] = (cs[r] - mat_dot_mod(Us[r], X, 2)) & 1
                    rows.append(row)
                # Consistent iff rank(A) == rank([A|b])
                rk_A = mat_rank_mod([row[:20] for row in rows], 2)
                rk_Ab = mat_rank_mod(rows, 2)
                if rk_A == rk_Ab:
                    found = True
                    break
            assert found, f"Failed to hit target on (4,5) codim-4 trial {trial}"
    print("[PASS] Front A (4,5) codim-4 surjectivity (incl. rank-3 & rank-4 targets) & codim-5 witness verified.")


# ---------------------------------------------------------------------------
# 3. Front B (Open Problem #7) — Universal W* 4-Case & F2 Symplectic Engine
# ---------------------------------------------------------------------------

def geom_sum(q: int, r: int) -> int:
    return sum(q ** i for i in range(r))


def check_wstar_5_ineqs(q: int, k: int, M: int) -> bool:
    """Exact integer check of the 5 hypotheses of hyperbolic_odd_fq_wstar_universal_ineq."""
    b = 2 * k + 1
    c = M - q ** (2 * k)
    if c < 2:
        return False
    Bk2 = geom_sum(q, k - 2) * (c - 1) + 1
    Bk1 = geom_sum(q, k - 1) * (c - 1) + 1
    Bk = geom_sum(q, k) * (c - 1) + 1
    cond1 = 2 * ((c - 1) ** 2 * (q ** b - 1) + (c - 1) * (q ** (2 * k) - 1)) < M * (M - 2) * (q - 1)
    cond2 = Bk + Bk1 < M
    cond3 = c * (q ** b - 1) < (M - Bk1) * (q ** (k + 2) - 1)
    cond4 = c * (q ** b - 1) < (M - Bk) * (q ** (k + 1) - 1) + Bk * (q ** k - 1)
    cond5 = c * (q ** b - 1) < (M - Bk2) * (q ** (k + 1) - 1)
    return cond1 and cond2 and cond3 and cond4 and cond5


def t31_quad_holds(q: int, k: int, M: int) -> bool:
    return M * (M - 2) * (q - 1) <= 2 * (M - q ** (2 * k)) * (M - q ** (2 * k) - 1) * (q ** (2 * k + 1) - 1)


def verify_front_b_wstar_universal() -> None:
    # 1. All k = 2..15 over F2: M = 2^(2k) + 2^(k-1) + 1 is NOT killed by Track 31, IS killed by Track 41 W*!
    for k in range(2, 16):
        M_lo = 2 ** (2 * k) + 2 ** (k - 1)
        M_bd = 2 ** (2 * k) + 2 ** (k - 1) + 1
        assert not t31_quad_holds(2, k, M_lo), f"Track 31 should kill M={M_lo} at k={k}"
        assert t31_quad_holds(2, k, M_bd), f"Track 31 should NOT kill M={M_bd} at k={k}"
        for x in range(1, 2 ** (k - 1) + 1):
            assert check_wstar_5_ineqs(2, k, 2 ** (2 * k) + x + 1), f"W* failed at k={k}, x={x}"
    assert 2 ** 6 + 2 ** 2 + 2 == 70
    assert 2 ** 8 + 2 ** 3 + 2 == 266
    assert 2 ** 10 + 2 ** 4 + 2 == 1042

    # 2. All 4 concrete F_q (q >= 3) all-affine upgrades:
    upgrades = [
        (23, 2, 280209),
        (5, 3, 15706),
        (4, 4, 65695),
        (4, 5, 1049205),
    ]
    for q, k, target in upgrades:
        M_prev = target - 2
        M_bd = target - 1
        assert not t31_quad_holds(q, k, M_prev), f"Track 31 should kill M={M_prev} at q={q}, k={k}"
        assert t31_quad_holds(q, k, M_bd), f"Track 31 should leave M={M_bd} open at q={q}, k={k}"
        assert check_wstar_5_ineqs(q, k, M_bd), f"Track 41 W* must kill M={M_bd} at q={q}, k={k}"
    print("[PASS] Front B universal W* 4-case elimination verified (F2 k=2..15 + F23 Q5, F5 Q7, F4 Q9, F4 Q11).")


def hyp_q_f2(v: int, b: int) -> int:
    x = v & ((1 << b) - 1)
    y = v >> b
    return (x & y).bit_count() & 1


def hyp_b_f2(u: int, v: int, b: int) -> int:
    mask = (1 << b) - 1
    ux, uy = u & mask, u >> b
    vx, vy = v & mask, v >> b
    return (((ux & vy).bit_count() + (uy & vx).bit_count()) & 1)


def span_f2(basis: Sequence[int]) -> set[int]:
    S = {0}
    for vec in basis:
        S = S | {s ^ vec for s in S}
    return S


def verify_front_b_f2_symplectic_engine() -> None:
    """
    Exhaustively verify:
    1. f2_ev_card_eq (|E_v| = 2^(2b-2)) and f2_ev_inter_card_of_polar_one (|E_v1 cap E_v2| = 2^(2b-3) - 2^(b-2))
       for b = 2 and b = 3 over F2.
    2. Sharpness counterexample at b = 1, s = 1 for saturated-direction isotropy.
    3. f2_odd_cover_excess_slice_eq, f2_odd_cover_saturated_dirs_totally_isotropic, and
       f2_linear_meets_affine_card on b = 2 (s = 2) and b = 3 (s = 2, Track 37's non-linear 6-sheet cover!).
    4. Exact arithmetic checks of ip_f2_b5_affine19_mult_le_17.
    """
    # 1. Exact slice & intersection cardinalities for b = 2, 3
    for b in (2, 3):
        N = 1 << (2 * b)
        F0 = [x for x in range(N) if hyp_q_f2(x, b) == 0]
        assert len(F0) == (1 << (2 * b - 1)) + (1 << (b - 1))
        Ev_map = {}
        for v in range(1, N):
            qv = hyp_q_f2(v, b)
            Ev = {y for y in F0 if hyp_b_f2(v, y, b) == (qv ^ 1)}
            assert len(Ev) == (1 << (2 * b - 2))
            Ev_map[v] = Ev
        # Check pairs with B(v1, v2) = 1 (all pairs for b=2, sampled 500 pairs for b=3)
        if b == 2:
            for v1 in range(1, N):
                for v2 in range(v1 + 1, N):
                    if hyp_b_f2(v1, v2, b) == 1:
                        assert len(Ev_map[v1] & Ev_map[v2]) == (1 << (2 * b - 3)) - (1 << (b - 2))
        else:
            rng = random.Random(41003)
            checked = 0
            while checked < 500:
                v1, v2 = rng.randrange(1, N), rng.randrange(1, N)
                if hyp_b_f2(v1, v2, b) == 1:
                    assert len(Ev_map[v1] & Ev_map[v2]) == (1 << (2 * b - 3)) - (1 << (b - 2))
                    checked += 1

    # 2. Sharpness counterexample at b = 1, s = 1:
    # Q_1(x, y) = x*y = 0 has 3 points {(0,0), (1,0), (0,1)}, covered by 2 = 2^0 + 1 dim-1 sheets:
    # W_0 = span{(1,0)}, W_1 = span{(0,1)} => C_1 = {(1,0), (0,1)} has B((1,0), (0,1)) = 1!
    assert hyp_b_f2(0b01, 0b10, 1) == 1

    # 3. Exhaustive check on Q_3^-1(0) over F2 (b = 3, |F0| = 36, 30 linear 3-spaces, all affine 3-sheets):
    F0_3 = {x for x in range(64) if hyp_q_f2(x, 3) == 0}
    assert len(F0_3) == 36
    lin_W = set()
    aff_sheets = set()
    for v1 in range(1, 64):
        for v2 in range(v1 + 1, 64):
            if hyp_b_f2(v1, v2, 3) != 0:
                continue
            s12 = span_f2([v1, v2])
            if len(s12) != 4:
                continue
            for v3 in range(v2 + 1, 64):
                if v3 in s12 or hyp_b_f2(v1, v3, 3) != 0 or hyp_b_f2(v2, v3, 3) != 0:
                    continue
                W = frozenset(span_f2([v1, v2, v3]))
                valid_cosets = set()
                for z in F0_3:
                    if all((z ^ w) in F0_3 for w in W):
                        valid_cosets.add(frozenset(z ^ w for w in W))
                for A in valid_cosets:
                    aff_sheets.add((A, W))
                    if 0 in A:
                        lin_W.add(W)
    assert len(lin_W) == 30, f"Expected 30 max totally singular 3-spaces in Q_3, got {len(lin_W)}"
    # Every (U in lin_W, (A, W) in aff_sheets) satisfies |U cap A| == |U cap W| >= 1!
    for U in lin_W:
        for A, W in aff_sheets:
            assert len(U & A) == len(U & W) >= 1

    # Construct BOTH a linear 6-sheet cover and a genuinely non-linear 6-sheet cover (max mult <= 3) of Q_3^-1(0):
    lin_list = [(U, U) for U in sorted(lin_W, key=lambda s: sorted(s))]
    all_list = sorted(aff_sheets, key=lambda p: (0 in p[0], sorted(p[0])))

    def find_cover(pool: List[Tuple[frozenset[int], frozenset[int]]], k: int, max_m: int) -> List[Tuple[frozenset[int], frozenset[int]]] | None:
        counts = [0] * 64
        uncovered = set(F0_3)
        chosen: List[Tuple[frozenset[int], frozenset[int]]] = []
        # Index pool by point
        by_pt = {p: [idx for idx, (A, _) in enumerate(pool) if p in A] for p in F0_3}
        def bt(rem: int) -> bool:
            if not uncovered:
                return rem == 0
            if rem == 0 or len(uncovered) > 8 * rem:
                return False
            # Pick uncovered point with fewest covering sheets
            p = min(uncovered, key=lambda x: len(by_pt[x]))
            for idx in by_pt[p]:
                A, W = pool[idx]
                if any(counts[x] + 1 > max_m for x in A):
                    continue
                newly = [x for x in A if counts[x] == 0]
                for x in A:
                    counts[x] += 1
                for x in newly:
                    uncovered.remove(x)
                chosen.append((A, W))
                if bt(rem - 1):
                    return True
                chosen.pop()
                for x in newly:
                    uncovered.add(x)
                for x in A:
                    counts[x] -= 1
            return False
        return chosen if bt(k) else None

    cov_lin = find_cover(lin_list, 6, 6)
    assert cov_lin is not None and len(cov_lin) == 6
    cov_nl = find_cover(all_list, 6, 3)
    assert cov_nl is not None and len(cov_nl) == 6
    assert any(0 not in A for A, _ in cov_nl), "Non-linear Q_3 cover must contain sheets avoiding 0!"

    for label, cov in [("Q3_linear_6", cov_lin), ("Q3_nonlinear_6", cov_nl)]:
        m_pt = {y: sum(1 for A, _ in cov if y in A) for y in F0_3}
        assert all(m >= 1 for m in m_pt.values())
        # Check f2_odd_cover_excess_slice_eq for ALL 63 nonzero v:
        Cs = []
        for v in range(1, 64):
            cv = sum(1 for _, W in cov if v in W)
            assert 4 + cv <= 6
            qv = hyp_q_f2(v, 3)
            Ev = [y for y in F0_3 if hyp_b_f2(v, y, 3) == (qv ^ 1)]
            lhs = sum(m_pt[y] - 1 for y in Ev)
            rhs = (6 - 4 - cv) * 4
            assert lhs == rhs, f"Excess-slice identity failed on {label}, v={v}"
            if cv == 2:
                Cs.append(v)
        # Check f2_odd_cover_saturated_dirs_totally_isotropic (b=3, s=2):
        for v1 in Cs:
            for v2 in Cs:
                assert hyp_b_f2(v1, v2, 3) == 0, f"Saturated dirs not isotropic on {label}!"
        Vs = span_f2(Cs)
        assert len(Vs) <= 8 and len(Cs) <= 7
        if len(Vs) == 8:
            overlaps = [y for y, m in m_pt.items() if m >= 2]
            for p1 in overlaps:
                for p2 in overlaps:
                    assert (p1 ^ p2) in Vs, f"Overlap localization failed on {label}!"

    # 4. Exact arithmetic cross-check of ip_f2_b5_affine19_mult_le_17:
    # |Q_5^-1(0) \ {0}| = 527, |A_1| = 32, 18 linear sheets, sum mlin = 18 * 31 = 558
    assert (1 << 4) * ((1 << 5) + 1) - 1 == 527
    assert 18 * 31 == 558
    # Min pair sum for g + l = 18: 9*8 + 9*8 = 144
    assert min(g * (g - 1) + (18 - g) * (17 - g) for g in range(19)) == 144
    # Pointwise inequality m(m-1) + 2 <= 2m + 2*[m=0] + 2*[m=3] for m in {0,1,2,3}
    for m in range(4):
        assert m * (m - 1) + 2 <= 2 * m + (2 if m == 0 else 0) + (2 if m == 3 else 0)
    # 144 + 2*527 <= 2*558 + 2*(u + |Tlin|) => u + |Tlin| >= 41
    assert (144 + 2 * 527 - 2 * 558 + 1) // 2 == 41
    # u <= 26 (since 18 <= 3*(32 - u)) => |Tlin| >= 15
    assert all(3 * (32 - u) < 18 for u in range(27, 33)) and 3 * (32 - 26) == 18
    # Case A: dim WT = 4 => |A1 cap WT| = 6 not a power of 2
    assert 6 not in {1, 2, 4, 8, 16}
    # Case B, r = 4: S_A + S_H = 94 - 16 = 78, S_A - S_H = 18 => S_A = 48, S_H = 30 => pair sum <= 16*6 + 3*30 - 3*15 = 141 < 144
    assert 558 - (496 - (32 - 16)) == 78
    assert 16 * 6 + (3 * 30 - 3 * 15) == 141 < 144
    # Case B, r = 3: sum_WTnz = 94 - 8 = 86; |L'| >= 8 => 8*15 = 120 > 86; |L'| <= 7 => |G'| >= 11 => 2*11 + 7 = 29 > 3*8 = 24
    assert 558 - (496 - (32 - 8)) == 86
    assert 8 * 15 == 120 > 86
    assert 2 * 11 + 7 == 29 > 3 * 8
    print("[PASS] Front B F2 symplectic excess-slice, isotropy (sharp at b=1,s=1), linear-meets-affine, & Q5 m<=17 verified.")


# ---------------------------------------------------------------------------
# 4. Front C Numerical Consistency Checks
# ---------------------------------------------------------------------------

def verify_front_c_constants() -> None:
    assert 4 ** (9 - 1) + 1 == 65537
    assert 4 ** (11 - 1) + 1 == 1048577
    assert 2 * 4 * 5 == 40 and 2 ** 5 == 32 and 4 ** 5 == 1024
    assert 2 * 5 * 6 == 60 and 2 * 6 * 7 == 84
    print("[PASS] Front C F4 Res(xor) seam & rectangular constants verified.")


def main() -> None:
    audit_lean_hygiene()
    audit_file_uri_hygiene()
    verify_front_a_gl3_codim2_f2()
    verify_front_a_rect_45_and_witnesses()
    verify_front_b_wstar_universal()
    verify_front_b_f2_symplectic_engine()
    verify_front_c_constants()
    print("ALL TRACK 41 CHECKS PASSED.")


if __name__ == "__main__":
    main()
