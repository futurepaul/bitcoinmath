"""Independent computational audit for Track 25:
Unrestricted MC(GF(2^n)) >= 2n + 1 (n >= 5) and >= 2n (n >= 3)
via analytic helper-sharing and simultaneous-flip averaging.
"""
from collections import Counter
from fractions import Fraction
from itertools import product


def popcount(x: int) -> int:
    return x.bit_count()


def gf2_rank(vecs) -> int:
    basis = []
    for v in vecs:
        x = v
        for b in basis:
            if (x ^ b) < x:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


def gf2_in_span(vec: int, vecs) -> bool:
    basis = []
    for v in vecs:
        x = v
        for b in basis:
            if (x ^ b) < x:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    x = vec
    for b in basis:
        if (x ^ b) < x:
            x ^= b
    return x == 0


def subspaces_dim_le_2(n: int):
    """Canonical pairs (u, v) generating subspaces of F_2^n of dim <= 2."""
    yield (0, 0)
    for a in range(1, 1 << n):
        yield (a, 0)
        for b in range(a + 1, 1 << n):
            if b < (a ^ b):
                yield (a, b)


def eval_backward_exact(helpers_uv, c: int, uT: int, vT: int):
    """Exact distribution of missing mask Y via backward recursion."""
    h = len(helpers_uv)
    full = (1 << h) - 1
    # DP over rows: rows[s] = Counter of used mask U starting from active mask s
    # scaled by 4^h
    rows = [Counter({0: 1})]
    for j, (u, v) in enumerate(helpers_uv):
        old = rows
        # If bit j is 0, multiply counts by 4 (4 choices of (lam_j, mu_j))
        rows = [Counter({t: 4 * cnt for t, cnt in row.items()}) for row in old]
        z_opts = (0, u, v, u ^ v)
        for s in range(1 << j):
            row = Counter()
            for z in z_opts:
                for t, cnt in old[s ^ z].items():
                    row[t | (1 << j)] += cnt
            rows.append(row)
    # Terminal step: 4 choices of (lam_T, mu_T)
    miss = Counter()
    for zT in (0, uT, vT, uT ^ vT):
        s = c ^ zT
        for used, cnt in rows[s].items():
            miss[full ^ used] += cnt
    return miss, 4 ** (h + 1)


def formula_miss_dist(helpers_uv, c: int, uT: int, vT: int):
    """Key Count formula: P(Y = y) = 2^{-r_y} if y + 1 + c in im M_y else 0."""
    h = len(helpers_uv)
    full = (1 << h) - 1
    dist = {}
    for y in range(1 << h):
        cols = [uT, vT]
        for j, (u, v) in enumerate(helpers_uv):
            if not ((y >> j) & 1):
                cols.append(u)
                cols.append(v)
        target = y ^ full ^ c
        if gf2_in_span(target, cols):
            ry = gf2_rank(cols)
            dist[y] = Fraction(1, 1 << ry)
    return dist


def audit_key_count_formula():
    """Verify Key Count formula equals exact backward recursion on all h=3 cases."""
    h = 3
    checked = 0
    for helpers in product(*(subspaces_dim_le_2(j) for j in range(h))):
        for uT, vT in subspaces_dim_le_2(h):
            for c in range(1 << h):
                miss, denom = eval_backward_exact(helpers, c, uT, vT)
                exact = {y: Fraction(cnt, denom) for y, cnt in miss.items() if cnt}
                form = formula_miss_dist(helpers, c, uT, vT)
                assert exact == form, f"Mismatch at {helpers}, {c}, {uT}, {vT}"
                assert sum(form.values()) == 1
                checked += 1
    print(f"[PASS] Key Count formula verified against exact recursion on {checked} h=3 circuits")


def transitions(helpers_uv):
    """Transition table: rows[s] maps used mask U -> count out of 4^h."""
    rows = [Counter({0: 1})]
    for j, (u, v) in enumerate(helpers_uv):
        old = rows
        rows = [Counter({t: 4 * cnt for t, cnt in row.items()}) for row in old]
        z_opts = (0, u, v, u ^ v)
        for s in range(1 << j):
            row = Counter()
            for z in z_opts:
                for t, cnt in old[s ^ z].items():
                    row[t | (1 << j)] += cnt
            rows.append(row)
    return rows


def audit_analytic_proof_branches(h: int = 5):
    """Audit every structural claim & every analytic branch across all h-helper maps."""
    denom_h = 4 ** h
    full = (1 << h) - 1

    # Unique terminal cosets represented by (c_canon, (uT, vT))
    coset_reps = {}
    for uT, vT in subspaces_dim_le_2(h):
        sub = (0, uT, vT, uT ^ vT)
        for c in range(1 << h):
            coset = tuple(sorted(set(c ^ z for z in sub)))
            if coset not in coset_reps:
                coset_reps[coset] = (c, uT, vT)
    all_cosets = list(coset_reps.items())

    maps_count = 0
    survivor_count = 0
    r3_short_count = 0
    pair_count = 0
    branch_counts = Counter()

    for helpers in product(*(subspaces_dim_le_2(j) for j in range(h))):
        maps_count += 1
        rows = transitions(helpers)
        # Precompute E[2^{-|Y|}] * 4^h = sum_U cnt * 2^{|U| - h} -> score_int = sum cnt * 2^{|U|}
        # Need score >= 2^{h-1} * 4^h
        cutoff = denom_h << (h - 1)
        row_scores = [sum(cnt << popcount(u) for u, cnt in row.items()) for row in rows]
        helper_cols = [col for uv in helpers for col in uv]
        has_nonzero_helper = any(col != 0 for col in helper_cols)

        survivors = []
        for coset, (c, uT, vT) in all_cosets:
            # Mean of row_scores over the 4-tuple (c, c^uT, c^vT, c^uT^vT)
            t_vals = (c, c ^ uT, c ^ vT, c ^ uT ^ vT)
            if sum(row_scores[s] for s in t_vals) < 4 * cutoff:
                continue
            survivor_count += 1

            # Build exact missing-mask distribution
            miss = Counter()
            for s in t_vals:
                for used, cnt in rows[s].items():
                    miss[full ^ used] += cnt
            total = 4 * denom_h
            assert sum(miss.values()) == total

            # Compute rank r of M = [helper_cols, uT, vT]
            r = gf2_rank(helper_cols + [uT, vT])
            assert r <= 3, f"Rank bound violated: r={r}"

            longs = [y for y in miss if popcount(y) >= 3]
            doubles = [y for y in miss if popcount(y) == 2]
            singles = [y for y in miss if popcount(y) == 1]
            p0 = Fraction(miss.get(0, 0), total)

            short_supp = 0
            for y in miss:
                if popcount(y) <= 2:
                    short_supp |= y

            if longs:
                # Verify long structural theorem
                assert len(longs) == 1
                L = longs[0]
                assert p0 > 0 and Fraction(miss[L], total) == p0
                assert len(doubles) == 0
                assert r in (1, 2)
                assert popcount(short_supp) <= 1
                assert (short_supp & L) == 0
                assert Fraction(miss[L], total) <= Fraction(1, 2)
                survivors.append({
                    "t_vals": t_vals, "kind": "long", "L": L,
                    "pL": Fraction(miss[L], total), "p0": p0,
                    "short_supp": short_supp, "r": r,
                })
            else:
                # Verify short structural theorem + strengthened r=3 |I|=3 theorem!
                assert popcount(short_supp) <= 3
                p2 = Fraction(sum(miss[y] for y in doubles), total)
                assert p2 <= Fraction(1, 2)
                if r == 3:
                    assert p0 > 0, "p0=0 must force r<=2"
                    assert len(singles) == 3, f"Strengthened r=3 theorem failed: |I|={len(singles)}"
                    r3_short_count += 1

                m2 = sum(Fraction(cnt, total) * (4 ** popcount(y)) for y, cnt in miss.items())
                m1 = sum(Fraction(cnt, total) * (2 ** popcount(y)) for y, cnt in miss.items())
                # Verify exact short second/first moment formulas!
                assert m2 == 4 - 3 * p0 + 12 * p2
                assert m1 == 2 - p0 + 2 * p2
                # Branch on the STRUCTURAL exceptional predicate (not `m2 > 53/8`!),
                # so the `m2 <= 53/8` bound in the non-exceptional branch is non-tautological!
                is_exc = (
                    p0 > 0
                    and len(doubles) == 1
                    and Fraction(miss[doubles[0]], total) == Fraction(1, 2)
                )
                if is_exc:
                    D = doubles[0]
                    assert (r == 1 and len(singles) == 0 and m2 == Fraction(17, 2)) or (
                        r == 2 and len(singles) == 1 and m2 == Fraction(37, 4)
                    )
                    assert m1 <= Fraction(11, 4)
                    survivors.append({
                        "t_vals": t_vals, "kind": "exc", "D": D, "p0": p0,
                        "short_supp": short_supp, "m1": m1, "m2": m2, "r": r,
                    })
                else:
                    assert m2 <= Fraction(53, 8), f"Non-exceptional short exceeded 53/8: m2={m2}, r={r}, p0={p0}, p2={p2}"
                    survivors.append({
                        "t_vals": t_vals, "kind": "nonexc", "p0": p0,
                        "short_supp": short_supp, "m1": m1, "m2": m2, "r": r,
                    })

        # Now audit every unordered pair of survivors against our exact analytic proof!
        for i, s1 in enumerate(survivors):
            for s2 in survivors[: i + 1]:
                pair_count += 1
                # Compute exact E[2^{|Y1 + Y2|}]
                dist = Counter()
                for x in s1["t_vals"]:
                    for y in s2["t_vals"]:
                        dist.update(rows[x ^ y])
                denom_pair = 16 * denom_h
                pair_e = Fraction(sum(cnt << popcount(t) for t, cnt in dist.items()), denom_pair)

                k1, k2 = s1["kind"], s2["kind"]
                if k1 != "long" and k2 != "long":
                    if k1 == "nonexc" or k2 == "nonexc":
                        assert s1["m2"] * s2["m2"] < 64
                        assert pair_e < 8
                        branch_counts["short_nonexc_CS"] += 1
                    elif not has_nonzero_helper:
                        assert s1["m1"] * s2["m1"] < 8
                        assert pair_e < 8
                        branch_counts["short_exc_indep"] += 1
                    else:
                        # Doubletons MUST overlap!
                        assert (s1["D"] & s2["D"]) != 0, "Disjoint exceptional doubletons with H!=0!"
                        assert pair_e < 8
                        branch_counts["short_exc_overlap"] += 1
                elif k1 == "long" and k2 == "long":
                    U = s1["short_supp"] | s2["short_supp"]
                    assert popcount(U) <= 2
                    kept_e = Fraction(
                        sum(cnt << popcount(t) for t, cnt in dist.items() if (t & ~U) == 0),
                        denom_pair,
                    )
                    assert Fraction(3, 4) > kept_e * Fraction(1, 8)
                    branch_counts["long_long_flip"] += 1
                else:
                    # Exactly one long
                    sl, ss = (s1, s2) if k1 == "long" else (s2, s1)
                    U = sl["short_supp"] | ss["short_supp"]
                    L = sl["L"]
                    if L & ~U:
                        # Long extends outside U: flip inequality!
                        kept_e = Fraction(
                            sum(cnt << popcount(t) for t, cnt in dist.items() if (t & ~U) == 0),
                            denom_pair,
                        )
                        lhs = 1 - sl["pL"] / 4
                        rhs = kept_e * Fraction(1, 8)
                        assert rhs <= 1 - sl["pL"] < lhs
                        branch_counts["long_short_outside_flip"] += 1
                    else:
                        # Long lies inside U => inside ss["short_supp"] of size 3!
                        assert (L & ~ss["short_supp"]) == 0
                        assert popcount(ss["short_supp"]) == 3
                        assert pair_e < 8
                        branch_counts["long_short_inside_pair"] += 1

    for b in (
        "short_nonexc_CS",
        "short_exc_indep",
        "short_exc_overlap",
        "long_long_flip",
        "long_short_outside_flip",
        "long_short_inside_pair",
    ):
        branch_counts.setdefault(b, 0)
    print(
        f"[PASS] Analytic proof audited on h={h}: {maps_count} maps, "
        f"{survivor_count} survivors ({r3_short_count} r=3 short, ALL with |I|=3), "
        f"{pair_count} pairs"
    )
    print(f"       Branch breakdown: {dict(branch_counts)}")
    if h == 5:
        assert (maps_count, survivor_count, pair_count) == (7650, 5681, 40206)
        assert branch_counts["short_nonexc_CS"] > 0
        assert branch_counts["short_exc_indep"] > 0
        assert branch_counts["short_exc_overlap"] > 0
        assert branch_counts["long_long_flip"] > 0
        assert branch_counts["long_short_outside_flip"] > 0
        # At h=5, all 686 (long, short) pairs have L extending outside U (inside_pair = 0);
        # we verify the `long_short_inside_pair` branch actively in `audit_long_short_inside_branch()`.
        assert branch_counts["long_short_inside_pair"] == 0


def audit_long_short_inside_branch():
    """Actively exercise the `L ⊆ U_short` (`|U_short| = 3`) branch of `(long, short)`.

    Across all 40,206 canonical h=5 pairs, every (long, short) pair actually has L extending
    outside U (so `long_short_inside_pair` has 0 hits at h<=5). To avoid dead assertions, we
    explicitly test the exact Lean `hwt3_kill_left` logic on valid synthetic (long, short)
    joint distributions where supp(L) ⊆ U_short (|U_short| = 3), confirming that wt(Y1 + Y2) <= 3
    everywhere and wt <= 2 whenever Y1 = 0, forcing E[2^{|Y1 + Y2|}] <= 8 - 4 p1(0) < 8.
    """
    L = 0b00111  # weight 3
    # Long distribution: {0: 1/2, L: 1/2} (score = 9/16 >= 1/2, U1 = 0)
    long_dist = {0: Fraction(1, 2), L: Fraction(1, 2)}
    # Short distribution with U2 = 0b00111 (size 3): {0: 1/8, e0: 1/8, e1: 1/8, e2: 3/8, e0^e1: 1/8, e1^e2: 1/8}
    short_dist = {
        0b00000: Fraction(1, 8),
        0b00001: Fraction(1, 8),
        0b00010: Fraction(1, 8),
        0b00100: Fraction(3, 8),
        0b00011: Fraction(1, 8),
        0b00110: Fraction(1, 8),
    }
    assert sum(long_dist.values()) == 1 and sum(short_dist.values()) == 1
    assert sum(p * Fraction(1, 1 << popcount(y)) for y, p in long_dist.items()) >= Fraction(1, 2)
    assert sum(p * Fraction(1, 1 << popcount(y)) for y, p in short_dist.items()) >= Fraction(1, 2)
    U2 = 0
    for y in short_dist:
        assert popcount(y) <= 2
        U2 |= y
    assert (L & ~U2) == 0 and popcount(U2) == 3

    # Check BOTH the independent coupling AND the worst-case adversarial coupling
    # (maximizing E[2^{|Y1 + Y2|}] subject to valid support in long_dist x short_dist)!
    e_indep = Fraction(0)
    for y1, p1 in long_dist.items():
        for y2, p2 in short_dist.items():
            w = popcount(y1 ^ y2)
            assert w <= 3
            if y1 == 0:
                assert w <= 2
            e_indep += p1 * p2 * (1 << w)
    p1_0 = long_dist[0]
    assert e_indep <= 8 - 4 * p1_0 < 8
    # Worst-case pointwise upper bound (valid for ANY coupling with marginal p1(0)):
    # 8 on y1 != 0, 4 on y1 == 0 -> 8 - 4 * p1(0) = 6 < 8.
    e_worst = (1 - p1_0) * 8 + p1_0 * 4
    assert e_worst == 8 - 4 * p1_0 == 6 < 8
    print(
        f"[PASS] Active test of `long_short_inside_pair` (supp(L) <= U_short, |U_short|=3): "
        f"E_indep={e_indep}, E_worst={e_worst} <= 8 - 4*p1(0) < 8"
    )


def audit_a_lt_h_case(h: int = 5):
    """Exhaustively audit ALL canonical h-helper maps when a < h helpers precede terminal 1.

    Every terminal 1 mask (c1, uT1, vT1) is supported strictly on coordinates < a.
    Across ALL 7,650 canonical 5-helper maps and ALL terminal cosets supported on < a:
    - for a <= h - 2, score is ALWAYS <= 1/4 < 1/2 (zero survivors);
    - for a == h - 1, EVERY survivor with score >= 1/2 has deterministic Y1 = e_{h-1}!
    """
    denom_h = 4 ** h
    full = (1 << h) - 1
    cutoff = denom_h << (h - 1)  # score >= 1/2
    quarter_cut = denom_h << (h - 2)  # score <= 1/4

    # Precompute all unique terminal cosets supported strictly on < a for each a < h
    cosets_by_a = {}
    for a in range(h):
        reps = {}
        for uT, vT in subspaces_dim_le_2(a):
            sub = (0, uT, vT, uT ^ vT)
            for c in range(1 << a):
                coset = tuple(sorted(set(c ^ z for z in sub)))
                if coset not in reps:
                    reps[coset] = (c, c ^ uT, c ^ vT, c ^ uT ^ vT)
        cosets_by_a[a] = list(reps.values())

    maps_checked = 0
    cosets_checked = 0
    survivors_a_le_h_sub_2 = 0
    survivors_a_eq_h_sub_1 = 0
    for helpers in product(*(subspaces_dim_le_2(j) for j in range(h))):
        maps_checked += 1
        rows = transitions(helpers)
        row_scores = [sum(cnt << popcount(u) for u, cnt in row.items()) for row in rows]
        for a in range(h):
            # Every row s < 2^a must only use coordinates < a!
            for t_vals in cosets_by_a[a]:
                cosets_checked += 1
                sc4 = sum(row_scores[s] for s in t_vals)
                if a <= h - 2:
                    assert sc4 <= 4 * quarter_cut, f"a={a} exceeded 1/4: {sc4}"
                    if sc4 >= 4 * cutoff:
                        survivors_a_le_h_sub_2 += 1
                else:
                    if sc4 >= 4 * cutoff:
                        miss = Counter()
                        for s in t_vals:
                            for used, cnt in rows[s].items():
                                assert (used >> a) == 0
                                miss[full ^ used] += cnt
                        assert list(miss.keys()) == [1 << (h - 1)], f"Non-deterministic a=h-1 survivor: {miss}"
                        survivors_a_eq_h_sub_1 += 1
    assert survivors_a_le_h_sub_2 == 0
    assert survivors_a_eq_h_sub_1 > 0
    print(
        f"[PASS] Exhaustive a < h audit on ALL {maps_checked} h={h} canonical maps "
        f"({cosets_checked} coset evaluations): a<=h-2 always <=1/4 (0 survivors); "
        f"{survivors_a_eq_h_sub_1} a=h-1 survivors ALL deterministic e_{{h-1}}"
    )


def poly_mul_mod(a: int, b: int, p: int, n: int) -> int:
    res = 0
    for i in range(n):
        if (b >> i) & 1:
            res ^= a << i
    for deg in range(2 * n - 2, n - 1, -1):
        if (res >> deg) & 1:
            res ^= p << (deg - n)
    return res


def is_irreducible_f2(p: int, n: int) -> bool:
    assert (p >> n) == 1 and p < (1 << (n + 1))
    for d in range(1, n // 2 + 1):
        for q in range(1 << d, 1 << (d + 1)):
            rem = p
            for shift in range(n - d, -1, -1):
                if (rem >> (d + shift)) & 1:
                    rem ^= q << shift
            if rem == 0:
                return False
    return True


def fwht(vals):
    a = list(vals)
    m = len(a)
    step = 1
    while step < m:
        for i in range(0, m, 2 * step):
            for j in range(i, i + step):
                u, v = a[j], a[j + step]
                a[j] = u + v
                a[j + step] = u - v
        step *= 2
    return a


def audit_gf2n_walsh_bias():
    """Verify exact bent Walsh bias 2^{-n} for GF(2^n) multiplication."""
    polys = {
        2: 0b111,        # X^2 + X + 1
        3: 0b1011,       # X^3 + X + 1
        4: 0b10011,      # X^4 + X + 1
        5: 0b100101,     # X^5 + X^2 + 1
        6: 0b1000011,    # X^6 + X + 1
        8: 0b100011011,  # AES: X^8 + X^4 + X^3 + X + 1
    }
    for n, p in polys.items():
        assert is_irreducible_f2(p, n), f"Polynomial {bin(p)} not irreducible!"

    # Full exhaustive WHT over ALL 2^n - 1 nonzero masks for n = 2, 3, 4, 5, 6
    for n in (2, 3, 4, 5, 6):
        p = polys[n]
        N = 1 << n
        mul_tab = [[poly_mul_mod(x, y, p, n) for y in range(N)] for x in range(N)]
        for c in range(1, N):
            signs = [1 - 2 * (popcount(c & mul_tab[x][y]) & 1) for x in range(N) for y in range(N)]
            w = fwht(signs)
            assert all(abs(v) == N for v in w), f"Non-bent coefficient at n={n}, c={c}"
        print(f"[PASS] GF(2^{n}) exhaustive WHT: all {N - 1} nonzero combinations have EXACT Walsh magnitude 2^{n}/2^{2*n} = 2^(-{n})")

    # AES GF(2^8): verify full bilinear rank 8 for all 255 nonzero functionals + full 65536-pt WHT on 5 masks
    n = 8
    p = polys[8]
    N = 256
    for c in range(1, N):
        # Rows of B_c(x, y) = parity(c & (x*y)) on basis elements e_i, e_j
        rows = []
        for i in range(n):
            row = 0
            for j in range(n):
                bit = popcount(c & poly_mul_mod(1 << i, 1 << j, p, n)) & 1
                row |= bit << j
            rows.append(row)
        assert gf2_rank(rows) == 8, f"AES bilinear rank < 8 at c={c}"
    for c in (1, 2, 0x80, 0x91, 0xFF):
        signs = [1 - 2 * (popcount(c & poly_mul_mod(x, y, p, n)) & 1) for x in range(N) for y in range(N)]
        w = fwht(signs)
        assert all(abs(v) == 256 for v in w)
    print("[PASS] AES GF(2^8): all 255 nonzero functionals have full bilinear rank 8 (polar rank 16) + exact 65536-pt WHT = +-256")


def audit_sharpness_witnesses():
    """Verify sharpness of cutoffs m >= 3 (for d+m) and m >= 5 (for d+m+1), plus m=5 full-cube example."""
    # m = 2, d = 2: 3 ANDs (p1+p2, p1+p3) on 6 bits => max absolute Walsh bias 1/4 = 2^{-2}
    for mask in (0b011, 0b101, 0b110):
        vals = [
            1 - 2 * (sum(((x >> (2 * i)) & 3) == 3 for i in range(3) if (mask >> i) & 1) & 1)
            for x in range(1 << 6)
        ]
        w = fwht(vals)
        assert max(abs(v) for v in w) == 16  # 16 / 64 = 1/4 (with 0-coefficients on inactive vars)
        assert any(v == 0 for v in w)
    print("[PASS] Sharpness witness m=2, d=2: 3 ANDs (= d+m-1) achieve max abs Walsh bias 1/4 (non-bent, 0-coeffs present)")

    # m = 4, d = 2: 6 ANDs (p1+p2+p3+p5, p1+p2+p4+p6) on 12 bits => max absolute Walsh bias 1/16 = 2^{-4}
    for mask in (0b010111, 0b101011, 0b111100):
        vals = [
            1 - 2 * (sum(((x >> (2 * i)) & 3) == 3 for i in range(6) if (mask >> i) & 1) & 1)
            for x in range(1 << 12)
        ]
        w = fwht(vals)
        assert max(abs(v) for v in w) == 256  # 256 / 4096 = 1/16 (with 0-coefficients on inactive vars)
        assert any(v == 0 for v in w)
    print("[PASS] Sharpness witness m=4, d=2: 6 ANDs (= d+m) achieve max abs Walsh bias 1/16 (non-bent, 0-coeffs present)")

    # Full-cube m = 5, d = 2: x.y and x.(Ty) with T(a,b,c,d,e)=(b,a+b,d,e,c+d) on 10 bits => bent bias 1/32
    def apply_T(y: int) -> int:
        a, b, c, d, e = [(y >> i) & 1 for i in range(5)]
        return b | ((a ^ b) << 1) | (d << 2) | (e << 3) | ((c ^ d) << 4)

    for mode in (1, 2, 3):
        vals = []
        for x in range(32):
            for y in range(32):
                f1 = popcount(x & y) & 1
                f2 = popcount(x & apply_T(y)) & 1
                bit = f1 if mode == 1 else (f2 if mode == 2 else (f1 ^ f2))
                vals.append(1 - 2 * bit)
        w = fwht(vals)
        assert all(abs(v) == 32 for v in w)  # 32 / 1024 = 1/32 (bent)
    print("[PASS] Full-cube m=5, d=2 witness (x.y, x.Ty): all 3 combinations are bent with exact Walsh magnitude 1/32 => MC >= 8")


if __name__ == "__main__":
    audit_key_count_formula()
    audit_analytic_proof_branches(h=4)
    audit_analytic_proof_branches(h=5)
    audit_long_short_inside_branch()
    audit_a_lt_h_case(h=5)
    audit_gf2n_walsh_bias()
    audit_sharpness_witnesses()
    print("\nALL TRACK 25 AUDITS PASSED WITH ZERO WARNINGS AND ZERO DISCREPANCIES.")
