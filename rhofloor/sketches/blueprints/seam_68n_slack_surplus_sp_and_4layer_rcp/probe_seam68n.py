#!/usr/bin/env python3
"""Seam 68N. Exact finite checks for slack-surplus SP and multilayer R(CP)."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations, product
from math import comb, factorial, lcm


def check(condition, name):
    if condition is not True:
        raise RuntimeError(name)


def same(observed, expected, name):
    if observed != expected:
        raise ValueError((name, observed, expected))


def ceil_div(n, d):
    return -(-n // d)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def inside(order, ambient):
    covered = set()
    for row in order:
        if row not in ambient:
            break
        covered.add(row)
    return covered


def det_int(matrix):
    n = len(matrix)
    total = 0
    for perm in permutations(range(n)):
        inv = sum(perm[i] > perm[j] for i in range(n) for j in range(i + 1, n))
        term = -1 if inv % 2 else 1
        for i in range(n):
            term *= matrix[i][perm[i]]
        total += term
    return total


def mat_mul(a, b):
    n = len(a)
    return tuple(
        tuple(sum(a[i][k] * b[k][j] for k in range(n)) for j in range(n))
        for i in range(n)
    )


def mat_add(a, b, scale=Q(1)):
    n = len(a)
    return tuple(
        tuple(a[i][j] + scale * b[i][j] for j in range(n))
        for i in range(n)
    )


def mat_tr(a):
    return sum(a[i][i] for i in range(len(a)))


def mat_frob2(a):
    return sum(a[i][j] * a[i][j] for i in range(len(a)) for j in range(len(a)))


def rank1_psd(vec, weight=Q(1)):
    n = len(vec)
    return tuple(
        tuple(weight * Q(vec[i]) * Q(vec[j]) for j in range(n))
        for i in range(n)
    )


def f2_rank(row_masks):
    basis = []
    for row in row_masks:
        cur = row
        for piv in basis:
            if cur & (1 << (piv.bit_length() - 1)):
                cur ^= piv
        if cur:
            basis.append(cur)
            basis.sort(reverse=True)
    return len(basis)


@cache
def debt_and_equality():
    # Both sides of exact_debt_rule_iff on the cyclic triangle, plus equality deficit ranks.
    rows = (0, 1, 2)
    charts = ((0, 1, 2), (1, 2, 0), (2, 0, 1))
    serves = {
        c: frozenset(i for i in rows if i in inside(c, set(rows) - {(i + 1) % 3}))
        for c in charts
    }
    for i in rows:
        same(sum(Q(1, 2) for c in charts if i in serves[c]), Q(1), "fractional cover")
    paper_ok = strict_bad = non_omit_over = both_bugs = early_bad = 0
    sum_out = sum_serve_hits = 0
    sum_debt = Q(0)
    sum_raw = Q(0)
    for mask in range(512):
        debt_paper = [Q(0), Q(0), Q(0)]
        debt_non_omit = [Q(0), Q(0), Q(0)]
        debt_strict = [Q(0), Q(0), Q(0)]
        debt_early = [Q(0), Q(0), Q(0)]
        raw_fail_weight = Q(0)
        for j in range(3):
            for i in rows:
                bit = (mask >> (3 * j + i)) & 1
                if bit:
                    raw_fail_weight += Q(1, 2)
                    if debt_paper[i] < 1:
                        debt_paper[i] += Q(1, 2)
                    if debt_non_omit[i] <= 1:
                        debt_non_omit[i] += Q(1, 2)
                    if not (debt_strict[i] > 1):
                        debt_strict[i] += Q(1, 2)
                    if debt_early[i] < Q(1, 2):
                        debt_early[i] += Q(1, 2)
        out_paper = {i for i in rows if debt_paper[i] >= 1}
        tot_d = sum(debt_paper)
        check(len(out_paper) <= tot_d, "omitted_le_total_debt")
        check(tot_d <= raw_fail_weight, "total_debt_le_raw_failures")
        sum_out += len(out_paper)
        sum_debt += tot_d
        sum_raw += raw_fail_weight
        for i in set(rows) - out_paper:
            good_charts = sum(
                (i in serves[charts[j]]) and not ((mask >> (3 * j + i)) & 1)
                for j in range(3)
            )
            check(1 <= good_charts <= 2, "paper demand lemma")
            sum_serve_hits += good_charts
        paper_ok += 1
        out_strict = {i for i in rows if debt_strict[i] > 1}
        cov_strict = all(
            any((i in serves[charts[j]]) and not ((mask >> (3 * j + i)) & 1) for j in range(3))
            for i in set(rows) - out_strict
        )
        over = sum(debt_non_omit) > tot_d
        strict_bad += int(not cov_strict)
        non_omit_over += int(over)
        both_bugs += int((not cov_strict) and over)
        out_early = {i for i in rows if debt_early[i] >= Q(1, 2)}
        early_bad += int(Q(len(out_early)) > raw_fail_weight)
        if mask == 65:
            same((0 in out_strict, cov_strict), (False, False), "f1 witness mask")
        if mask == 511:
            same((len(out_paper), tot_d, sum(debt_non_omit)), (3, Q(3), Q(9, 2)), "zero gap vs overcharge")
    same((paper_ok, strict_bad, non_omit_over, both_bugs, early_bad), (512, 169, 169, 42, 306), "triangle debt census")
    same((sum_out, sum_serve_hits, sum_debt, sum_raw), (768, 1152, Q(1056), Q(1152)), "triangle cumulative debt ledger")

    # Width-2 equality deficit: rank_+ <= 2*log2(n), PSD rank = 2, integer additive sign-rank <= 3 (vs unseparated real failure).
    eq_pairs = max_bit_def = carry_pairs = unit_sq_ties = half_margin_hits = 0
    for bits in (2, 3, 4):
        n = 1 << bits
        for x in range(n):
            fx = ((Q(x * x), Q(x)), (Q(x), Q(1)))
            for y in range(n):
                gy = ((Q(1), Q(-y)), (Q(-y), Q(y * y)))
                bit_def = sum(
                    ((x >> b) & 1) * (1 - ((y >> b) & 1)) + (1 - ((x >> b) & 1)) * ((y >> b) & 1)
                    for b in range(bits)
                )
                diff = abs(x - y)
                sq_def = fx[0][0] * gy[0][0] + fx[0][1] * gy[1][0] + fx[1][0] * gy[0][1] + fx[1][1] * gy[1][1]
                same(sq_def, Q((x - y) * (x - y)), "psd rank-2 equality deficit")
                same(bit_def == 0, x == y, "bitwise deficit zero locus")
                same(sq_def == 0, x == y, "quadratic deficit zero locus")
                if x != y:
                    check(1 <= bit_def <= bits, "bit deficit range")
                    check(1 <= diff <= sq_def, "quadratic deficit margin")
                    unit_sq_ties += int(sq_def == Q(diff))
                carry_pairs += int(bit_def > sq_def)
                sign_poly = Q(1, 2) - Q(x * x) + Q(2 * x * y) - Q(y * y)
                same(sign_poly > 0, x == y, "rank-3 integer additive equality sign")
                if diff <= 1:
                    same(abs(sign_poly), Q(1, 2), "exact half-unit sign margin")
                    half_margin_hits += 1
                max_bit_def = max(max_bit_def, bit_def)
                eq_pairs += 1
    # Unseparated real pair (0, 1/2) breaks 1/2 - (a-b)^2 > 0, whereas delta^2/2 - (a-b)^2 at delta=1/2 restores sign!
    same((Q(1, 2) - (Q(0) - Q(1, 2)) ** 2 > 0, Q(1, 8) - (Q(0) - Q(1, 2)) ** 2 < 0), (True, True), "delta-separated sign threshold")
    same((eq_pairs, max_bit_def, carry_pairs, unit_sq_ties, half_margin_hits), (336, 4, 22, 50, 78), "equality deficit summary")
    return paper_ok, strict_bad, non_omit_over, both_bugs, eq_pairs


def graph_subtour_slack(edges, present):
    kept = sum((u in present) and (v in present) for u, v in edges)
    return len(present), len(present) - 1 - kept


def core_tree_slack(k, omitted, free_mask, connected=True):
    edges = []
    if connected:
        for i in range(k - 1):
            edges.append((i, i + 1))
    for i in range(k):
        edges.append((i, k + i))
        edges.append((k + i, 2 * k + i))
        edges.append((2 * k + i, 3 * k + i))
    owners = (3 * k, 3 * k + 1, 4 * k - 1)
    for r, owner in enumerate(owners):
        edges.append((owner, 4 * k + r))
    present = {v for v in range(4 * k) if v not in omitted}
    for r in range(3):
        if (free_mask >> r) & 1:
            present.add(4 * k + r)
    return graph_subtour_slack(edges, present)


@cache
def slack_surplus_and_two_rate():
    # Pelleriti-Pokutta Eq. (3.5) +1 slack-value surplus, layer-s ratio, Liu guardrail, and Two-Rate up to p <= 7/9.
    surplus_checks = 0
    layer_ratios = []
    for k in (2, 3, 4, 5):
        interior = tuple(range(3 * k))
        core_edges = (
            tuple((i, i + 1) for i in range(k - 1))
            + tuple((i, k + i) for i in range(k))
            + tuple((k + i, 2 * k + i) for i in range(k))
        )
        same((len(interior), len(core_edges)), (3 * k, 3 * k - 1), "core tree counts")
        base_cards = 0
        for free_mask in range(8):
            card0, sl0 = core_tree_slack(k, frozenset(), free_mask, True)
            same(sl0, 0, "connected base zero slack")
            base_cards += card0
            sig1 = sum(core_tree_slack(k, frozenset((p,)), free_mask, True)[1] for p in interior)
            sig2 = sum(core_tree_slack(k, frozenset((p,)), free_mask, True)[1] ** 2 for p in interior)
            edge_sum = sum(core_tree_slack(k, frozenset((p, q)), free_mask, True)[1] for p, q in core_edges)
            same((sig1, sig2, edge_sum), (4 * k - 2, 6 * k - 6, 6 * k - 7), "eq 3.5 exact components")
            same(sig2 - edge_sum, 1, "universal +1 slack surplus")
            surplus_checks += 1
        same(base_cards, 32 * k + 12, "exact free-subset cardinality sum")
        # Control: omitting an endpoint e_i (forbidden from I) exposes its attached free leaves (1 leaf each when distinct).
        owner_slacks = tuple(core_tree_slack(k, frozenset((ep,)), 7, True)[1] for ep in (3 * k, 3 * k + 1, 4 * k - 1))
        same(owner_slacks, (1, 2, 2) if k == 2 else (1, 1, 1), "distinct free-leaf endpoint ownership" if k > 2 else "k=2 shared endpoint ownership")
        card_d, sl_d = core_tree_slack(k, frozenset(), 0, False)
        same((card_d, sl_d), (4 * k, k - 1), "disconnected base fails zero slack")
        eta_tie = Q(1, 2 * (6 * k - 7))
        eta_strict = Q(1, 2 * (6 * k - 7) + 2)
        same(Q(6 * k - 6) - (1 + eta_tie) * Q(6 * k - 7), Q(1, 2), "penalized surplus tie")
        same(Q(6 * k - 6) - (1 + eta_strict) * Q(6 * k - 7) - Q(1, 2), Q(1, 2 * (6 * k - 6)), "penalized surplus exact margin")
        s_layer = 4 * k + 3
        f_card = 2 * s_layer
        pi1 = comb(f_card - 4 * k, s_layer - 4 * k + 1)
        pi2 = comb(f_card - 4 * k, s_layer - 4 * k + 2)
        ratio_val = Q(pi2, pi1)
        same(ratio_val, Q(s_layer - 1, s_layer - 4 * k + 2), "layer-s binomial ratio")
        layer_ratios.append(ratio_val)
    same(tuple(layer_ratios), (Q(2), Q(14, 5), Q(18, 5), Q(22, 5)), "layer-s ratio progression")

    # Two-Rate Lemma (Lemma 3.9): holds unconditionally for all 0 <= p <= 7/9 across all 255 nonempty families, fails at p = 7/8 on 2 triangle families.
    omega = (0, 1, 2)
    all_sets = tuple(frozenset(s) for r in (0, 1, 2, 3) for s in combinations(omega, r))
    same(len(all_sets), 8, "eight subsets of omega")
    rates = (Q(0), Q(1, 2), Q(3, 4), Q(7, 9), Q(7, 8))
    rate_maxes = [Q(0)] * len(rates)
    ties_le_79 = violations_at_seven_eighths = 0
    for fam_mask in range(1, 1 << 8):
        fam = tuple(all_sets[idx] for idx in range(8) if (fam_mask >> idx) & 1)
        has_empty = frozenset() in fam
        for r_idx, p_rate in enumerate(rates):
            mu_zero = Q(0)
            exp_two = Q(0)
            for r_mask in range(8):
                r_set = frozenset(i for i in omega if (r_mask >> i) & 1)
                k_in = len(r_set)
                k_out = 3 - k_in
                wp = (p_rate ** k_in) * ((1 - p_rate) ** k_out)
                wq = (Q(7, 8) ** k_in) * (Q(1, 8) ** k_out)
                dist = min(len(u - r_set) for u in fam)
                if dist == 0:
                    mu_zero += wp
                exp_two += wq * (1 << dist)
            prod_val = mu_zero * exp_two
            if not has_empty:
                rate_maxes[r_idx] = max(rate_maxes[r_idx], prod_val)
            if p_rate <= Q(7, 9):
                check(prod_val <= 1, "Two-Rate bound <= 1 up to 7/9")
                ties_le_79 += int(prod_val == 1)
            else:
                violations_at_seven_eighths += int(prod_val > 1)
    same(
        tuple(rate_maxes),
        (Q(0), Q(3591, 4096), Q(32319, 32768), Q(13699, 13824), Q(16415, 16384)),
        "exact proper-family Two-Rate maxima across (0, 1/2, 3/4, 7/9, 7/8)",
    )
    same((ties_le_79, violations_at_seven_eighths), (512, 2), "exact Two-Rate ties up to 7/9 and violations at 7/8")
    gaps_34 = []
    gaps_79 = []
    for theta in (Q(1, 2), Q(3, 4), Q(1, 1)):
        g34 = (1 - theta) * (7 * theta - 3)
        g79 = 7 * (1 - theta) * (2 * theta - 1)
        same(Q(3 + theta, 4) * Q(7 * theta + 1, 8 * theta), 1 - g34 / (32 * theta), "p=3/4 inductive polynomial")
        same(Q(7 + 2 * theta, 9) * Q(7 * theta + 1, 8 * theta), 1 - g79 / (72 * theta), "p=7/9 sharp inductive polynomial")
        gaps_34.append(g34)
        gaps_79.append(g79)
    same((tuple(gaps_34), tuple(gaps_79)), ((Q(1, 4), Q(9, 16), Q(0)), (Q(0), Q(7, 8), Q(0))), "inductive gap profiles")
    return surplus_checks, len(layer_ratios), rate_maxes[2], rate_maxes[3], violations_at_seven_eighths


@cache
def psd_and_polytope_clock():
    # Exact rational replay of #126 Lemma 3.1 (full L=2 and 3-step L=4 Helstrom splits), K_6 shifted matching, and #380 Lemma 4.2.
    a2_top = ((Q(5), Q(3)), (Q(3), Q(2)))
    a2_bot = ((Q(2), Q(1)), (Q(1), Q(2)))
    ident2 = ((Q(1), Q(0)), (Q(0), Q(1)))
    same(a2_top, mat_add(rank1_psd((Q(2), Q(1))), rank1_psd((Q(1), Q(1)))), "a2_top explicit PSD")
    same(a2_bot, mat_add(rank1_psd((Q(1), Q(1)), Q(3, 2)), rank1_psd((Q(1), Q(-1)), Q(1, 2))), "a2_bot explicit PSD")
    check(mat_mul(a2_top, a2_bot) != mat_mul(a2_bot, a2_top), "L=2 noncommuting")
    p2_top = rank1_psd((Q(2), Q(1)), Q(1, 5))
    p2_bot = rank1_psd((Q(1), Q(-2)), Q(1, 5))
    same(mat_add(p2_top, p2_bot), ident2, "L=2 resolution of identity")
    same((mat_mul(p2_top, p2_top), mat_mul(p2_bot, p2_bot), mat_frob2(mat_mul(p2_top, p2_bot))), (p2_top, p2_bot, Q(0)), "L=2 projectors")
    diff_l2 = mat_add(a2_top, a2_bot, Q(-1))
    same(mat_mul(p2_top, diff_l2), mat_mul(diff_l2, p2_top), "L=2 Helstrom commutation")
    same((mat_tr(mat_mul(p2_top, diff_l2)), mat_tr(mat_mul(p2_bot, diff_l2))), (Q(4), Q(-1)), "L=2 Helstrom eigenvalues")
    lhs2 = mat_frob2(mat_mul(mat_mul(p2_top, a2_bot), p2_top)) + mat_frob2(mat_mul(mat_mul(p2_bot, a2_top), p2_bot))
    mid2 = mat_tr(mat_mul(p2_top, mat_mul(a2_bot, a2_bot))) + mat_tr(mat_mul(p2_bot, mat_mul(a2_top, a2_top)))
    rhs2 = mat_tr(mat_mul(a2_top, a2_bot))
    same((lhs2, mid2, rhs2), (Q(197, 25), Q(43, 5), Q(20)), "L=2 exact Helstrom")

    # L=4 in Q^{4x4} with exact rational Helstrom commutation at ALL 3 recursive splits (steps 1, 2, and 3).
    quat = (
        (1, 2, 2, 4),
        (-2, 1, 4, -2),
        (-2, -4, 1, 2),
        (-4, 2, -2, 1),
    )
    basis = tuple(tuple(Q(x, 5) for x in u) for u in quat)
    for i in range(4):
        for j in range(4):
            same(dot(basis[i], basis[j]), Q(int(i == j)), "quaternion orthonormality")

    def span_vec(coeffs):
        return tuple(sum(c * basis[k][i] for k, c in enumerate(coeffs)) for i in range(4))

    m3 = mat_add(rank1_psd(span_vec((Q(1), Q(0), Q(2), Q(1)))), rank1_psd(span_vec((Q(0), Q(1), Q(1), Q(1)))))
    m4 = mat_add(rank1_psd(span_vec((Q(1), Q(1), Q(1), Q(1))), Q(3, 2)), rank1_psd(span_vec((Q(0), Q(2), Q(1), Q(-1))), Q(1, 2)))
    s34 = mat_add(m3, m4)
    g1 = tuple(
        sum(basis[1][r] * s34[r][c] * basis[j][c] for r in range(4) for c in range(4))
        for j in range(4)
    )
    m2 = rank1_psd(span_vec((Q(1), Q(4), g1[2] / 4, g1[3] / 4)))
    s234 = mat_add(m2, s34)
    g0 = tuple(
        sum(basis[0][r] * s234[r][c] * basis[j][c] for r in range(4) for c in range(4))
        for j in range(4)
    )
    m1 = rank1_psd(span_vec((Q(7), g0[1] / 7, g0[2] / 7, g0[3] / 7)))
    mats = (m1, m2, m3, m4)
    noncomm_pairs = sum(
        mat_mul(mats[i], mats[j]) != mat_mul(mats[j], mats[i])
        for i in range(4) for j in range(i + 1, 4)
    )
    same(noncomm_pairs, 6, "all 6 PSD pairs noncommuting")

    projs = (
        rank1_psd(basis[0]),
        rank1_psd(basis[1]),
        rank1_psd(span_vec((Q(0), Q(0), Q(2), Q(1))), Q(1, 5)),
        rank1_psd(span_vec((Q(0), Q(0), Q(1), Q(-2))), Q(1, 5)),
    )
    ident4 = tuple(tuple(Q(int(i == j)) for j in range(4)) for i in range(4))
    sum_p = projs[0]
    for pr in projs[1:]:
        sum_p = mat_add(sum_p, pr)
    same(sum_p, ident4, "projector resolution of identity")
    for s in range(4):
        same(mat_mul(projs[s], projs[s]), projs[s], "projector idempotent")
        for t in range(s + 1, 4):
            same(mat_frob2(mat_mul(projs[s], projs[t])), Q(0), "projector orthogonal")

    q1_rem = mat_add(mat_add(projs[1], projs[2]), projs[3])
    q2_rem = mat_add(projs[2], projs[3])
    diff1 = mat_add(m1, s234, Q(-1))
    diff2 = mat_add(mat_mul(mat_mul(q1_rem, m2), q1_rem), mat_mul(mat_mul(q1_rem, s34), q1_rem), Q(-1))
    diff3 = mat_add(mat_mul(mat_mul(q2_rem, m3), q2_rem), mat_mul(mat_mul(q2_rem, m4), q2_rem), Q(-1))
    same(mat_mul(projs[0], diff1), mat_mul(diff1, projs[0]), "Helstrom commutation step1")
    same(mat_mul(projs[1], diff2), mat_mul(diff2, projs[1]), "Helstrom commutation step2")
    same(mat_mul(projs[2], diff3), mat_mul(diff3, projs[2]), "Helstrom commutation step3")

    neg1 = tuple(
        tuple(-sum(basis[i][r] * diff1[r][c] * basis[j][c] for r in range(4) for c in range(4)) for j in range(1, 4))
        for i in range(1, 4)
    )
    sylv1 = (
        neg1[0][0],
        neg1[0][0] * neg1[1][1] - neg1[0][1] * neg1[1][0],
        neg1[0][0] * (neg1[1][1] * neg1[2][2] - neg1[1][2] * neg1[2][1])
        - neg1[0][1] * (neg1[1][0] * neg1[2][2] - neg1[1][2] * neg1[2][0])
        + neg1[0][2] * (neg1[1][0] * neg1[2][1] - neg1[1][1] * neg1[2][0]),
    )
    same(sylv1, (Q(3897, 196), Q(186849, 1792), Q(2177627, 12544)), "step1 Sylvester negative-definite")
    neg2 = tuple(
        tuple(-sum(basis[i][r] * diff2[r][c] * basis[j][c] for r in range(4) for c in range(4)) for j in range(2, 4))
        for i in range(2, 4)
    )
    sylv2 = (neg2[0][0], neg2[0][0] * neg2[1][1] - neg2[0][1] * neg2[1][0])
    same(sylv2, (Q(399, 64), Q(677, 64)), "step2 Sylvester negative-definite")
    eigs_steps = (
        mat_tr(mat_mul(projs[0], diff1)),
        mat_tr(mat_mul(projs[1], diff2)),
        mat_tr(mat_mul(projs[2], diff3)),
        mat_tr(mat_mul(projs[3], diff3)),
    )
    same(eigs_steps, (Q(91, 2), Q(23, 2), Q(4), Q(-1)), "exact 3-step Helstrom eigenvalues")

    lhs4 = sum(
        mat_frob2(mat_mul(mat_mul(projs[s], mats[z]), projs[s]))
        for z in range(4) for s in range(4) if s != z
    )
    rhs4 = sum(
        mat_tr(mat_mul(mats[z], mats[zp]))
        for z in range(4) for zp in range(4) if z != zp
    )
    same((lhs4, rhs4, int((8 * rhs4) // lhs4)), (Q(236037367, 8780800), Q(24399593, 25088), 289), "exact L=4 Helstrom norms")

    # Shifted matching matrix A_6(rho) on K_6: 32 odd cuts x 15 perfect matchings.
    def matchings(verts):
        if not verts:
            return ((),)
        v0 = verts[0]
        out = []
        for idx in range(1, len(verts)):
            v1 = verts[idx]
            rem = verts[1:idx] + verts[idx + 1:]
            for sub in matchings(rem):
                out.append(((v0, v1),) + sub)
        return tuple(out)

    m6 = matchings(tuple(range(6)))
    o6 = tuple(frozenset(u) for r in (1, 3, 5) for u in combinations(range(6), r))
    edges6 = tuple(combinations(range(6), 2))
    rho = Q(1, 3)
    min_shifted = Q(10)
    entries = 0
    for cut in o6:
        for pm in m6:
            cross = sum((a in cut) ^ (b in cut) for a, b in pm)
            rank15 = sum(((a in cut) ^ (b in cut)) * ((a, b) in pm) for a, b in edges6)
            same(cross, rank15, "rho=1 exact 15-edge factorization")
            check(cross >= 1, "odd cut positive")
            same(cross % 2, 1, "odd cut parity")
            min_shifted = min(min_shifted, Q(cross - 1) + rho)
            entries += 1
    same((entries, min_shifted), (480, Q(1, 3)), "K_6 shifted matching entries")

    # #380 Farkas depth-0 control (explicit nonnegative multipliers) and Lemma 4.2 three-row clock-reading tightness equivalence.
    farkas_mults = (Q(1, 2), Q(1, 2), Q(1), Q(1), Q(1))
    same((min(farkas_mults), sum(farkas_mults)), (Q(1, 2), Q(4)), "positive Farkas multipliers")
    farkas_pts = neg_slacks = zero_slacks = 0
    for xv in (Q(-1), Q(0), Q(1, 2), Q(2)):
        for z1 in (Q(-1), Q(3)):
            for z2 in (Q(0), Q(4)):
                slacks = (z1 - 2 + 2 * xv, z1 - 2 * xv, z2 - 1 - xv, xv, 1 - z1 - z2)
                same(dot(farkas_mults, slacks), Q(-1), "Farkas depth-0 identity")
                neg_cnt = sum(s < 0 for s in slacks)
                check(neg_cnt >= 1, "Farkas infeasibility certified")
                neg_slacks += neg_cnt
                zero_slacks += sum(s == 0 for s in slacks)
                farkas_pts += 1
    same((neg_slacks, zero_slacks), (38, 6), "Farkas grid negative vs zero slack census")
    feasible_clocks = tight_clocks = 0
    for a_c, c_c, s_c, u_c, w_c in product(range(-2, 4), repeat=5):
        ua = a_c - 3 * u_c
        uc = c_c - 2 * w_c
        vr = u_c + w_c - s_c
        coupled = 2 * a_c + 3 * c_c - 6 * s_c
        same(coupled, 2 * ua + 3 * uc + 6 * vr, "clock elimination identity")
        if ua >= 0 and uc >= 0 and vr >= 0:
            feasible_clocks += 1
            same(coupled == 0, (ua == 0 and uc == 0 and vr == 0), "clock three-row tightness iff")
            tight_clocks += int(coupled == 0)
    same((farkas_pts, feasible_clocks, tight_clocks), (16, 376, 6), "polytope clock summary")
    return noncomm_pairs, entries, min_shifted, feasible_clocks, tight_clocks


def nu_star_ledger(levels):
    return Q(84 * (7 ** (levels - 1)), (13 ** (levels + 1)) - 70 * (7 ** (levels - 1)))


def min_a_for_nu(nu_bound):
    s_min = ceil_div(nu_bound.denominator, nu_bound.numerator)
    return max(16, 2 * s_min - 5)


def max_chain_endpoint(levels, nu):
    cur = Q(4)
    for _ in range(levels - 1):
        cur = Q(7, 13) * (cur - nu) - nu
    return cur


def recursive_greedy_dyadic(levels, nu, r_bits):
    scale = 1 << r_bits
    chain = [Q(4)]
    for _ in range(levels - 1):
        nxt = Q(7, 13) * chain[-1] - Q(20, 13) * nu
        chain.append(Q((nxt * scale).numerator // (nxt * scale).denominator, scale))
    return tuple(chain)


def sweep_from_table(lams, a_param):
    nu = Q(1, (a_param + 3) // 2 + 1)
    gains = tuple(x - nu for x in lams)
    tolls = tuple(lams[i + 1] + nu for i in range(len(lams) - 1)) + (2 * nu,)
    init_cost = Q(4) + nu
    target = Q(a_param) + Q(1, 8)
    denom = 1
    for val in gains + tolls + (init_cost, target):
        denom = lcm(denom, val.denominator)
    ig = tuple(int(g * denom) for g in gains)
    it = tuple(int(t * denom) for t in tolls)
    itgt = int(target * denom)
    iinit = int(init_cost * denom)
    ways = [1] + [0] * (itgt - 1)
    mlen = [0] * len(ways)
    mtoll = [0] * len(ways)
    for step_g, step_t in zip(ig, it, strict=True):
        for g_sum in range(step_g, len(ways)):
            prev = g_sum - step_g
            if ways[prev]:
                ways[g_sum] += ways[prev]
                mlen[g_sum] = max(mlen[g_sum], mlen[prev] + 1)
                mtoll[g_sum] = max(mtoll[g_sum], mtoll[prev] + step_t)
    horizon = ceil_div(itgt, ig[-1])
    return sum(ways), horizon, max(mlen), Q(iinit + max(mtoll), denom)


DENSE4 = (
    (2, 1, 1, 1),
    (1, 2, 1, 1),
    (1, 1, 2, 1),
    (1, 1, 1, 2),
)


@cache
def multilayer_and_sunflowers():
    # Closed-form L-layer 7/13 ledger, recursive greedy dyadic L=6, dynamic sweeps, mod 20 integrality, 4x4 minor, and #379 local vs cross-sunflower scope.
    thresholds = []
    for levels in range(1, 7):
        ns = nu_star_ledger(levels)
        same(max_chain_endpoint(levels, ns), Q(33, 7) * ns, "closed-form recurrence tie")
        same(
            Q(33, 7) * (ns + Q(1, 10)) - max_chain_endpoint(levels, ns + Q(1, 10)),
            Q((13 ** (levels + 1)) - 70 * (7 ** (levels - 1)), 210 * (13 ** (levels - 1))),
            "exact linear deficit above nu*",
        )
        thresholds.append(min_a_for_nu(ns))
    same(tuple(thresholds), (16, 16, 16, 21, 43, 83), "exact L-layer a_min sequence")

    lam4_fixed = (Q(4), Q(2), Q(1, 2), Q(1, 5))
    lam4_reopt = (Q(4), Q(2), Q(15, 16), Q(3, 8))
    lam5_reopt = (Q(4), Q(267, 128), Q(135, 128), Q(1, 2), Q(13, 64))

    def valid_table(lams, nu):
        return (
            all(lams[idx + 1] + nu <= Q(7, 13) * (lams[idx] - nu) for idx in range(len(lams) - 1))
            and 2 * nu <= Q(7, 13) * (lams[-1] - nu)
        )

    same(valid_table((Q(4), Q(2)), Q(1, 10)), True, "exact intermediate 7/13 boundary tie")
    same(valid_table((Q(33, 140),), Q(1, 20)), True, "exact terminal 7/13 boundary tie")

    # Recursive greedy dyadic schedule at L=6, nu=1/44 (a=83): passes for all 22 scales r in 9..30, whereas naive independent floor fails 25/30!
    nu6 = Q(1, 44)
    lbar6 = [Q(4)]
    for _ in range(5):
        lbar6.append(Q(7, 13) * lbar6[-1] - Q(20, 13) * nu6)
    naive6_ok = greedy6_ok = tested_scales = 0
    for r_bits in range(1, 31):
        tested_scales += 1
        sc = 1 << r_bits
        naive_tab = tuple(Q((x * sc).numerator // (x * sc).denominator, sc) for x in lbar6)
        naive6_ok += int(valid_table(naive_tab, nu6))
        greedy_tab = recursive_greedy_dyadic(6, nu6, r_bits)
        greedy6_ok += int(valid_table(greedy_tab, nu6))
    lam6_r9 = recursive_greedy_dyadic(6, nu6, 9)
    same(lam6_r9, (Q(4), Q(271, 128), Q(565, 512), Q(143, 256), Q(17, 64), Q(55, 512)), "L=6 r=9 recursive greedy table")
    same((tested_scales, naive6_ok, greedy6_ok), (30, 5, 22), "naive vs recursive greedy L=6 scale census")

    same(Q(7, 13) * (Q(1, 2) - Q(49, 1138)) - Q(49, 1138), Q(33, 7) * Q(49, 1138), "exact fixed-prefix 49/1138 tie")
    tested_a = pass_4r = pass_4f = pass_5r = pass_6r = 0
    for a in range(16, 97):
        tested_a += 1
        s = (a + 3) // 2 + 1
        nu = Q(1, s)
        same(valid_table(lam4_fixed, nu), a >= 43, "lam4_fixed threshold")
        same(valid_table(lam4_reopt, nu), a >= 21, "lam4_reopt threshold")
        same(valid_table(lam5_reopt, nu), a >= 43, "lam5_reopt threshold")
        same(valid_table(lam6_r9, nu), a >= 83, "lam6_r9 threshold")
        pass_4r += int(valid_table(lam4_reopt, nu))
        pass_4f += int(valid_table(lam4_fixed, nu))
        pass_5r += int(valid_table(lam5_reopt, nu))
        pass_6r += int(valid_table(lam6_r9, nu))
    same((tested_a, pass_4r, pass_4f, pass_5r, pass_6r), (81, 76, 54, 54, 14), "a=16..96 threshold pass counts")

    # Dynamic rational-derived preterminal sweeps at a=21 (L=4 reopt), a=43 (L=4 fixed), and a=43 (L=5 reopt).
    sw21 = sweep_from_table(lam4_reopt, 21)
    sw43_4 = sweep_from_table(lam4_fixed, 43)
    sw43_5 = sweep_from_table(lam5_reopt, 43)
    same(sw21, (7784, 71, 70, Q(198, 13)), "a=21 L=4 sweep census")
    same(sw43_4, (341379, 273, 272, Q(1071, 40)), "a=43 L=4 sweep census")
    same(sw43_5, (3106077, 268, 267, Q(10445, 384)), "a=43 L=5 sweep census")

    # Exact e mod 20 integrality check for T_3 = G^(1/2) and T_4 = G^(1/5) at q = 2^e, G = 2^(e*(2^e + 1)).
    good_exps = []
    bad_exps = 0
    for e in range(1, 41):
        g_log = e * ((1 << e) + 1)
        both_int = (g_log % 2 == 0) and (g_log % 5 == 0)
        same(both_int, (e % 20) in (0, 2, 6, 10, 14, 18), "T3 and T4 integrality mod 20")
        if both_int:
            good_exps.append(e)
        else:
            bad_exps += 1
    same((len(good_exps), bad_exps, 4 in good_exps, 2 in good_exps), (12, 28, False, True), "q=16 fails G^(1/5) integrality")

    # 4x4 sheared integer minor (I_4 + J_4, det = 5) on {0..7}^4 vs 4-layer collinear repeat.
    same(det_int(DENSE4), 5, "det(I_4 + J_4) = 5")
    size = 8
    steps4 = (3, 3, 2, 2)
    seen = set()
    vols = [0, 0, 0, 0]
    fibers = [set() for _ in range(4)]
    hits_lo = hits_hi = col_hits = 0
    for pt in product(range(size), repeat=4):
        vals = tuple(dot(row, pt) for row in DENSE4)
        check(vals not in seen, "4x4 integer injectivity")
        seen.add(vals)
        d0, d1, d2, d3 = vals
        if -2 <= d0 - 17 < 4:
            col_hits += 1
        centers = (
            14,
            15 + 4 * (14 - d0),
            16 + 3 * (15 - d1) - 5 * (14 - d0),
            17 + 2 * (16 - d2) + 4 * (15 - d1) - 3 * (14 - d0),
        )
        for idx in range(4):
            off = vals[idx] - centers[idx]
            if not (-steps4[idx] <= off < 2 * steps4[idx]):
                break
            fibers[idx].add(vals[:idx])
            vols[idx] += 1
            if idx == 3:
                hits_lo += int(off == -steps4[idx])
                hits_hi += int(off == 2 * steps4[idx] - 1)
    upper4 = 1
    for st in steps4:
        upper4 *= 3 * st
    same((len(seen), tuple(vols), upper4, tuple(len(f) for f in fibers)), (4096, (1988, 420, 56, 21), 2916, (1, 4, 8, 18)), "4x4 sheared volume")
    same((hits_lo, hits_hi, col_hits), (4, 4, 1444), "4th-layer endpoints and collinear hits")

    # #379 within-sunflower private-petal nonsingularity + B_r^k vs Erdos-Rado + cross-sunflower K_m cycle counterexample!
    sun_vecs = (
        (7, -5, 3, 0, 0, 0),
        (-4, 9, 0, -2, 0, 0),
        (11, 6, 0, 0, 5, 0),
        (-8, -3, 0, 0, 0, 4),
    )
    supps = tuple(frozenset(c for c, val in enumerate(v) if val != 0) for v in sun_vecs)
    core_set = frozenset((0, 1))
    for i_s in range(4):
        same(supps[i_s] - core_set, frozenset((2 + i_s,)), "singleton private petal")
        for j_s in range(i_s + 1, 4):
            same(supps[i_s] & supps[j_s], core_set, "exact pairwise sunflower core")
    petal_cols = (2, 3, 4, 5)
    petal_minor = tuple(tuple(v[c] for c in petal_cols) for v in sun_vecs)
    same(det_int(petal_minor), -120, "sunflower private-petal minor det")

    # Cross-sunflower counterexample (kappa=2, M_mult=1): triangle {e0-e1, e1-e2, e0-e2} on 5 words has all 10 3x3 minors = 0!
    edge_cycle = (
        (1, -1, 0, 0, 0),
        (0, 1, -1, 0, 0),
        (1, 0, -1, 0, 0),
    )
    edge_supps = tuple(frozenset(c for c, val in enumerate(v) if val != 0) for v in edge_cycle)
    same((len(set(edge_supps)), tuple(len(s) for s in edge_supps)), (3, (2, 2, 2)), "kappa=2 unique-support triangle")
    nonzero_minors = sum(
        det_int(tuple(tuple(v[c] for c in cols) for v in edge_cycle)) != 0
        for cols in combinations(range(5), 3)
    )
    same(nonzero_minors, 0, "cross-sunflower cycle vanishes on all 3x3 minors")

    # Pointer-arity comparison without algebraic cancellation of k = q + 1:
    same(Q((3 ** 5) * factorial(5), 4 ** 5), Q(3645, 128), "concrete q=4 k=5 Erdos-Rado exceeds G")
    log_q = 12
    k_ptr = (1 << log_q) + 1
    same((k_ptr, 64 * k_ptr), (4097, 262208), "k_ptr uncancelled bit count")
    log_q_big = 2048
    k_big = (1 << log_q_big) + 1
    same(((k_big - 1).bit_length(), k_big & 1, Q(64 * k_big, k_big * log_q_big)), (2049, 1, Q(1, 32)), "k_big uncancelled G^o(1) ratio")
    return sw21[0], sw43_4[0], sw43_5[0], vols[3], len(good_exps)


def decode_coset_downward(residue, pred, modulus, bound):
    candidates = tuple(d for d in range(-bound, bound + 1) if d % modulus == residue)
    return min(candidates, key=lambda d: (abs(Q(d) - pred), d))


@cache
def correlated_and_digitcut_stop():
    # Loop 4: 4-channel r=1/2 aligned-cap discrete witness (Gram det = 5/16 > 0) vs signal-conditioned product.
    gram4 = tuple(tuple(Q(1) if i == j else Q(1, 2) for j in range(4)) for i in range(4))
    scaled_gram = tuple(tuple(int(2 * gram4[i][j]) for j in range(4)) for i in range(4))
    same(Q(det_int(scaled_gram), 16), Q(5, 16), "equicorrelated 4x4 Gram det 5/16")
    marg_hits = sum(z + xi <= 2 for z, xi in product(range(8), repeat=2))
    mu = Q(marg_hits, 64)
    same(mu, Q(3, 32), "marginal cap probability")
    joint_num = 0
    for z in range(8):
        fiber_1d = sum(z + xi <= 2 for xi in range(8))
        fiber_4d = sum(all(z + xi <= 2 for xi in xis) for xis in product(range(8), repeat=4))
        same(fiber_4d, fiber_1d ** 4, "signal-conditioned fiber product")
        joint_num += fiber_4d
    joint_prob = Q(joint_num, 8 ** 5)
    same((joint_prob, joint_prob / (mu ** 4)), (Q(49, 16384), Q(3136, 81)), "unconditioned r=1/2 beats mu^4 by 3136/81")

    # Loop 5: STOP 66W.digitdec -> 66N.digitcut!
    m_rem = 16
    tot_mass = 1 << m_rem
    w_input_err = 0
    for weight in range(m_rem + 1):
        pred_66w = Q(weight)
        if decode_coset_downward(weight % 2, pred_66w, 2, m_rem) != weight:
            w_input_err += comb(m_rem, weight)
    same(w_input_err, 0, "66W input-reading zero error")

    blind_failures = []
    attained_counts = []
    for q_mod in (2, 4):
        bayes_hits = sum(
            max(comb(m_rem, k) for k in range(res, m_rem + 1, q_mod))
            for res in range(q_mod)
        )
        bayes_fail = Q(tot_mass - bayes_hits, tot_mass)
        coset_hits = sum(
            comb(m_rem, weight) for weight in range(m_rem + 1)
            if decode_coset_downward(weight % q_mod, Q(8), q_mod, m_rem) == weight
        )
        same(Q(tot_mass - coset_hits, tot_mass), bayes_fail, "constant-mean decodeCoset attains Bayes ceiling")
        att_cnt = tested_c = 0
        for half_c in range(2 * m_rem + 1):
            tested_c += 1
            c_val = Q(half_c, 2)
            c_hits = sum(
                comb(m_rem, w) for w in range(m_rem + 1)
                if decode_coset_downward(w % q_mod, c_val, q_mod, m_rem) == w
            )
            c_fail = Q(tot_mass - c_hits, tot_mass)
            check(c_fail >= bayes_fail, "Bayes ceiling lower-bounds all leaf constants")
            att_cnt += int(c_fail == bayes_fail)
        same(tested_c, 33, "all 33 half-integer leaf constants audited")
        blind_failures.append(bayes_fail)
        attained_counts.append(att_cnt)
    same((tuple(blind_failures), tuple(attained_counts)), ((Q(20613, 32768), Q(10889, 32768)), (4, 4)), "message-blind coset failure rates")

    # Witness C2: marks8 = {0, 8, ..., 56} on [0, 64) dynamically yields 8 unmarked gaps of exact mass 7/64 each!
    m_vert = 6
    b_budget_states = 1 << 4
    t4_rate = 4
    marks8 = frozenset(8 * j for j in range(8))
    gap_bins = Counter(sum(m < val for m in marks8) for val in range(64) if val not in marks8)
    same((len(marks8), len(gap_bins), min(gap_bins.values()), max(gap_bins.values())), (8, 8, 7, 7), "exact 7/64 unmarked prior gaps")
    prior_unmarked_gap = Q(max(gap_bins.values()), 64)
    same(Q(1, t4_rate) - prior_unmarked_gap, Q(9, 64), "prior gaps slack below 1/T_4")
    fiber_vals = tuple(24 + d for d in range(8) if (24 + d) not in marks8)
    same(len(fiber_vals), 7, "seven unmarked fiber values on w0=3")
    post_gap_mass = Q(len(fiber_vals), 8)
    same(post_gap_mass - Q(1, t4_rate), Q(5, 8), "collinear type-4 jump excess above 1/T_4")
    residue_vectors = 1 << m_vert
    same(residue_vectors - b_budget_states, 48, "joint residue state excess over B")
    return joint_prob, blind_failures[0], blind_failures[1], residue_vectors


def lit_true(mask, lit):
    bit = (mask >> (abs(lit) - 1)) & 1
    return bool(bit) if lit + abs(lit) else not bool(bit)


def violates_ban(mask, word):
    return all(lit_true(mask, lit) for lit in word)


def solve_w_oracle(n_vars, bans, extra_quats=0, custom_seeds=None):
    models = tuple(range(1 << n_vars))
    if any(not any(violates_ban(m, w) for w in bans) for m in models):
        raise RuntimeError("expected unsatisfiable ban system")
    lits = tuple(v for i in range(1, n_vars + 1) for v in (i, -i))
    if custom_seeds is None:
        seeds = (
            (frozenset(),)
            + tuple(frozenset((a,)) for a in lits)
            + tuple(frozenset((a, b)) for idx, a in enumerate(lits) for b in lits[idx + 1:] if a != -b)
        )
    else:
        seeds = tuple(frozenset(s) for s in custom_seeds)
    pass_hist = Counter()
    eligible = empty_fails = clash_fails = 0
    for seed in seeds:
        if any(w <= seed for w in bans if len(w) <= 2):
            continue
        eligible += 1
        pins = set(seed)
        for passes in range(1, len(lits)):
            base_vis = []
            quats = []
            hit_empty = False
            for w in bans:
                if any(-lit in pins for lit in w):
                    continue
                rem = w - pins
                if not rem:
                    hit_empty = True
                    break
                if len(rem) <= 3:
                    base_vis.append(w)
                elif len(rem) == 4:
                    quats.append(w)
            if hit_empty:
                empty_fails += 1
                break
            pin_models = tuple(m for m in models if all(lit_true(m, lit) for lit in pins))
            queries = tuple(combinations(quats, min(extra_quats, len(quats))))
            exports = set()
            query_unsat = False
            for extra in queries:
                active = tuple(base_vis) + extra
                surv = tuple(m for m in pin_models if not any(violates_ban(m, w) for w in active))
                if not surv:
                    query_unsat = True
                else:
                    for lit in lits:
                        if lit not in pins and -lit not in pins:
                            if all(lit_true(m, lit) for m in surv):
                                exports.add(lit)
            if query_unsat:
                empty_fails += 1
                break
            if any(-lit in exports for lit in exports):
                clash_fails += 1
                break
            if not exports:
                pass_hist[passes] += 1
                break
            pins |= exports
        else:
            raise RuntimeError("pass bound exceeded")
    return eligible, empty_fails, clash_fails, tuple(pass_hist[p] for p in (1, 2, 3))


@cache
def ternary_pure_guard_audit():
    # Loop 6 bonus: g=6 p=2 pure-guard pair-seed closure (where corner seeds stall!), g<=5 p=3 closure, Fano rank-3 collapse, and 10-sign W_0/W_1.
    same(tuple((1 << (g - 1)) - 4 * g for g in (3, 4, 5, 6)), (-8, -8, -4, 8), "pure-guard + 3-payload g>=6 exact slack")

    # 1) g=6, p=2 witness: all 4 payload-corner seeds STALL (0 failures), yet 56/60 pure-guard pair seeds close it under W_0!
    bans_g6_p2 = []
    corner_seeds_p2 = ((7, 8), (7, -8), (-7, 8), (-7, -8))
    for corner, guards in zip(corner_seeds_p2, ((1, 2), (-1, 2), (1, -2), (-1, -2)), strict=True):
        for u in guards:
            bans_g6_p2.append(frozenset((u, *corner)))
    for sgn in product((1, -1), repeat=4):
        bans_g6_p2.append(frozenset(sgn[idx] * (3 + idx) for idx in range(4)))
    bans_g6_p2 = tuple(bans_g6_p2)
    _, c_emp, c_cl, _ = solve_w_oracle(8, bans_g6_p2, 0, corner_seeds_p2)
    guard_lits6 = tuple(v for i in range(1, 7) for v in (i, -i))
    guard_pairs6 = tuple((a, b) for idx, a in enumerate(guard_lits6) for b in guard_lits6[idx + 1:] if a != -b)
    el_gp, gp_emp, gp_cl, _ = solve_w_oracle(8, bans_g6_p2, 0, guard_pairs6)
    same((c_emp + c_cl, el_gp, gp_emp + gp_cl), (0, 60, 56), "g=6 p=2 corner stall vs pure-guard pair closure")

    # 2) Asymmetric non-antipodal pure-guard + 3-payload systems at g=4 (7 signs) and g=5 (8 signs).
    corners3_7 = tuple(product((5, -5), (6, -6), (7, -7)))
    b_g4 = ((1, 2), (-1, 2, 3), (2, -3, 4), (-2, -3, 4), (1, -3, -4), (-1, -2, -4), (1, 3, 4), (-1, 2, -3, -4))
    bans_g4 = [frozenset((-1, -2)), frozenset((-1, -2, -3, -4)), frozenset((1, 2, 3, 4)), frozenset((1, -2, 3, -4))]
    for corner, guards in zip(corners3_7, b_g4, strict=True):
        for u in guards:
            bans_g4.append(frozenset((u, *corner)))
    for m in range(1 << 7):
        if not any(violates_ban(m, w) for w in bans_g4):
            bans_g4.append(frozenset(i if ((m >> (i - 1)) & 1) else -i for i in range(1, 5)))
    _, emp_g4, cl_g4, _ = solve_w_oracle(7, tuple(bans_g4), 0)
    same((len(bans_g4), emp_g4 + cl_g4), (36, 89), "g=4 (7 signs) asymmetric pure-guard + 3-payload exact fails")

    corners3_8 = tuple(product((6, -6), (7, -7), (8, -8)))
    b_g5 = ((1, 2, 3), (-1, 2, 4), (2, -3, 5), (-2, -4, 5), (1, -4, -5), (-1, -3, -5), (3, 4, -5), (-1, 2, -3, 5))
    bans_g5 = [frozenset((-1, -2, -3, -4)), frozenset((-2, -3, -4, -5)), frozenset((1, 2, 3, 4)), frozenset((1, -2, 3, -5))]
    for corner, guards in zip(corners3_8, b_g5, strict=True):
        for u in guards:
            bans_g5.append(frozenset((u, *corner)))
    for m in range(1 << 8):
        if not any(violates_ban(m, w) for w in bans_g5):
            bans_g5.append(frozenset(i if ((m >> (i - 1)) & 1) else -i for i in range(1, 5)))
    _, emp_g5, cl_g5, _ = solve_w_oracle(8, tuple(bans_g5), 0)
    same((len(bans_g5), emp_g5 + cl_g5), (41, 109), "g=5 (8 signs) asymmetric pure-guard + 3-payload exact fails")

    # 3) Fano lines have F_2-rank 4 ([7,4,3] Hamming), while weight-4 Fano complements have F_2-rank 3 ([7,3,4] simplex, 7 3-row deps!).
    fano_lines = ((1, 2, 4), (2, 3, 5), (3, 4, 6), (4, 5, 7), (5, 6, 1), (6, 7, 2), (7, 1, 3))
    line_masks = tuple(sum(1 << (v - 1) for v in line) for line in fano_lines)
    comp_masks = tuple(0b1111111 ^ m for m in line_masks)
    dep3_count = sum((a ^ b ^ c) == 0 for a, b, c in combinations(comp_masks, 3))
    same((f2_rank(line_masks), f2_rank(comp_masks), dep3_count), (4, 3, 7), "Fano line rank 4 vs complement rank 3")
    fano_bans = []
    for idx, line in enumerate(fano_lines):
        blk = tuple(v for v in range(1, 8) if v not in line)
        rhs = int(idx == 6)
        for bits in range(16):
            if (bits.bit_count() % 2) != rhs:
                fano_bans.append(frozenset(blk[j] if ((bits >> j) & 1) else -blk[j] for j in range(4)))
    same((len(fano_bans), fano_bans[0], fano_bans[-1]), (56, frozenset((3, -5, -6, -7)), frozenset((2, 4, 5, 6))), "Fano 4-XOR exact ban words")
    _, emp_fano, cl_fano, _ = solve_w_oracle(7, tuple(fano_bans), 0)
    same(emp_fano + cl_fano, 80, "7-var Fano-complement 4-XOR exact fails")

    # 4) 60N's 10-sign witness: stalls W_0 on all 201 seeds (139, 61, 1) and closes at W_1 with 75 empty + 14 clash = 89 failures!
    src = (-7, 4, 3)
    steps_10 = (
        (src, (1, -7, 3)),
        ((1, -7, 3), (1, 2, 3)),
        (src, (-1, 4, -2)),
        ((-1, 4, -2), (-1, 4, 5)),
        (src, (3, 5, -7)),
        ((3, 5, -7), (-2, 5, 6)),
        ((-2, 5, 6), (-2, -4, 6)),
        (src, (1, -2, -7)),
        ((1, -2, -7), (4, -7, -6)),
        ((4, -7, -6), (-3, -5, -6)),
    )
    finals = ((1, 2, 3), (-1, 4, 5), (-2, -4, 6), (-3, -5, -6))
    bans_10 = [frozenset(-x for x in src)]
    for g_cl, d_cl in steps_10:
        d_set = set(d_cl)
        for u in g_cl:
            if u not in d_set:
                bans_10.append(frozenset((u, *(-x for x in d_cl))))
    for s8, s9, s10 in product((1, -1), repeat=3):
        z = (8 * s8, 9 * s9, 10 * s10)
        cls_idx = 2 * int(s8 != s9) + int(s8 != s10)
        for u in finals[cls_idx]:
            bans_10.append(frozenset((u, *z)))
    same(len(bans_10), 40, "60N 40-word residual antichain")
    el10, emp10_w0, cl10_w0, hist10 = solve_w_oracle(10, tuple(bans_10), 0)
    _, emp10_w1, cl10_w1, _ = solve_w_oracle(10, tuple(bans_10), 1)
    same((el10, emp10_w0 + cl10_w0, hist10, emp10_w1, cl10_w1), (201, 0, (139, 61, 1), 75, 14), "10-sign W_0 stall vs W_1 empty/clash split")
    return gp_emp + gp_cl, emp_g4 + cl_g4, emp_g5 + cl_g5, emp_fano + cl_fano, hist10, (emp10_w1, cl10_w1)


def negative_controls(witness):
    changes = (
        ("strict_drop_gt_1", "exact_drop_threshold", "drop_at", Q(3, 2)),
        ("early_drop_half", "exact_drop_threshold", "drop_at", Q(1, 2)),
        ("miss_strict_failures", "strict_drop_census", "strict_fails", 0),
        ("miss_non_omit_overcharge", "non_omit_census", "non_omit_fails", 0),
        ("inflate_eq_psd_to_n", "equality_psd_rank", "eq_psd_rank", 16),
        ("underprice_eq_bit_deficit", "equality_bit_rank", "eq_bit_rank_16", 4),
        ("flip_surplus_sign", "surplus_unit", "surplus_plus", -1),
        ("zero_surplus", "surplus_unit", "surplus_plus", 0),
        ("ignore_disconnected_base", "connected_guardrail", "disc_base_k3", 0),
        ("wrong_layer_ratio", "layer_binomial", "layer_ratio_k2", Q(1)),
        ("overstretch_two_rate_p", "two_rate_p_bound", "two_rate_cap", Q(7, 8)),
        ("understate_two_rate_p", "two_rate_p_bound", "two_rate_cap", Q(3, 4)),
        ("wrong_two_rate_extremum", "two_rate_extremum", "two_rate_max_79", Q(1)),
        ("break_helstrom_order", "helstrom_chain", "helstrom_l2", (Q(20), Q(43, 5), Q(197, 25))),
        ("wrong_psd_split_c4", "psd_split_constant", "psd_c4", 4),
        ("collapse_matching_rho_1", "shifted_matching_pos", "match_min_shift", Q(1)),
        ("drop_matching_shift_zero", "shifted_matching_pos", "match_min_shift", Q(0)),
        ("shift_matching_half", "shifted_matching_pos", "match_min_shift", Q(1, 2)),
        ("flip_farkas_sign", "farkas_depth_zero", "farkas_const", Q(1)),
        ("lose_clock_tightness", "clock_tight_count", "clock_tight", 0),
        ("premature_fixed_l4_a42", "fixed_prefix_a43", "a_min_l4_fixed", 42),
        ("premature_reopt_l4_a20", "reopt_l4_a21", "a_min_l4_reopt", 20),
        ("premature_reopt_l5_a42", "reopt_l5_a43", "a_min_l5_reopt", 42),
        ("premature_reopt_l6_a82", "reopt_l6_a83", "a_min_l6_reopt", 82),
        ("corrupt_nu_star_4", "closed_form_nu4", "nu_star_4", Q(49, 1138)),
        ("allow_q16_e4_integrality", "integrality_mod20", "mod20_exps", (0, 2, 4, 6, 10, 14, 18)),
        ("singular_4layer_minor", "minor4_nonsingular", "minor4_det", 0),
        ("corrupt_minor4_volume", "minor4_volume", "minor4_vol", 64),
        ("collinear_sunflower_petals", "sunflower_petals", "sunflower_det", 0),
        ("wrong_fano_comp_rank4", "fano_simplex_rank3", "fano_comp_rank", 4),
        ("assume_product_on_correlated", "aligned_cap_boost", "corr4_boost", Q(1)),
        ("claim_digitcut_ports_zero_err", "digitcut_blind_fail", "digitcut_fail_q2", Q(0)),
        ("fit_residues_in_budget", "digitcut_entropy_overflow", "digitcut_residues", 16),
        ("claim_8sign_pure_guard_stall", "pure_guard_g6", "pure_guard_min_g", 5),
        ("drop_w1_clash_branch", "ten_sign_w1_closure", "ten_sign_w1_split", (89, 0)),
    )
    return {name: (key, {**witness, field: value}) for name, key, field, value in changes}


def data_checks():
    witness = dict(
        drop_at=Q(1),
        strict_fails=169,
        non_omit_fails=169,
        eq_psd_rank=2,
        eq_bit_rank_16=8,
        surplus_plus=1,
        disc_base_k3=2,
        layer_ratio_k2=Q(2),
        two_rate_cap=Q(7, 9),
        two_rate_max_79=Q(13699, 13824),
        helstrom_l2=(Q(197, 25), Q(43, 5), Q(20)),
        psd_c4=8,
        match_min_shift=Q(1, 3),
        farkas_const=Q(-1),
        clock_tight=6,
        a_min_l4_fixed=43,
        a_min_l4_reopt=21,
        a_min_l5_reopt=43,
        a_min_l6_reopt=83,
        nu_star_4=Q(9604, 115761),
        mod20_exps=(0, 2, 6, 10, 14, 18),
        minor4_det=5,
        minor4_vol=21,
        sunflower_det=-120,
        fano_comp_rank=3,
        corr4_boost=Q(3136, 81),
        digitcut_fail_q2=Q(20613, 32768),
        digitcut_residues=64,
        pure_guard_min_g=6,
        ten_sign_w1_split=(75, 14),
    )
    rules = {
        "exact_drop_threshold": lambda w: w["drop_at"] == Q(1),
        "strict_drop_census": lambda w: w["strict_fails"] == debt_and_equality()[1],
        "non_omit_census": lambda w: w["non_omit_fails"] == debt_and_equality()[2],
        "equality_psd_rank": lambda w: w["eq_psd_rank"] == 2,
        "equality_bit_rank": lambda w: w["eq_bit_rank_16"] == 2 * 4,
        "surplus_unit": lambda w: w["surplus_plus"] == (6 * 3 - 6) - (6 * 3 - 7),
        "connected_guardrail": lambda w: w["disc_base_k3"] == core_tree_slack(3, frozenset(), 0, False)[1],
        "layer_binomial": lambda w: w["layer_ratio_k2"] == Q((4 * 2 + 3) - 1, (4 * 2 + 3) - 8 + 2),
        "two_rate_p_bound": lambda w: (1 + w["two_rate_cap"]) * Q(9, 16) == Q(1),
        "two_rate_extremum": lambda w: w["two_rate_max_79"] == slack_surplus_and_two_rate()[3],
        "helstrom_chain": lambda w: w["helstrom_l2"] == (Q(197, 25), Q(43, 5), Q(20)),
        "psd_split_constant": lambda w: w["psd_c4"] == (1 << (4 - 1)),
        "shifted_matching_pos": lambda w: w["match_min_shift"] == psd_and_polytope_clock()[2],
        "farkas_depth_zero": lambda w: w["farkas_const"] == Q(-1),
        "clock_tight_count": lambda w: w["clock_tight"] == psd_and_polytope_clock()[4],
        "fixed_prefix_a43": lambda w: w["a_min_l4_fixed"] == min_a_for_nu(Q(49, 1138)),
        "reopt_l4_a21": lambda w: w["a_min_l4_reopt"] == min_a_for_nu(nu_star_ledger(4)),
        "reopt_l5_a43": lambda w: w["a_min_l5_reopt"] == min_a_for_nu(nu_star_ledger(5)),
        "reopt_l6_a83": lambda w: w["a_min_l6_reopt"] == min_a_for_nu(nu_star_ledger(6)),
        "closed_form_nu4": lambda w: w["nu_star_4"] == nu_star_ledger(4),
        "integrality_mod20": lambda w: w["mod20_exps"] == tuple(e for e in range(20) if (e * ((1 << e) + 1)) % 10 == 0),
        "minor4_nonsingular": lambda w: w["minor4_det"] == det_int(DENSE4),
        "minor4_volume": lambda w: w["minor4_vol"] == multilayer_and_sunflowers()[3],
        "sunflower_petals": lambda w: w["sunflower_det"] == -120,
        "fano_simplex_rank3": lambda w: w["fano_comp_rank"] == 3,
        "aligned_cap_boost": lambda w: w["corr4_boost"] == correlated_and_digitcut_stop()[0] / (Q(3, 32) ** 4),
        "digitcut_blind_fail": lambda w: w["digitcut_fail_q2"] == correlated_and_digitcut_stop()[1],
        "digitcut_entropy_overflow": lambda w: w["digitcut_residues"] == correlated_and_digitcut_stop()[3],
        "pure_guard_g6": lambda w: (1 << (w["pure_guard_min_g"] - 1)) - 4 * w["pure_guard_min_g"] == 8,
        "ten_sign_w1_closure": lambda w: w["ten_sign_w1_split"] == ternary_pure_guard_audit()[5],
    }
    return witness, rules, negative_controls(witness)


def main():
    print("debt_eq", debt_and_equality(), "surplus", slack_surplus_and_two_rate())
    print("psd_clock", psd_and_polytope_clock(), "multilayer", multilayer_and_sunflowers())
    print("corr_stop", correlated_and_digitcut_stop(), "ternary", ternary_pure_guard_audit())
    good, rules, damage = data_checks()
    same(len(damage), 35, "corruptions")
    for name, rule in rules.items():
        check(rule(good), name)
    for name, (key, obj) in damage.items():
        same(next((k for k, test in rules.items() if not test(obj)), None), key, name)
    print("targeted", len(damage))


if __name__ == "__main__":
    main()
