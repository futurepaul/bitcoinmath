#!/usr/bin/env python3
"""
Independent Python verifier for Track 43:
  - Flagship 1: Degree-limit mixed-difference & bivector-contraction theorem (random & structured circuits)
  - Flagship 2: Exact pure-D-blade single-output family pureBladeTarget D (MC = B2 NL = D, D = 4, 5, 6)
  - Flagship 3: Pure-D-blade zero-double-contraction bivDimTarget D (MC >= D, exact 3 at D = 3, D = 3, 4, 5)
  - Flagship 4/5: Universal s = 1 spare-gate exterior dichotomy & multi-output MC >= D + m
  - Flagship 6: Single-output minimal-variable s1SingleTarget D (N = D + 3, MC >= D + 1, exact 4 at D = 3)
  - Flagship 7: Multi-output s1MultiDisjointTarget D r (MC >= D + r)
  - Flagship 8: Minimal-shared-variable GF(2^m) Hodge-dual trilinear family (N = 3m = D + 3, MC >= 4m - 3)
  - Rim Walls 43A, 43B, 43C & explicit negative controls

Run with: taskset -c 7 python3 -W error -B verify_track43.py
"""

from __future__ import annotations

import itertools
import random
import sys
from typing import Dict, List, Sequence, Set, Tuple


def gf2_rank(rows: Sequence[int]) -> int:
    """Compute GF(2) rank of a list of integer bitmasks."""
    basis: List[int] = []
    for r in rows:
        x = r
        for b in basis:
            if (x ^ b) < x:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


def mobius_anf(tt: List[int], n: int) -> List[int]:
    """Fast Mobius transform over GF(2): truth table (len 2^n) -> ANF coefficients."""
    a = list(tt)
    for i in range(n):
        step = 1 << i
        for base in range(0, 1 << n, step << 1):
            for j in range(step):
                a[base + j + step] ^= a[base + j]
    return a


def anf_degree(anf: Sequence[int]) -> int:
    deg = -1
    for m, c in enumerate(anf):
        if c:
            d = m.bit_count()
            if d > deg:
                deg = d
    return deg


def eval_anf_from_monoms(monoms: Sequence[int], n: int) -> List[int]:
    """Given list of monomial bitmasks (XORed together), return truth table of length 2^n."""
    anf = [0] * (1 << n)
    for m in monoms:
        anf[m] ^= 1
    return mobius_anf(anf, n)


def eval_mc_circuit(
    n: int,
    gates: Sequence[Tuple[Tuple[int, int], Tuple[int, int]]],
    out_aff: Tuple[int, int],
) -> List[int]:
    """
    Evaluate an MCProgram + single output MCAffine on all 2^n inputs.
    Each affine form is (const_bit, wire_mask).
    """
    tt = [0] * (1 << n)
    for x in range(1 << n):
        wires = x
        for idx, ((cL, mL), (cR, mR)) in enumerate(gates):
            vL = cL ^ ((wires & mL).bit_count() & 1)
            vR = cR ^ ((wires & mR).bit_count() & 1)
            if vL & vR:
                wires |= 1 << (n + idx)
        cO, mO = out_aff
        tt[x] = cO ^ ((wires & mO).bit_count() & 1)
    return tt


def bool_diff_tt(tt: Sequence[int], u: int) -> List[int]:
    return [tt[x ^ u] ^ tt[x] for x in range(len(tt))]


def div_codim_and_ess_dim_from_anf(anf: Sequence[int], n: int, d: int) -> Tuple[int, int]:
    """
    For H of degree <= d on n variables:
      - div_dim: dimension of {l in F_2^n : evalLin(l) * H in PolyLe(n, d)}
        (equals n - rank of linear map l |-> top_{d+1}(evalLin(l) * H)).
      - ess_dim: rank of linear map u |-> top_{d-1}(boolDiff(u, H))
        (equals codimension of {u in F_2^n : boolDiff(u, H) in PolyLe(n, d - 2)}).
    """
    monoms_d = [m for m, c in enumerate(anf) if c and m.bit_count() == d]

    # Linear divisor map: for each (d+1)-mask P, row is mask of i such that i in P and (P ^ (1<<i)) in monoms_d.
    div_rows_dict: Dict[int, int] = {}
    for m in monoms_d:
        for i in range(n):
            bit = 1 << i
            if not (m & bit):
                p = m | bit
                div_rows_dict[p] = div_rows_dict.get(p, 0) ^ bit
    div_rank = gf2_rank(list(div_rows_dict.values()))
    div_dim = n - div_rank

    # Essential dimension map: for each (d-1)-mask A, row is mask of i such that i not in A and (A | (1<<i)) in monoms_d.
    ess_rows_dict: Dict[int, int] = {}
    for m in monoms_d:
        for i in range(n):
            bit = 1 << i
            if m & bit:
                a = m ^ bit
                ess_rows_dict[a] = ess_rows_dict.get(a, 0) ^ bit
    ess_dim = gf2_rank(list(ess_rows_dict.values()))
    return div_dim, ess_dim


def div_codim_and_ess_dim_from_triples(triples: Sequence[Tuple[int, int, int]], n: int) -> Tuple[int, int]:
    r"""
    Fast sparse version for H = sum_{(a,b,c) in triples} monom(univ \ {a,b,c}) of degree D = n - 3.
    Avoids 2^n truth tables so works cleanly up to n = 15+.
    """
    # Deduplicate mod 2
    tset: Set[Tuple[int, int, int]] = set()
    for t in triples:
        st = tuple(sorted(t))
        assert len(set(st)) == 3
        if st in tset:
            tset.remove(st)
        else:
            tset.add(st)

    # Divisor equations indexed by 2-subsets {p, q} (compl of (D+1)-faces)
    div_rows_dict: Dict[Tuple[int, int], int] = {}
    for a, b, c in tset:
        for pair, third in [((a, b), c), ((a, c), b), ((b, c), a)]:
            div_rows_dict[pair] = div_rows_dict.get(pair, 0) ^ (1 << third)
    div_rank = gf2_rank(list(div_rows_dict.values()))
    div_dim = n - div_rank

    # Essential-dim equations indexed by 4-subsets Q (compl of (D-1)-faces)
    ess_rows_dict: Dict[Tuple[int, int, int, int], int] = {}
    for a, b, c in tset:
        t_bits = (1 << a) | (1 << b) | (1 << c)
        for k in range(n):
            if not (t_bits & (1 << k)):
                q = tuple(sorted((a, b, c, k)))
                ess_rows_dict[q] = ess_rows_dict.get(q, 0) ^ (1 << k)
    ess_dim = gf2_rank(list(ess_rows_dict.values()))
    return div_dim, ess_dim


def gf2_basis(rows: Sequence[int]) -> List[int]:
    """Return a linearly independent subset of `rows` over GF(2) (echelon basis of span)."""
    pivots: List[int] = []
    chosen: List[int] = []
    for r in rows:
        x = r
        for b in pivots:
            if (x ^ b) < x:
                x ^= b
        if x:
            pivots.append(x)
            pivots.sort(reverse=True)
            chosen.append(r)
    return chosen


def complete_gf2_basis(ann_basis: Sequence[int], n: int) -> List[int]:
    """
    Given a linearly independent list `ann_basis` of length (n - d) in F_2^n,
    return columns [e_0, ..., e_{d-1}, a_0, ..., a_{n-d-1}] forming an invertible n x n matrix
    whose last (n - d) columns are `ann_basis`.
    """
    pivots: List[int] = []
    for r in ann_basis:
        x = r
        for b in pivots:
            if (x ^ b) < x:
                x ^= b
        assert x != 0
        pivots.append(x)
        pivots.sort(reverse=True)
    comp: List[int] = []
    for i in range(n):
        vec = 1 << i
        x = vec
        for b in pivots:
            if (x ^ b) < x:
                x ^= b
        if x:
            pivots.append(x)
            pivots.sort(reverse=True)
            comp.append(vec)
    assert len(comp) + len(ann_basis) == n
    return comp + list(ann_basis)


def pullback_tt(tt: Sequence[int], cols: Sequence[int]) -> List[int]:
    """Pull back truth table H along linear bijection z |-> sum_j z_j * cols[j]."""
    n = len(cols)
    out = [0] * (1 << n)
    for z in range(1 << n):
        x = 0
        m = z
        j = 0
        while m:
            if m & 1:
                x ^= cols[j]
            m >>= 1
            j += 1
        out[z] = tt[x]
    return out


def biv_contract4_id(beta_u: Dict[Tuple[int, int], int], beta_v: Dict[Tuple[int, int], int], d: int) -> Dict[int, int]:
    """
    Compute exact degree-(d - 4) coefficients of contractBiv4(idMat d, beta_u, beta_v)
    over GF(2) as a map {monomial_mask -> coeff_bit}.
    """
    full = (1 << d) - 1
    out: Dict[int, int] = {}
    for (i1, j1), c1 in beta_u.items():
        if not c1:
            continue
        s1 = (1 << i1) | (1 << j1)
        for (i2, j2), c2 in beta_v.items():
            if not c2 or (s1 & ((1 << i2) | (1 << j2))):
                continue
            m = full ^ s1 ^ (1 << i2) ^ (1 << j2)
            out[m] = out.get(m, 0) ^ 1
    return {m: c for m, c in out.items() if c}


def check_degree_limit_contractions(tt: Sequence[int], n: int, d: int) -> Tuple[bool, str, int, int]:
    """
    Independently verify ALL four conclusions of Flagship 1 in adapted coordinates [I_d | 0]:
      1. Pure d-blade top part (div_dim == d, ess_dim == d, exact top monomial x'_0...x'_{d-1}).
      2. Single-contraction identity Delta_u H' === contractBiv2(idMat d, beta(u)) (mod deg < d - 2)
         across ALL degree-(d - 2) monomials (no leakage onto y' variables).
      3. Double-contraction identity Delta_u Delta_v H' === contractBiv4(idMat d, beta(u), beta(v))
         (mod deg < d - 4) across ALL degree-(d - 4) monomials and ALL annihilating pairs (u, v).
      4. Bivector-space dimension cap dim span{beta(u)} <= d - 2 (for d >= 3).
    Returns (ok, reason, biv_dim, nonzero_double_contractions).
    """
    anf = mobius_anf(list(tt), n)
    if anf_degree(anf) != d:
        return False, f"degree {anf_degree(anf)} != {d}", 0, 0
    div_dim, ess_dim = div_codim_and_ess_dim_from_anf(anf, n, d)
    if ess_dim != d or div_dim != d:
        return False, f"not pure {d}-blade (div={div_dim}, ess={ess_dim})", 0, 0

    ann_dirs = [u for u in range(1, 1 << n) if anf_degree(mobius_anf(bool_diff_tt(tt, u), n)) <= d - 2]
    if len(ann_dirs) != (1 << (n - d)) - 1:
        return False, f"unexpected annihilator count {len(ann_dirs)}", 0, 0

    ann_basis = gf2_basis(ann_dirs)
    assert len(ann_basis) == n - d
    cols = complete_gf2_basis(ann_basis, n)
    tt_p = pullback_tt(tt, cols)
    anf_p = mobius_anf(tt_p, n)

    full_d = (1 << d) - 1
    top_d = [m for m, c in enumerate(anf_p) if c and m.bit_count() == d]
    if top_d != [full_d]:
        return False, f"adapted top_d {top_d} != [{full_d}]", 0, 0

    # Annihilating directions in adapted coordinates are exactly non-zero vectors in span{e_d,...,e_{n-1}}
    ann_p = [(k << d) for k in range(1, 1 << (n - d))]
    upper_pairs = [(i, j) for i in range(d) for j in range(i + 1, d)]
    d2_monoms_all = [m for m in range(1 << n) if m.bit_count() == d - 2]
    d4_monoms_all = [m for m in range(1 << n) if m.bit_count() == d - 4] if d >= 4 else []

    betas: Dict[int, Dict[Tuple[int, int], int]] = {}
    biv_vecs: List[int] = []
    for u in ann_p:
        du_anf = mobius_anf(bool_diff_tt(tt_p, u), n)
        if anf_degree(du_anf) > d - 2:
            return False, f"annihilated diff exceeded deg {d - 2}", 0, 0
        # Verify single-contraction identity on ALL degree-(d-2) monomials (no y' bits allowed)
        for m in d2_monoms_all:
            if du_anf[m] and (m & ~full_d):
                return False, f"contractBiv2 leakage onto y' variable at mask {bin(m)}", 0, 0
        beta_u: Dict[Tuple[int, int], int] = {}
        vec = 0
        for idx, (i, j) in enumerate(upper_pairs):
            coeff = du_anf[full_d ^ (1 << i) ^ (1 << j)]
            if coeff:
                beta_u[(i, j)] = 1
                vec |= 1 << idx
        betas[u] = beta_u
        biv_vecs.append(vec)

    biv_dim = gf2_rank(biv_vecs)
    if d >= 3 and biv_dim > d - 2:
        return False, f"biv_dim {biv_dim} > {d - 2}", biv_dim, 0

    # Verify double-contraction identity on ALL annihilating pairs (u, v) and ALL deg-(d-4) monomials
    nonzero_dc = 0
    if d >= 4:
        for u in ann_p:
            du_tt = bool_diff_tt(tt_p, u)
            for v in ann_p:
                duv_anf = mobius_anf(bool_diff_tt(du_tt, v), n)
                if anf_degree(duv_anf) > d - 4:
                    return False, f"double diff exceeded deg {d - 4}", biv_dim, nonzero_dc
                expected = biv_contract4_id(betas[u], betas[v], d)
                if expected:
                    nonzero_dc += 1
                for m in d4_monoms_all:
                    if duv_anf[m] != expected.get(m, 0):
                        return False, f"contractBiv4 mismatch at mask {bin(m)}", biv_dim, nonzero_dc

    return True, "ok", biv_dim, nonzero_dc


def pure_blade_target_tt(d: int) -> List[int]:
    n = d + 2
    m_main = (1 << d) - 1
    m_y0 = (1 << d) | (m_main ^ 0b0011)
    m_y1 = (1 << (d + 1)) | (m_main ^ 0b1100)
    return eval_anf_from_monoms([m_main, m_y0, m_y1], n)


# ---------------------------------------------------------------------------
# 1. Verify Flagship 1: Mixed-Diff & Bivector-Contraction Theorem (Random D-1 Circuits)
# ---------------------------------------------------------------------------
def verify_flagship1() -> None:
    rng = random.Random(43001)
    checked = 0
    nonzero_dc_circuits = 0
    nonzero_dc_pairs = 0
    # Part A: 15 circuits each for D = 3, 4, 5 at N = D + 2 (45 total)
    for d in (3, 4, 5):
        n = d + 2
        g = d - 1
        found = 0
        trials = 0
        while found < 15 and trials < 2000:
            trials += 1
            gates = []
            for idx in range(g):
                w = n + idx
                mL = rng.randrange(1, 1 << w)
                mR = rng.randrange(1, 1 << w)
                cL = rng.randrange(2)
                cR = rng.randrange(2)
                gates.append(((cL, mL), (cR, mR)))
            out_aff = (rng.randrange(2), rng.randrange(1, 1 << (n + g)))
            tt = eval_mc_circuit(n, gates, out_aff)
            anf = mobius_anf(tt, n)
            if anf_degree(anf) != d:
                continue
            found += 1
            checked += 1
            ok, reason, biv_dim, nz_dc = check_degree_limit_contractions(tt, n, d)
            assert ok, f"Flagship 1 failed at D={d}, N={n}: {reason}"
            assert biv_dim <= d - 2
            if nz_dc > 0:
                nonzero_dc_circuits += 1
                nonzero_dc_pairs += nz_dc
        assert found == 15, f"Expected 15 samples at D={d}, N={n}, got {found}"

    # Part B: Non-automatic bivector-dimension regime (n - d > d - 2): D = 4, N = 7 & D = 5, N = 9
    extra_checked = 0
    for d, n, target_cnt in ((4, 7, 10), (5, 9, 6)):
        g = d - 1
        found = 0
        trials = 0
        while found < target_cnt and trials < 4000:
            trials += 1
            gates = []
            for idx in range(g):
                w = n + idx
                mL = rng.randrange(1, 1 << w)
                mR = rng.randrange(1, 1 << w)
                cL = rng.randrange(2)
                cR = rng.randrange(2)
                gates.append(((cL, mL), (cR, mR)))
            out_aff = (rng.randrange(2), rng.randrange(1, 1 << (n + g)))
            tt = eval_mc_circuit(n, gates, out_aff)
            if anf_degree(mobius_anf(tt, n)) != d:
                continue
            found += 1
            extra_checked += 1
            ok, reason, biv_dim, nz_dc = check_degree_limit_contractions(tt, n, d)
            assert ok, f"Flagship 1 (wide N) failed at D={d}, N={n}: {reason}"
            assert biv_dim <= d - 2 < n - d
            if nz_dc > 0:
                nonzero_dc_circuits += 1
                nonzero_dc_pairs += nz_dc
        assert found == target_cnt, f"Expected {target_cnt} wide-N samples at D={d}, N={n}, got {found}"

    assert nonzero_dc_circuits >= 9, f"Expected >= 9 circuits with nonzero contractBiv4, got {nonzero_dc_circuits}"

    # Negative Control: pureBladeTarget at D = 4, 5 MUST be rejected by check_degree_limit_contractions!
    for d in (4, 5):
        ok, reason, _, _ = check_degree_limit_contractions(pure_blade_target_tt(d), d + 2, d)
        assert (not ok) and ("contractBiv4 mismatch" in reason), (
            f"Negative control failed: pureBladeTarget {d} was not rejected via contractBiv4 ({ok}, {reason})"
        )

    print(
        f"[PASS] Flagship 1: Verified adapted contractBiv2/contractBiv4 & dim(B) <= D-2 on "
        f"{checked} (N=D+2) + {extra_checked} (N=2D-1) degree-D (D-1)-AND circuits "
        f"({nonzero_dc_circuits} circuits with {nonzero_dc_pairs} nonzero ordered-pair double contractions; pureBladeTarget D=4,5 rejected)."
    )


# ---------------------------------------------------------------------------
# 2. Verify Flagship 2: pureBladeTarget D (Exact MC = B2 NL = D, D = 4, 5, 6)
# ---------------------------------------------------------------------------
def verify_flagship2() -> None:
    for d in (4, 5, 6):
        n = d + 2
        m_main = (1 << d) - 1
        m_y0 = (1 << d) | (m_main ^ 0b0011)
        m_y1 = (1 << (d + 1)) | (m_main ^ 0b1100)
        target_tt = eval_anf_from_monoms([m_main, m_y0, m_y1], n)
        target_anf = mobius_anf(target_tt, n)
        assert anf_degree(target_anf) == d
        # Verify pure D-blade: only 1 monomial of degree D
        top_monoms = [m for m, c in enumerate(target_anf) if c and m.bit_count() == d]
        assert top_monoms == [m_main]
        # Verify Delta_{y0} Delta_{y1} f_D == 0 identically (obstruction against (D-1)-AND!)
        duv = bool_diff_tt(bool_diff_tt(target_tt, 1 << d), 1 << (d + 1))
        assert all(v == 0 for v in duv)
        # Verify explicit D-AND circuit matches target_tt bit-for-bit on ALL 2^{D+2} inputs!
        gates = [
            ((0, 1 << 0), (0, 1 << 1)),                         # g0 = x0 x1 (wire n)
            ((0, 1 << 2), (0, 1 << 3)),                         # g1 = x2 x3 (wire n+1)
            ((0, (1 << n) | (1 << d)), (0, (1 << (n + 1)) | (1 << (d + 1)))),  # g2 = (g0^y0)(g1^y1)
            ((0, 1 << d), (0, 1 << (d + 1))),                   # g3 = y0 y1 (wire n+3)
        ]
        head_mask = (1 << (n + 2)) | (1 << (n + 3))
        if d == 4:
            out_aff = (0, head_mask)
        else:
            prev_mask = head_mask
            for t in range(4, d):
                gates.append(((0, prev_mask), (0, 1 << t)))
                prev_mask = 1 << (n + len(gates) - 1)
            out_aff = (0, prev_mask)
        assert len(gates) == d
        circ_tt = eval_mc_circuit(n, gates, out_aff)
        assert circ_tt == target_tt, f"pureBladeTarget {d} circuit mismatch!"
    print("[PASS] Flagship 2: Verified pureBladeTarget D (D=4,5,6): pure D-blade, Delta_{y0}Delta_{y1}=0, exact D-AND witness.")


# ---------------------------------------------------------------------------
# 3. Verify Flagship 3: bivDimTarget D (All Double Contractions 0, dim B = D - 1 > D - 2)
# ---------------------------------------------------------------------------
def verify_flagship3() -> None:
    for d in (3, 4, 5):
        n = 2 * d - 1
        m_main = (1 << d) - 1
        monoms = [m_main]
        for j in range(d - 1):
            y_bit = 1 << (d + j)
            x_part = m_main ^ (1 << 0) ^ (1 << (j + 1))
            monoms.append(y_bit | x_part)
        tt = eval_anf_from_monoms(monoms, n)
        anf = mobius_anf(tt, n)
        top_monoms = [m for m, c in enumerate(anf) if c and m.bit_count() == d]
        assert top_monoms == [m_main]
        # Verify EVERY extracted bivector equals exact singleBiv(0, j + 1) (all sharing index 0),
        # EVERY pairwise double contraction contractBiv4(beta(y_i), beta(y_j)) vanishes,
        # EVERY double derivative Delta_{y_i} Delta_{y_j} g_D vanishes identically,
        # AND their span has exact dimension D - 1 > D - 2!
        upper_pairs = [(i, k) for i in range(d) for k in range(i + 1, d)]
        betas_j: List[Dict[Tuple[int, int], int]] = []
        rows = []
        for j in range(d - 1):
            dj_tt = bool_diff_tt(tt, 1 << (d + j))
            dj = mobius_anf(dj_tt, n)
            beta_j: Dict[Tuple[int, int], int] = {}
            vec = 0
            for idx, (a, b) in enumerate(upper_pairs):
                if dj[m_main ^ (1 << a) ^ (1 << b)]:
                    beta_j[(a, b)] = 1
                    vec |= 1 << idx
            assert beta_j == {(0, j + 1): 1}, f"bivDimTarget {d} j={j}: expected {{(0,{j+1}):1}}, got {beta_j}"
            betas_j.append(beta_j)
            rows.append(vec)
        assert gf2_rank(rows) == d - 1
        for i in range(d - 1):
            for j in range(d - 1):
                assert biv_contract4_id(betas_j[i], betas_j[j], d) == {}, "Expected vanishing bivector wedge!"
                duv = bool_diff_tt(bool_diff_tt(tt, 1 << (d + i)), 1 << (d + j))
                assert all(v == 0 for v in duv), "Expected identically zero double derivative!"
        # Negative control at D = 4: non-shared pairs {(0,1), (2,3), (0,3)} DO have a nonzero wedge!
        if d == 4:
            bad_betas = [{(0, 1): 1}, {(2, 3): 1}, {(0, 3): 1}]
            assert biv_contract4_id(bad_betas[0], bad_betas[1], 4) == {0: 1}
            assert any(biv_contract4_id(b1, b2, 4) for b1 in bad_betas for b2 in bad_betas)
        # Verify exact 3-AND witness at D = 3, N = 5!
        if d == 3:
            # g0 = x0 x1 (wire 5), g1 = (g0 ^ y0) x2 (wire 6), g2 = y1 x1 (wire 7), out = g1 ^ g2
            gates = [
                ((0, 1 << 0), (0, 1 << 1)),
                ((0, (1 << 5) | (1 << 3)), (0, 1 << 2)),
                ((0, 1 << 4), (0, 1 << 1)),
            ]
            out_aff = (0, (1 << 6) | (1 << 7))
            assert eval_mc_circuit(5, gates, out_aff) == tt
    print(
        "[PASS] Flagship 3: Verified bivDimTarget D (D=3,4,5): exact e_0^e_{j+1} bivectors, "
        "all wedges & double diffs zero (non-shared negative control caught), dim(B)=D-1>D-2, exact 3-AND at D=3."
    )


# ---------------------------------------------------------------------------
# 4. Verify Flagship 4: s = 1 Spare-Gate Exterior Dichotomy on Random D-AND Circuits
# ---------------------------------------------------------------------------
def verify_flagship4() -> None:
    rng = random.Random(43004)
    checked = 0
    branch1_cnt = 0
    branch2_cnt = 0
    for d in (3, 4):
        n = d + 3
        found = 0
        trials = 0
        while found < 40 and trials < 8000:
            trials += 1
            gates = []
            for idx in range(d):
                w = n + idx
                mL = rng.randrange(1, 1 << w)
                mR = rng.randrange(1, 1 << w)
                cL = rng.randrange(2)
                cR = rng.randrange(2)
                gates.append(((cL, mL), (cR, mR)))
            out_aff = (rng.randrange(2), rng.randrange(1, 1 << (n + d)))
            tt = eval_mc_circuit(n, gates, out_aff)
            anf = mobius_anf(tt, n)
            if anf_degree(anf) != d:
                continue
            found += 1
            checked += 1
            div_dim, ess_dim = div_codim_and_ess_dim_from_anf(anf, n, d)
            b1 = div_dim >= 1
            b2 = ess_dim <= d + 2
            assert b1 or b2, f"COUNTEREXAMPLE to s=1 dichotomy at D={d}, N={n}: div={div_dim}, ess={ess_dim}"
            if b1:
                branch1_cnt += 1
            if b2:
                branch2_cnt += 1
        assert found == 40, f"Expected 40 circuits at D={d}, N={n}, got {found}"
    # Explicit Branch-2-only witness (div = 0, ess = D + 2) at D = 4, N = 7:
    # Rim Wall 43A (k = 3) embedded on 7 variables (4 AND gates, deg 4, div = 0, ess = 6 = D + 2).
    gates_b2 = [
        ((0, 1 << 0), (0, 1 << 1)),
        ((0, 1 << 2), (0, 1 << 3)),
        ((0, 1 << 4), (0, 1 << 5)),
        ((0, (1 << 7) | (1 << 9)), (0, (1 << 8) | (1 << 9))),
    ]
    tt_b2 = eval_mc_circuit(7, gates_b2, (0, 1 << 10))
    anf_b2 = mobius_anf(tt_b2, 7)
    div_b2, ess_b2 = div_codim_and_ess_dim_from_anf(anf_b2, 7, 4)
    assert anf_degree(anf_b2) == 4 and div_b2 == 0 and ess_b2 == 6

    # Explicit Branch-1-only witness (div >= 1, ess = 8 > D + 2 = 7) at D = 5, N = 8:
    # q0 = x5, q1 = x5 + x1 + x3, z = q0*q1, H = (z + x0)(x1*x2 + x6)(x3*x4 + x7).
    # Note: top_5(F0) = x0*x1*x2*x3*x4 != 0, yet ess_dim(H) = 8 > 7 and neither q0 nor q1 divides H;
    # the sum q0 + q1 = x1 + x3 is the Branch-1 linear divisor!
    gates_b1 = [
        ((0, 1 << 5), (0, (1 << 5) | (1 << 1) | (1 << 3))),            # g0 = q0*q1 (wire 8)
        ((0, 1 << 1), (0, 1 << 2)),                                     # g1 = x1*x2 (wire 9)
        ((0, 1 << 3), (0, 1 << 4)),                                     # g2 = x3*x4 (wire 10)
        ((0, (1 << 8) | (1 << 0)), (0, (1 << 9) | (1 << 6))),           # g3 = (g0+x0)(g1+x6) (wire 11)
        ((0, 1 << 11), (0, (1 << 10) | (1 << 7))),                      # g4 = g3*(g2+x7) (wire 12)
    ]
    tt_b1 = eval_mc_circuit(8, gates_b1, (0, 1 << 12))
    anf_b1 = mobius_anf(tt_b1, 8)
    div_b1, ess_b1 = div_codim_and_ess_dim_from_anf(anf_b1, 8, 5)
    assert anf_degree(anf_b1) == 5 and div_b1 >= 1 and ess_b1 == 8
    # Verify q0*H and q1*H have degree 6 while (q0+q1)*H has degree <= 5!
    tt_q0 = [((x >> 5) & 1) for x in range(256)]
    tt_q1 = [(((x >> 5) ^ (x >> 1) ^ (x >> 3)) & 1) for x in range(256)]
    tt_sum = [tt_q0[x] ^ tt_q1[x] for x in range(256)]
    assert anf_degree(mobius_anf([tt_q0[x] & tt_b1[x] for x in range(256)], 8)) == 6
    assert anf_degree(mobius_anf([tt_q1[x] & tt_b1[x] for x in range(256)], 8)) == 6
    assert anf_degree(mobius_anf([tt_sum[x] & tt_b1[x] for x in range(256)], 8)) <= 5

    print(
        f"[PASS] Flagship 4: Verified s=1 dichotomy on {checked} degree-D D-AND circuits (D=3,4, N=D+3; "
        f"Branch1={branch1_cnt}, Branch2={branch2_cnt}, Branch2-only div={div_b2} ess={ess_b2}, "
        f"Branch1-only D=5 N=8 div={div_b1} ess={ess_b1}, violations=0)."
    )


# ---------------------------------------------------------------------------
# 4b. Verify Flagship 5: Direct Multi-Output Prefix Extraction (MC <= D + m - 1)
# ---------------------------------------------------------------------------
def gf2_left_kernel_nonzero(rows: Sequence[int], ncols: int) -> int:
    """
    Given m rows (each a bitmask of width ncols, with ncols < m), return a nonzero
    m-bit mask c such that XOR_{j : c_j=1} rows[j] == 0.
    """
    m = len(rows)
    assert ncols < m
    # Maintain echelon basis storing (reduced_row, combo_mask)
    basis: List[Tuple[int, int]] = []
    for j, r in enumerate(rows):
        x = r
        comb = 1 << j
        for b_row, b_comb in basis:
            if (x ^ b_row) < x:
                x ^= b_row
                comb ^= b_comb
        if x == 0:
            assert comb != 0
            return comb
        basis.append((x, comb))
        basis.sort(key=lambda pair: pair[0], reverse=True)
    raise AssertionError("Guaranteed nonzero left kernel failed")


def verify_flagship5() -> None:
    rng = random.Random(43005)
    total = 0
    exact_deg_d = 0
    for d, m, n in ((3, 2, 6), (3, 3, 6), (4, 2, 7)):
        rem = m - 1
        g = d + rem
        found = 0
        trials = 0
        while found < 15 and trials < 4000:
            trials += 1
            # General (D + m - 1)-AND circuit (first D gates unrestricted; tail gates can also feed from earlier wires)
            gates = []
            for idx in range(g):
                w = n + idx
                gates.append(((rng.randrange(2), rng.randrange(1, 1 << w)),
                              (rng.randrange(2), rng.randrange(1, 1 << w))))
            out_affs = []
            tail_rows = []
            for _j in range(m):
                cO = rng.randrange(2)
                mO = rng.randrange(1, 1 << (n + g))
                out_affs.append((cO, mO))
                tail_rows.append(mO >> (n + d))
            # Require at least one output to genuinely depend on a tail gate >= D
            if not any(tail_rows):
                continue
            tts = [eval_mc_circuit(n, gates, aff) for aff in out_affs]
            if any(anf_degree(mobius_anf(tt, n)) > d for tt in tts):
                continue
            found += 1
            # Extract nonzero left-kernel vector c cancelling all tail gates >= d
            c_mask = gf2_left_kernel_nonzero(tail_rows, rem)
            comb_c = 0
            comb_m = 0
            for j in range(m):
                if c_mask & (1 << j):
                    comb_c ^= out_affs[j][0]
                    comb_m ^= out_affs[j][1]
            assert (comb_m >> (n + d)) == 0, "Tail gates failed to cancel!"
            prefix_tt = eval_mc_circuit(n, gates[:d], (comb_c, comb_m))
            expected_tt = [0] * (1 << n)
            for j in range(m):
                if c_mask & (1 << j):
                    for x in range(1 << n):
                        expected_tt[x] ^= tts[j][x]
            assert prefix_tt == expected_tt, "Prefix-extracted D-AND circuit mismatch!"
            anf_p = mobius_anf(prefix_tt, n)
            deg_p = anf_degree(anf_p)
            assert deg_p <= d
            if deg_p == d:
                exact_deg_d += 1
            div_p, ess_p = div_codim_and_ess_dim_from_anf(anf_p, n, d)
            assert div_p >= 1 or ess_p <= d + 2, f"Flagship 5 extracted circuit violated dichotomy: div={div_p}, ess={ess_p}"
            total += 1
        assert found == 15, f"Expected 15 valid (D+m-1)-AND circuits at D={d}, m={m}, N={n}, got {found}"
    assert exact_deg_d >= 10, f"Expected >= 10 exact-degree-D prefix extractions, got {exact_deg_d}"
    print(
        f"[PASS] Flagship 5: Verified direct prefix extraction & s=1 dichotomy on {total} "
        f"(D+m-1)-AND multi-output circuits ({exact_deg_d} with exact extracted degree D)."
    )


# ---------------------------------------------------------------------------
# 5. Verify Flagship 6 & 7: s1SingleTarget D & s1MultiDisjointTarget D r
# ---------------------------------------------------------------------------
def verify_flagship6_and_7() -> None:
    for d in (3, 4, 5, 6, 7):
        n = d + 3
        triples = [(0, 1, 2), (3, 4, 5)] + [(2, m + 5, m + 6) for m in range(d - 3)]
        div_dim, ess_dim = div_codim_and_ess_dim_from_triples(triples, n)
        assert div_dim == 0, f"s1SingleTarget {d}: expected div=0, got {div_dim}"
        assert ess_dim == n, f"s1SingleTarget {d}: expected ess={n}, got {ess_dim}"
        if d == 3:
            # Verify exact 4-AND circuit for s1SingleTarget 3 (x0 x1 x2 + x3 x4 x5) on all 64 inputs
            target_tt = eval_anf_from_monoms([0b111000, 0b000111], 6)
            gates = [
                ((0, 1 << 0), (0, 1 << 1)),
                ((0, 1 << 6), (0, 1 << 2)),
                ((0, 1 << 3), (0, 1 << 4)),
                ((0, 1 << 8), (0, 1 << 5)),
            ]
            out_aff = (0, (1 << 7) | (1 << 9))
            assert eval_mc_circuit(6, gates, out_aff) == target_tt

    # Flagship 7: s1MultiDisjointTarget (D=3, r=2), N=12: verify ALL 3 nonzero combinations avoid s=1!
    d, r = 3, 2
    n = r * (d + 3)
    block_monoms = [
        [(0b111000 << (j * 6)), (0b000111 << (j * 6))]
        for j in range(r)
    ]
    for mask in range(1, 1 << r):
        comb_monoms = []
        for j in range(r):
            if mask & (1 << j):
                comb_monoms.extend(block_monoms[j])
        # Compute div_dim and ess_dim directly on monomials of degree 3 on 12 vars
        div_rows_dict: Dict[int, int] = {}
        ess_rows_dict: Dict[int, int] = {}
        for m in comb_monoms:
            for i in range(n):
                bit = 1 << i
                if not (m & bit):
                    p = m | bit
                    div_rows_dict[p] = div_rows_dict.get(p, 0) ^ bit
                else:
                    a = m ^ bit
                    ess_rows_dict[a] = ess_rows_dict.get(a, 0) ^ bit
        div_dim = n - gf2_rank(list(div_rows_dict.values()))
        ess_dim = gf2_rank(list(ess_rows_dict.values()))
        assert div_dim == 0, f"Flagship 7 mask={mask}: div={div_dim}"
        assert ess_dim >= d + 3, f"Flagship 7 mask={mask}: ess={ess_dim} <= {d + 2}"
    print("[PASS] Flagships 6 & 7: Verified s1SingleTarget D (D=3..7, exact 4-AND at D=3) & s1MultiDisjointTarget (D=3, r=2).")


# ---------------------------------------------------------------------------
# 6. Verify Flagship 8: galoisHodgeDet3Target m (GF(2^m), m = 2, 3, 4)
# ---------------------------------------------------------------------------
def gf2m_mul(a: int, b: int, m: int, irred: int) -> int:
    res = 0
    for _ in range(m):
        if b & 1:
            res ^= a
        a <<= 1
        if a & (1 << m):
            a ^= irred
        b >>= 1
    return res


def verify_flagship8() -> None:
    # Irreducible polynomials over GF(2) for m = 2, 3, 4
    irreds = {
        2: 0b111,    # x^2 + x + 1
        3: 0b1011,   # x^3 + x + 1
        4: 0b10011,  # x^4 + x + 1
    }
    for m, irred in irreds.items():
        n = 3 * m
        d = 3 * m - 3
        # Precompute b_i * b_k * b_l in GF(2^m)
        prod_table: List[Tuple[int, int, int, int]] = []
        for i in range(m):
            for k in range(m):
                ik = gf2m_mul(1 << i, 1 << k, m, irred)
                for l in range(m):
                    val = gf2m_mul(ik, 1 << l, m, irred)
                    prod_table.append((i, m + k, 2 * m + l, val))
        # Verify EVERY nonzero linear combination c in F_2^m \ {0} has div = 0 and ess = 3m > D + 2!
        for c_mask in range(1, 1 << m):
            triples = [
                (i0, i1, i2)
                for (i0, i1, i2, val) in prod_table
                if ((val & c_mask).bit_count() & 1) == 1
            ]
            div_dim, ess_dim = div_codim_and_ess_dim_from_triples(triples, n)
            assert div_dim == 0, f"GF(2^{m}) c={c_mask}: expected div=0, got {div_dim}"
            assert ess_dim == n, f"GF(2^{m}) c={c_mask}: expected ess={n}, got {ess_dim}"
            assert ess_dim > d + 2
    print("[PASS] Flagship 8: Verified galoisHodgeDet3Target m (m=2,3,4; N=6,9,12; MC >= 5,9,13) for ALL nonzero c.")


# ---------------------------------------------------------------------------
# 7. Verify Rim Walls 43A, 43B, 43C & Negative Controls
# ---------------------------------------------------------------------------
def verify_rim_walls_and_negative_controls() -> None:
    # Rim Wall 43A: k = 2, 3, 4 => (2k - 2)-AND circuit on 2k vars achieving full symplectic rank 2k in Lambda^{N-2}!
    for k in (2, 3, 4):
        n = 2 * k
        d = 2 * k - 2
        gates = [((0, 1 << (2 * i)), (0, 1 << (2 * i + 1))) for i in range(k)]
        # Multiply (u_0 ^ u_{k-1}) * ... * (u_{k-2} ^ u_{k-1})
        prev_mask = (1 << (n + 0)) | (1 << (n + k - 1))
        for i in range(1, k - 1):
            cur_mask = (1 << (n + i)) | (1 << (n + k - 1))
            gates.append(((0, prev_mask), (0, cur_mask)))
            prev_mask = 1 << (n + len(gates) - 1)
        assert len(gates) == d
        tt = eval_mc_circuit(n, gates, (0, prev_mask))
        anf = mobius_anf(tt, n)
        assert anf_degree(anf) == d
        full = (1 << n) - 1
        # Check complementary (2k - 2)-faces give exact symplectic form sum_{i<k} e_{2i} ^ e_{2i+1}
        mat_rows = [0] * n
        for a in range(n):
            for b in range(a + 1, n):
                coeff = anf[full ^ (1 << a) ^ (1 << b)]
                expected = 1 if (a % 2 == 0 and b == a + 1) else 0
                assert coeff == expected, f"RimWall 43A k={k} ({a},{b}): got {coeff}, expected {expected}"
                if coeff:
                    mat_rows[a] |= 1 << b
                    mat_rows[b] |= 1 << a
        assert gf2_rank(mat_rows) == n
        # Negative control: s=1 dichotomy Branch 2 STILL holds because N = D + 2 (codim W = N <= D + 2)!
        div_dim, ess_dim = div_codim_and_ess_dim_from_anf(anf, n, d)
        assert div_dim == 0 and ess_dim == n == d + 2

    # Rim Wall 43B: k = 1, 2, 3, 4 => (2k - 1)-AND circuit on 2k vars achieving deg 2k, zero deg 2k-1, full rank at deg 2k-2!
    for k in (1, 2, 3, 4):
        n = 2 * k
        gates = [((0, 1 << (2 * i)), (0, 1 << (2 * i + 1))) for i in range(k)]
        if k == 1:
            out_aff = (1, 1 << n)
        else:
            prev_aff = (1, 1 << n)
            for i in range(1, k):
                gates.append((prev_aff, (1, 1 << (n + i))))
                prev_aff = (0, 1 << (n + len(gates) - 1))
            out_aff = prev_aff
        assert len(gates) == n - 1
        tt = eval_mc_circuit(n, gates, out_aff)
        anf = mobius_anf(tt, n)
        full = (1 << n) - 1
        assert anf[full] == 1
        for a in range(n):
            assert anf[full ^ (1 << a)] == 0
        for a in range(n):
            for b in range(a + 1, n):
                expected = 1 if (a % 2 == 0 and b == a + 1) else 0
                assert anf[full ^ (1 << a) ^ (1 << b)] == expected

    # Rim Wall 43C: D = 5, N = 8, 4-AND non-tree circuit achieving pure 5-blade & dim B = 3 = D - 2 > floor(5/2) = 2!
    gates_43c = [
        ((0, 1 << 0), (0, 1 << 1)),                                     # g0 = x0 x1 (wire 8)
        ((0, (1 << 8) | (1 << 5) | (1 << 2)), (0, 1 << 3)),             # g1 = (g0^y0^x2) x3 (wire 9)
        ((0, (1 << 8) | (1 << 5) | (1 << 4)), (0, 1 << 2)),             # g2 = (g0^y0^x4) x2 (wire 10)
        ((0, (1 << 9) | (1 << 6)), (0, (1 << 10) | (1 << 7))),          # g3 = (g1^y1)(g2^y2) (wire 11)
    ]
    tt_43c = eval_mc_circuit(8, gates_43c, (0, 1 << 11))
    anf_43c = mobius_anf(tt_43c, 8)
    expected_monoms = [
        0b00011111,  # {0,1,2,3,4}
        0b00111100,  # {2,3,4,5}
        0b01000111,  # {0,1,2,6}
        0b10001011,  # {0,1,3,7}
        0b00011100,  # {2,3,4}
        0b01010100,  # {2,4,6}
        0b10001100,  # {2,3,7}
        0b01100100,  # {2,5,6}
        0b10101000,  # {3,5,7}
        0b11000000,  # {6,7}
    ]
    assert tt_43c == eval_anf_from_monoms(expected_monoms, 8)
    top5 = [m for m, c in enumerate(anf_43c) if c and m.bit_count() == 5]
    assert top5 == [0b00011111]
    dirs = [1 << 5, 1 << 6, 1 << 7]
    faces3 = [0b00011100, 0b00000111, 0b00001011]
    for a in range(3):
        da_anf = mobius_anf(bool_diff_tt(tt_43c, dirs[a]), 8)
        for b in range(3):
            assert da_anf[faces3[b]] == (1 if a == b else 0)

    # Extra Negative Control: pure monomial x0 x1 x2 on 6 vars has div = 3 > 0 and ess = 3 <= 5
    tt_mono = eval_anf_from_monoms([0b000111], 6)
    div_m, ess_m = div_codim_and_ess_dim_from_anf(mobius_anf(tt_mono, 6), 6, 3)
    assert div_m == 3 and ess_m == 3

    print("[PASS] Rim Walls 43A (k=2..4), 43B (k=1..4), 43C (D=5, dim B=3), & negative controls verified 100%.")


def main() -> int:
    verify_flagship1()
    verify_flagship2()
    verify_flagship3()
    verify_flagship4()
    verify_flagship5()
    verify_flagship6_and_7()
    verify_flagship8()
    verify_rim_walls_and_negative_controls()
    print("ALL TRACK 43 INDEPENDENT VERIFICATION CHECKS PASSED (0 FAILURES).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
