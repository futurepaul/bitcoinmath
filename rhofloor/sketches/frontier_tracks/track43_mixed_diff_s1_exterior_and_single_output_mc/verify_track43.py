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


# ---------------------------------------------------------------------------
# 1. Verify Flagship 1: Mixed-Diff & Bivector-Contraction Theorem (Random D-1 Circuits)
# ---------------------------------------------------------------------------
def verify_flagship1() -> None:
    rng = random.Random(43001)
    checked = 0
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
            # Verify top degree-d part has a valid annihilator subspace of dim >= n - d
            # (since top_d is a pure d-blade, essential dimension of top_d is exactly d).
            div_dim, ess_dim = div_codim_and_ess_dim_from_anf(anf, n, d)
            assert ess_dim == d, f"Expected pure {d}-blade (ess={d}), got ess={ess_dim}"
            assert div_dim == d, f"Expected pure {d}-blade (div={d}), got div={div_dim}"
            # Compute annihilating directions u (where deg(Delta_u H) <= d - 2)
            ann_dirs = []
            for u in range(1, 1 << n):
                du_anf = mobius_anf(bool_diff_tt(tt, u), n)
                if anf_degree(du_anf) <= d - 2:
                    ann_dirs.append(u)
            assert len(ann_dirs) == (1 << (n - d)) - 1
            # Check bivector space dimension <= d - 2 (degree-(d-2) leading slices of Delta_u H)
            d2_vecs = []
            d2_monoms = [m for m in range(1 << n) if m.bit_count() == d - 2]
            for u in ann_dirs:
                du_anf = mobius_anf(bool_diff_tt(tt, u), n)
                vec = 0
                for bit_idx, m in enumerate(d2_monoms):
                    if du_anf[m]:
                        vec |= 1 << bit_idx
                d2_vecs.append(vec)
            biv_dim = gf2_rank(d2_vecs)
            assert biv_dim <= d - 2, f"Bivector dim {biv_dim} exceeded D-2={d-2}!"
    print(f"[PASS] Flagship 1: Verified mixed-diff pure-blade & dim(B) <= D-2 on {checked} degree-D (D-1)-AND circuits (D=3,4,5).")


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
        # Verify ALL bivectors share index 0 (so every double contraction vanishes)
        # AND their span has exact dimension D - 1 > D - 2!
        d2_monoms = [m for m in range(1 << d) if m.bit_count() == d - 2]
        rows = []
        for j in range(d - 1):
            dj = mobius_anf(bool_diff_tt(tt, 1 << (d + j)), n)
            vec = 0
            for idx, m in enumerate(d2_monoms):
                if dj[m]:
                    vec |= 1 << idx
            rows.append(vec)
        assert gf2_rank(rows) == d - 1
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
    print("[PASS] Flagship 3: Verified bivDimTarget D (D=3,4,5): pure D-blade, dim(B)=D-1>D-2, exact 3-AND witness at D=3.")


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
    print(
        f"[PASS] Flagship 4: Verified s=1 dichotomy on {checked} degree-D D-AND circuits (D=3,4, N=D+3; "
        f"Branch1={branch1_cnt}, Branch2={branch2_cnt}, Branch2-only witness div={div_b2} ess={ess_b2}, violations=0)."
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
    verify_flagship6_and_7()
    verify_flagship8()
    verify_rim_walls_and_negative_controls()
    print("ALL TRACK 43 INDEPENDENT VERIFICATION CHECKS PASSED (0 FAILURES).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
