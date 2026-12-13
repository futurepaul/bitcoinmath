#!/usr/bin/env python3
r"""
Wave 40A / Sketch 62 — Experiment 1 (Pure Stdlib, Zero SAT, Zero Floats):
  TRACK 1: EXACT CODIMENSION-t SCALING OF dim Q*(Mul_n|_K), dim ker(rho_K), R_min(Q*),
  THEOREM 62.2 (CLEAN ISOTROPIC BOX & LINEAR dim Q* <= 3*sa + 2*sb + 3 <= 5t + 3),
  AND THEOREM 62.3 (CAYLEY-HAMILTON DEGREE-6 BOX-SPAN ANNIHILATOR Lambda = 0x6c)!
"""

from __future__ import annotations

import json
import os
import random
import time
from typing import Dict, List, Sequence, Tuple


def gf2_rank(rows: Sequence[int]) -> int:
    basis: Dict[int, int] = {}
    for x in rows:
        v = x
        while v:
            p = v.bit_length() - 1
            b = basis.get(p)
            if b is None:
                basis[p] = v
                break
            v ^= b
    return len(basis)


def gf2_rref(rows: Sequence[int]) -> List[Tuple[int, int]]:
    basis: Dict[int, int] = {}
    for x in rows:
        v = x
        while v:
            p = v.bit_length() - 1
            b = basis.get(p)
            if b is None:
                basis[p] = v
                break
            v ^= b
    pivs = sorted(basis.keys(), reverse=True)
    for i, p in enumerate(pivs):
        v = basis[p]
        for q in pivs[i + 1 :]:
            if (v >> q) & 1:
                v ^= basis[q]
        basis[p] = v
    return [(p, basis[p]) for p in pivs]


def poly_mul(a: int, b: int) -> int:
    res = 0
    while b:
        lsb = b & -b
        res ^= a << (lsb.bit_length() - 1)
        b ^= lsb
    return res


def nullspace_f2(checks: Sequence[int], dim: int) -> List[int]:
    rref = gf2_rref(checks)
    piv_cols = {p for p, _ in rref}
    free_cols = [c for c in range(dim) if c not in piv_cols]
    out: List[int] = []
    for fc in free_cols:
        vec = 1 << fc
        for p, row in rref:
            if (row >> fc) & 1:
                vec |= 1 << p
        out.append(vec)
    return out


def shift_subspace(H: Sequence[int], n: int, k: int) -> List[int]:
    """Basis of A^{(k)} = { A in F_2[x]_{<n-k} : x^j A in ker(H) for 0 <= j <= k }."""
    m = n - k
    if m <= 0:
        return []
    mask_m = (1 << m) - 1
    checks = [((h >> j) & mask_m) for h in H for j in range(k + 1)]
    return nullspace_f2(checks, m)


def poly_rem_masks(n: int, p_bits: int) -> List[int]:
    """d linear functional masks on a_0..a_{n-1} giving coefficients of A(x) mod p(x)."""
    d = p_bits.bit_length() - 1
    masks = [0] * d
    cur = 1
    for i in range(n):
        for k in range(d):
            if (cur >> k) & 1:
                masks[k] |= 1 << i
        cur <<= 1
        if (cur >> d) & 1:
            cur ^= p_bits
    return masks


def restrict_mul_qstar_stats(na: int, nb: int, cuts: Sequence[int]) -> Dict:
    """
    Restrict Mul_{na, nb} to linear subspace K = { z in F_2^{na+nb} : z . h = 0 for h in cuts }.
    Compute exact: dim_K, r1, dim_ker, dim_Q*, max_rk_Q*, R_min(Q*), plus s_a, s_b.
    """
    d = na + nb
    r1_orig = na + nb - 1
    basis_K = nullspace_f2(cuts, d)
    dK = len(basis_K)

    # Extract H1 (a-part) and H2 (b-part) ranks
    mask_a = (1 << na) - 1
    H1 = [c & mask_a for c in cuts]
    H2 = [(c >> na) for c in cuts]
    sa = gf2_rank(H1)
    sb = gf2_rank(H2)

    # For each k in 0..r1_orig-1, build alternating matrix S_k|_K (dK x dK rows as bitmasks)
    # Entry (u, v) of S_k|_K = sum_{i+j=k} (a_u[i]*b_v[j] ^ a_v[i]*b_u[j])
    a_vecs = [b & mask_a for b in basis_K]
    b_vecs = [b >> na for b in basis_K]
    # Precompute pair index mapping for upper-triangular pairs (u < v)
    pairs = [(u, v) for u in range(dK) for v in range(u + 1, dK)]
    n_pairs = len(pairs)

    # For each output k, build bitmask over pairs
    out_qms = [0] * r1_orig
    for pidx, (u, v) in enumerate(pairs):
        # polynomial product a_u * b_v ^ a_v * b_u
        prod = poly_mul(a_vecs[u], b_vecs[v]) ^ poly_mul(a_vecs[v], b_vecs[u])
        while prod:
            lsb = prod & -prod
            k = lsb.bit_length() - 1
            out_qms[k] |= 1 << pidx
            prod ^= lsb

    # Compute kernel of restriction (m in F_2^{r1_orig} with sum m_k out_qms[k] == 0)
    # RREF on out_qms gives r1_K
    rref_out = gf2_rref(out_qms)
    r1_K = len(rref_out)
    dim_ker = r1_orig - r1_K

    # Extract basis of Q_0(F|_K) as linearly independent qmasks
    q_basis = [bv for _, bv in rref_out]

    # Helper: alternating rank of qmask over dK vars
    # Precompute bit position to (u, v)
    pair_u = [u for u, _ in pairs]
    pair_v = [v for _, v in pairs]

    def alt_rank_qm(qm: int) -> int:
        rows = [0] * dK
        x = qm
        while x:
            lsb = x & -x
            idx = lsb.bit_length() - 1
            u = pair_u[idx]
            v = pair_v[idx]
            rows[u] |= 1 << v
            rows[v] |= 1 << u
            x ^= lsb
        return gf2_rank(rows)

    # Enumerate all 2^{r1_K} elements of Q_0(F|_K) via Gray-like table
    n_el = 1 << r1_K
    q_all = [0] * n_el
    rk2_masks: List[int] = []
    for idx in range(1, n_el):
        lsb = idx & -idx
        b = lsb.bit_length() - 1
        qm = q_all[idx ^ lsb] ^ q_basis[b]
        q_all[idx] = qm
        if alt_rank_qm(qm) == 2:
            rk2_masks.append(idx)

    qs_rref = gf2_rref(rk2_masks)
    dim_qstar = len(qs_rref)
    qs_basis = [bv for _, bv in qs_rref]

    if dim_qstar <= 1:
        max_rk = 2 if dim_qstar == 1 else 0
        rmin = 0
    else:
        nq = 1 << dim_qstar
        q_rks = [0] * nq
        q_idx = [0] * nq
        for i in range(1, nq):
            lsb = i & -i
            b = lsb.bit_length() - 1
            mi = q_idx[i ^ lsb] ^ qs_basis[b]
            q_idx[i] = mi
            q_rks[i] = alt_rank_qm(q_all[mi])
        max_rk = max(q_rks)
        rmin = 0
        for i in range(1, nq):
            ri = q_rks[i]
            if ri <= rmin:
                continue
            for j in range(i + 1, nq):
                if q_rks[j] <= rmin:
                    continue
                k = i ^ j
                if k > j and q_rks[k] > rmin:
                    mn = min(ri, q_rks[j], q_rks[k])
                    if mn > rmin:
                        rmin = mn

    return {
        "na": na,
        "nb": nb,
        "t": gf2_rank(cuts),
        "sa": sa,
        "sb": sb,
        "dK": dK,
        "r1_K": r1_K,
        "dim_ker": dim_ker,
        "dim_qstar": dim_qstar,
        "max_rk_qstar": max_rk,
        "R_min_qstar": rmin,
        "cuts_hex": [hex(c) for c in cuts],
    }


def main() -> None:
    t0 = time.time()
    print("=" * 92)
    print("WAVE 40A — EXP 1: CODIM-t SCALING & THEOREMS 62.2 (ISOTROPIC BOX) & 62.3 (Lambda=0x6c)")
    print("=" * 92)

    # Part 1: Structured adversarial witnesses across t = 0..4 on Mul_7 and Mul_8
    structured_results = []
    for n in (7, 8):
        m2 = poly_rem_masks(n, 0b111)
        m3a = poly_rem_masks(n, 0b1011)
        m3b = poly_rem_masks(n, 0b1101)
        m4a = poly_rem_masks(n, 0b10011)
        m5a = poly_rem_masks(n, 0b100101)
        cases = [
            ("t=0: full Mul_n", []),
            ("t=1: F4 pure-a", [m2[0]]),
            ("t=1: F4 mixed a+b", [m2[0] ^ (m2[0] << n)]),
            ("t=1: a0+b1", [(1 << 0) ^ (1 << (n + 1))]),
            ("t=2: F8 pure-a", [m3a[0], m3a[1]]),
            ("t=2: F4 kill-a (A=0 mod x^2+x+1)", [m2[0], m2[1]]),
            ("t=2: a0+b2, b0+a2", [(1 << 0) ^ (1 << (n + 2)), (1 << 2) ^ (1 << n)]),
            ("t=3: F16 pure-a", [m4a[0], m4a[1], m4a[2]]),
            ("t=3: F4(1)+F8a(2) pure-a", [m2[0], m3a[0], m3a[1]]),
            ("t=4: F32 pure-a", [m5a[0], m5a[1], m5a[2], m5a[3]]),
            ("t=4: F8a(2)+F8b(2) pure-a", [m3a[0], m3a[1], m3b[0], m3b[1]]),
            ("t=4: F4(1)+F16(3) pure-a", [m2[0], m4a[0], m4a[1], m4a[2]]),
            ("t=4: a0,a1,b0,b1=0", [1 << 0, 1 << 1, 1 << n, 1 << (n + 1)]),
            ("t=4: a0+b0..a3+b3=0", [(1 << i) ^ (1 << (n + i)) for i in range(4)]),
        ]
        print(f"\n--- Structured codim-t witnesses on Mul_{n} ---")
        for name, cuts in cases:
            st = restrict_mul_qstar_stats(n, n, cuts)
            st["name"] = name
            # Verify Linear Kernel Bound dim_ker <= sa + sb <= 2*t whenever n > max(sa, sb)
            assert st["dim_ker"] <= st["sa"] + st["sb"] <= 2 * st["t"]
            # Verify Linear Q* Bound whenever n >= 3*sa+3 and n >= 2*sb+2 (or swapped)
            if n >= 3 * st["sa"] + 3 and n >= 2 * st["sb"] + 2:
                assert st["dim_qstar"] <= 3 * st["sa"] + 2 * st["sb"] + 3
            structured_results.append(st)
            print(
                f"  {name:34s}: t={st['t']} (sa={st['sa']},sb={st['sb']}) | "
                f"ker={st['dim_ker']:2d} | dim_Q*={st['dim_qstar']:2d} | "
                f"max_rk={st['max_rk_qstar']:2d} | R_min={st['R_min_qstar']:2d}"
            )

    # Also record the Mul_6 codim-2 R_min=8 small-n witness ['0x2dc', '0x94b']
    mul6_rmin8 = restrict_mul_qstar_stats(6, 6, [0x2DC, 0x94B])
    mul6_rmin8["name"] = "Mul_6 t=2 mixed R_min=8 witness"
    print(
        f"\n  [Small-n Witness] Mul_6 [0x2dc, 0x94b]: ker={mul6_rmin8['dim_ker']}, "
        f"dim_Q*={mul6_rmin8['dim_qstar']}, max_rk={mul6_rmin8['max_rk_qstar']}, R_min={mul6_rmin8['R_min_qstar']}"
    )

    # Part 2: Exhaustive verification of Theorem 62.2 (rank<=1 box annihilator)
    print("\n--- Exhaustive Verification of Theorem 62.2 (Rank<=1 Box Annihilator) ---")
    thmB_tests = []
    rng = random.Random(40)
    for na, nb, sa, sb in [(7, 7, 0, 0), (7, 7, 1, 0), (7, 7, 0, 1), (8, 7, 1, 1), (8, 7, 1, 2), (9, 6, 2, 1)]:
        H1 = [rng.randrange(1, 1 << na) for _ in range(sa)]
        H2 = [rng.randrange(1, 1 << nb) for _ in range(sb)]
        sa_r, sb_r = gf2_rank(H1), gf2_rank(H2)
        A0 = shift_subspace(H1, na, 0)
        B0 = shift_subspace(H2, nb, 0)
        A2 = shift_subspace(H1, na, 2)
        B1 = shift_subspace(H2, nb, 1)
        U_b = [poly_mul(0b110, a) for a in A2]
        V_b = list(B1)
        Z1 = [poly_mul(u, v) for u in U_b for v in V_b]
        dim_Z1 = gf2_rank(Z1)
        r1 = na + nb - 1
        assert dim_Z1 >= r1 - (3 * sa_r + 2 * sb_r + 3)
        rk1_m = []
        for m in range(1, 1 << r1):
            rows = []
            for a in A0:
                row = 0
                for j, b in enumerate(B0):
                    if bin(m & poly_mul(a, b)).count("1") & 1:
                        row |= 1 << j
                rows.append(row)
            if gf2_rank(rows) <= 1:
                rk1_m.append(m)
                for g in Z1:
                    assert (bin(m & g).count("1") & 1) == 0
        rec = {
            "na": na,
            "nb": nb,
            "sa": sa_r,
            "sb": sb_r,
            "H1_hex": [hex(x) for x in H1],
            "H2_hex": [hex(x) for x in H2],
            "rk1_nonzero_count": len(rk1_m),
            "dim_span_rk1": gf2_rank(rk1_m),
            "dim_Z1_perp": r1 - dim_Z1,
            "bound_3sa_2sb_3": 3 * sa_r + 2 * sb_r + 3,
        }
        thmB_tests.append(rec)
        print(
            f"  Mul_{{{na},{nb}}} (sa={sa_r},sb={sb_r}): |rk<=1|={rec['rk1_nonzero_count']:3d}, "
            f"dim_span={rec['dim_span_rk1']:2d} <= dim(Z1^perp)={rec['dim_Z1_perp']:2d} <= {rec['bound_3sa_2sb_3']:2d} [PASS]"
        )

    # Part 3: Exhaustive verification of Theorem 62.3 (Cayley-Hamilton Lambda=0x6c box annihilator)
    print("\n--- Exhaustive Verification of Theorem 62.3 (Rank<=2 Lambda=0x6c Box Annihilator) ---")
    Lam = poly_mul(0b100, poly_mul(0b101, 0b111))
    assert Lam == 0x6C
    thmC_tests = []
    # Include Mul_{5,8} base case (U0 = x(x+1) F[x]_{<3}, V0 = F[x]_{<7}, W0 = 0x6c * 0b110 = 0x1a8)!
    for label, na, nb, H1, H2, lam_on_B in [
        ("Mul_{8,6} ca=0 cb=0 (Lam on A)", 8, 6, [], [], False),
        ("Mul_{9,6} ca=0 cb=1 (Lam on A, random)", 9, 6, [], [0b101011], False),
        ("Mul_{9,6} ca=0 cb=1 (Lam on A, F4-cut)", 9, 6, [], [0b011011], False),
        ("Mul_{5,8} N0(1)=8 base (U=x(x+1)F<3, V=F<7, Lam on B)", 5, 8, [0b00001, 0b11111], [0b10000000], True),
    ]:
        ca, cb = gf2_rank(H1), gf2_rank(H2)
        U0 = shift_subspace(H1, na, 0)
        V0 = shift_subspace(H2, nb, 0)
        if not lam_on_B:
            U_sh = shift_subspace(H1, na, 6)
            V_sh = shift_subspace(H2, nb, 2)
        else:
            U_sh = shift_subspace(H1, na, 2)
            V_sh = shift_subspace(H2, nb, 6)
        assert len(U_sh) >= 1 and len(V_sh) >= 1
        Z2 = [poly_mul(Lam, poly_mul(a, b)) for a in U_sh for b in V_sh]
        dim_Z2 = gf2_rank(Z2)
        r1 = na + nb - 1
        rk2_m = []
        for m in range(1, 1 << r1):
            rows = []
            for a in U0:
                row = 0
                for j, b in enumerate(V0):
                    if bin(m & poly_mul(a, b)).count("1") & 1:
                        row |= 1 << j
                rows.append(row)
            if gf2_rank(rows) <= 2:
                rk2_m.append(m)
                for g in Z2:
                    assert (bin(m & g).count("1") & 1) == 0
        rec = {
            "label": label,
            "na": na,
            "nb": nb,
            "ca": ca,
            "cb": cb,
            "lam_on_B": lam_on_B,
            "H1_hex": [hex(x) for x in H1],
            "H2_hex": [hex(x) for x in H2],
            "rk2_nonzero_count": len(rk2_m),
            "dim_span_rk2": gf2_rank(rk2_m),
            "dim_Z2_perp": r1 - dim_Z2,
            "Z2_first_hex": hex(Z2[0]),
        }
        thmC_tests.append(rec)
        print(
            f"  {label}: |rk<=2|={rec['rk2_nonzero_count']:4d}, "
            f"dim_span={rec['dim_span_rk2']:2d} <= dim(Z2^perp)={rec['dim_Z2_perp']:2d}, "
            f"W0={rec['Z2_first_hex']} [100% PASS]"
        )

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "exp1_out.json")
    with open(out_path, "w") as f:
        json.dump(
            {
                "structured_codim_t": structured_results,
                "mul6_rmin8_witness": mul6_rmin8,
                "theorem_62_2_exhaustive": thmB_tests,
                "theorem_62_3_exhaustive": thmC_tests,
                "wall_ms": int((time.time() - t0) * 1000),
            },
            f,
            indent=2,
        )
    print(f"\n[EXP 1 DONE in {time.time() - t0:.2f}s -> {out_path}]")


if __name__ == "__main__":
    main()
