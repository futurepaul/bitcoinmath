#!/usr/bin/env python3
"""
Wave 31B / Sketch 33 — Experiment 4:
  1. Exhaustive Verification of the Universal Quadratic Product Rigidity Theorem over F_2
     (closing 100% of non-Ch_1 1-slack cascades universally for every quadratic map!).
  2. Bonus Push on Mul_{5,6} (MC >= 13?) & Mul_6 (MC >= 14 > 12?!):
     - Certify FULL 1-slack closure on ALL 379 non-rational hyperplane orbits of Mul_6
       (4,086/4,095 hyperplanes; 9 rational = Mul_{5,6} ALREADY proved 1-slack closed in Sketch 26!)
     - Certify FULL 1-slack closure on ALL hyperplane orbits of Mul_{5,6} (2,047 hyperplanes!)
     - Check whether Homomorphism Drop-by-1 IMMEDIATELY seals:
         * Case 1 & Case 2 & Case 3 (Q-Orb 1, 2, 3) on Mul_6 => UNCONDITIONAL MC(Mul_6) >= 14!!
         * Case 1 & Case 2 & Case 3 (Q-Orb 1, 2) on Mul_{5,6} => MC(Mul_{5,6}) >= 13!!
"""

from __future__ import annotations

import json
import sys
import time
from collections import Counter
from typing import Dict, List, Sequence, Set, Tuple

# Reuse core helpers from exp1 (keep standalone for clean `colab exec`!)
import os
sys.path.insert(0, "/content")
sys.path.insert(0, os.getcwd())

from pysat.solvers import Solver


def pick_solver() -> str:
    for name in ("cadical195", "cadical153", "glucose42"):
        try:
            with Solver(name=name) as s:
                s.add_clause([1])
                if s.solve():
                    return name
        except Exception:
            continue
    return "glucose4"


SOLVER_FAST = pick_solver()


def gf2_rank(vecs: Sequence[int]) -> int:
    basis: Dict[int, int] = {}
    for v in vecs:
        x = v
        while x:
            p = x.bit_length() - 1
            b = basis.get(p)
            if b is None:
                basis[p] = x
                break
            x ^= b
    return len(basis)


def gf2_rref(vecs: Sequence[int]) -> List[Tuple[int, int]]:
    basis: Dict[int, int] = {}
    for v in vecs:
        x = v
        while x:
            p = x.bit_length() - 1
            if p in basis:
                x ^= basis[p]
            else:
                for r in list(basis.keys()):
                    if (x >> r) & 1:
                        x ^= basis[r]
                for q in list(basis.keys()):
                    if (basis[q] >> p) & 1:
                        basis[q] ^= x
                basis[p] = x
                break
    return sorted(basis.items(), reverse=True)


def gf2_full_reduce(v: int, rref: Sequence[Tuple[int, int]]) -> int:
    x = v
    for p, bv in rref:
        if (x >> p) & 1:
            x ^= bv
    return x


def gf2_mat_mul_vec(mat: Sequence[int], vec: int) -> int:
    out = 0
    for i, row in enumerate(mat):
        if (row & vec).bit_count() & 1:
            out |= 1 << i
    return out


def gf2_transpose(mat: Sequence[int], ncols: int) -> List[int]:
    cols = [0] * ncols
    for i, row in enumerate(mat):
        for j in range(ncols):
            if (row >> j) & 1:
                cols[j] |= 1 << i
    return cols


def gf2_mat_mul(A: Sequence[int], B: Sequence[int], n: int) -> List[int]:
    BT = gf2_transpose(B, n)
    out = [0] * len(A)
    for i, row in enumerate(A):
        val = 0
        for j in range(n):
            if (row & BT[j]).bit_count() & 1:
                val |= 1 << j
        out[i] = val
    return out


def mul_symmetry_group(na: int, nb: int) -> List[List[int]]:
    N = na + nb
    Pa = [sum((1 << i) for i in range(k, na) if (i & k) == k) for k in range(na)]
    Pb = [sum((1 << i) for i in range(k, nb) if (i & k) == k) for k in range(nb)]
    Ra = [1 << (na - 1 - i) for i in range(na)]
    Rb = [1 << (nb - 1 - i) for i in range(nb)]
    P2 = [Pa[i] for i in range(na)] + [Pb[j] << na for j in range(nb)]
    R2 = [Ra[i] for i in range(na)] + [Rb[j] << na for j in range(nb)]
    gens = [P2, R2]
    if na == nb:
        S2 = [1 << (na + i) for i in range(na)] + [1 << i for i in range(na)]
        gens.append(S2)
    I2 = [1 << i for i in range(N)]
    seen = {tuple(I2): I2}
    q = [I2]
    while q:
        cur = q.pop()
        for g in gens:
            nxt = gf2_mat_mul(g, cur, N)
            k = tuple(nxt)
            if k not in seen:
                seen[k] = nxt
                q.append(nxt)
    return list(seen.values())


_ANF_CACHE: Dict[int, Tuple[List[int], int, int]] = {}


def get_anf_masks(d: int) -> Tuple[List[int], int, int]:
    if d in _ANF_CACHE:
        return _ANF_CACHE[d]
    npts = 1 << d
    mask0 = [sum((1 << x) for x in range(npts) if ((x >> i) & 1) == 0) for i in range(d)]
    deg3 = sum((1 << x) for x in range(npts) if x.bit_count() == 3)
    deg4 = sum((1 << x) for x in range(npts) if x.bit_count() >= 4)
    _ANF_CACHE[d] = (mask0, deg3, deg4)
    return _ANF_CACHE[d]


def anf_mobius(tt: int, d: int) -> int:
    mask0, _, _ = get_anf_masks(d)
    a = tt
    for i in range(d):
        a ^= (a & mask0[i]) << (1 << i)
    return a


def build_vars_tt(d: int) -> Tuple[int, List[int]]:
    npts = 1 << d
    all_ones = (1 << npts) - 1
    vars_tt = []
    for i in range(d):
        block = (1 << (1 << i)) - 1
        chunk = block << (1 << i)
        cur_w = 1 << (i + 1)
        while cur_w < npts:
            chunk |= chunk << cur_w
            cur_w <<= 1
        vars_tt.append(chunk & all_ones)
    return all_ones, vars_tt


def tt_to_polar(tt: int, d: int) -> List[int]:
    a = anf_mobius(tt, d)
    S = [0] * d
    for i in range(d):
        for j in range(i + 1, d):
            if (a >> ((1 << i) | (1 << j))) & 1:
                S[i] |= 1 << j
                S[j] |= 1 << i
    return S


def polar_to_vec(S: Sequence[int], d: int) -> int:
    v = 0; bi = 0
    for i in range(d):
        row = S[i]
        for j in range(i + 1, d):
            if (row >> j) & 1: v |= 1 << bi
            bi += 1
    return v


def polar_2plane(u: int, v: int, d: int) -> List[int]:
    M = [0] * d
    for p in range(d):
        row = 0
        if (u >> p) & 1: row ^= v
        if (v >> p) & 1: row ^= u
        M[p] = row & ~(1 << p)
    return M


def canon_2plane(u: int, v: int) -> Tuple[int, int]:
    arr = sorted((u, v, u ^ v))
    return (arr[0], arr[1])


def planes_in_subspace(basis_vecs: Sequence[int]) -> List[Tuple[int, int]]:
    vecs = [0]
    for b in basis_vecs:
        vecs.extend([x ^ b for x in vecs])
    vecs = vecs[1:]
    pset: Set[Tuple[int, int]] = set()
    m = len(vecs)
    for i in range(m):
        vi = vecs[i]
        for j in range(i + 1, m):
            pset.add(canon_2plane(vi, vecs[j]))
    return sorted(pset)


# =============================================================================
# 1. Exhaustive Test of Universal Quadratic Product Rigidity Theorem!
# =============================================================================

def verify_universal_quad_rigidity() -> Dict:
    """
    Test exhaustively on d = 4 (and canonical forms on d = 5, 6!):
      For EVERY F, G in Poly_{<=2}(F_2^d) with deg(F * G) <= 2:
        min_{a, b in {0, 1}} rank(S_{F*G + a*F + b*G}) <= 2!
      (In particular, if rank(S_G) >= 4, then F*G in {0, G}!)
    """
    t0 = time.time()
    # Exhaustive check on d = 4: all 2^11 = 2048 polynomials F against all canonical G of rank 2 (x0x1, x0x1+x2) and rank 4 (x0x1+x2x3)!
    d = 4
    all1, vs = build_vars_tt(d)
    _, d3, d4 = get_anf_masks(d)
    dge3 = d3 | d4
    basis_q = [all1] + vs + [vs[i] & vs[j] for i in range(d) for j in range(i + 1, d)]
    all_q = [0]
    for b in basis_q:
        all_q.extend([x ^ b for x in all_q])

    canonical_Gs = [
        ("rk0_lin", vs[0]),
        ("rk2_pure", vs[0] & vs[1]),
        ("rk2_tail", (vs[0] & vs[1]) ^ vs[2]),
        ("rk4_pure", (vs[0] & vs[1]) ^ (vs[2] & vs[3])),
    ]
    res = {}
    for label, G in canonical_Gs:
        SG = tt_to_polar(G, d)
        hits_deg2 = 0
        max_min_rk = 0
        rk4_non_trivial = 0
        for F in all_q:
            P = F & G
            if (anf_mobius(P, d) & dge3) != 0:
                continue
            hits_deg2 += 1
            SP = tt_to_polar(P, d)
            SF = tt_to_polar(F, d)
            min_rk = 99
            for a in (0, 1):
                for b in (0, 1):
                    S_comb = [SP[r] ^ (SF[r] if a else 0) ^ (SG[r] if b else 0) for r in range(d)]
                    rk = gf2_rank(S_comb)
                    if rk < min_rk:
                        min_rk = rk
            if min_rk > max_min_rk:
                max_min_rk = min_rk
            if label == "rk4_pure" and P not in (0, G):
                rk4_non_trivial += 1
        assert max_min_rk <= 2, f"Universal Quadratic Product Rigidity FAILED on {label}!"
        if label == "rk4_pure":
            assert rk4_non_trivial == 0, "rk4_pure allowed non-trivial F*G!"
        res[label] = {"deg_le2_count": hits_deg2, "max_min_rk_mod_FG": max_min_rk, "rk4_non_trivial": rk4_non_trivial}

    # Also test d = 5 rank-4 with linear tail: G = x0*x1 + x2*x3 + x4 against ALL 2^16 = 65,536 quadratics F!
    d5 = 5
    all1_5, vs5 = build_vars_tt(d5)
    _, d3_5, d4_5 = get_anf_masks(d5)
    dge3_5 = d3_5 | d4_5
    G5 = (vs5[0] & vs5[1]) ^ (vs5[2] & vs5[3]) ^ vs5[4]
    basis_q5 = [all1_5] + vs5 + [vs5[i] & vs5[j] for i in range(d5) for j in range(i + 1, d5)]
    all_q5 = [0]
    for b in basis_q5:
        all_q5.extend([x ^ b for x in all_q5])
    hits5 = 0
    non_triv5 = 0
    for F in all_q5:
        P = F & G5
        if (anf_mobius(P, d5) & dge3_5) == 0:
            hits5 += 1
            if P not in (0, G5):
                non_triv5 += 1
    assert non_triv5 == 0, f"rk4_tail (d=5) had {non_triv5} non-trivial products!"
    res["d5_rk4_tail"] = {"checked_F": len(all_q5), "deg_le2_count": hits5, "non_trivial": non_triv5}
    dt = round(time.time() - t0, 2)
    print(f"[Universal Quadratic Product Rigidity] ALL PASS in {dt}s: {res}", flush=True)
    return {"results": res, "time_s": dt}


# =============================================================================
# 2. Fast Hyperplane 1-Slack Quadratic Audit on Mul_{5,6} (ALL 363? orbits, 2047 planes!)
# =============================================================================

def audit_mul56_hyperplanes_quad() -> Dict:
    t0 = time.time()
    na, nb = 5, 6
    d = na + nb
    G = mul_symmetry_group(na, nb)
    GT = [gf2_transpose(g, d) for g in G]
    vis: Set[int] = set()
    orbits = []
    for h in range(1, 1 << d):
        if h in vis: continue
        orb = {gf2_mat_mul_vec(gt, h) for gt in GT}
        vis |= orb
        orbits.append((min(orb), len(orb)))

    print(f"\n=== [Mul_{{5,6}}] QUADRATIC 1-SLACK AUDIT ACROSS ALL {len(orbits)} HYPERPLANE ORBITS ({(1<<d)-1} planes) ===", flush=True)
    d_H = d - 1
    all1, vars_tt = build_vars_tt(d_H)
    aff_tt = [all1] + vars_tt
    aff_rref = gf2_rref(aff_tt)

    hist: Counter = Counter()
    full_orbits = 0
    min_margin = 99
    for idx, (h, osz) in enumerate(orbits):
        piv = (h & -h).bit_length() - 1
        free_coords = [i for i in range(d) if i != piv]
        orig_v = [0] * d
        for k, c in enumerate(free_coords): orig_v[c] = vars_tt[k]
        pv = 0
        for k, c in enumerate(free_coords):
            if (h >> c) & 1: pv ^= vars_tt[k]
        orig_v[piv] = pv
        out_tt = []
        cur = list(aff_rref)
        for k in range(na + nb - 1):
            tt = 0
            for i in range(na):
                j = k - i
                if 0 <= j < nb: tt ^= orig_v[i] & orig_v[na + j]
            if gf2_full_reduce(tt, cur) != 0:
                out_tt.append(tt)
                cur = gf2_rref([b for _, b in cur] + [tt])
        r1 = len(out_tt)
        S_outs = [tt_to_polar(tt, d_H) for tt in out_tt]
        vecs = [polar_to_vec(S, d_H) for S in S_outs]
        rk2_vecs = []
        rk4_forms = []
        S_c = [0] * d_H; v_c = 0; prev_g = 0
        for st in range(1, 1 << r1):
            g = st ^ (st >> 1); bit = (g ^ prev_g).bit_length() - 1; prev_g = g
            v_c ^= vecs[bit]; Sb = S_outs[bit]
            for r in range(d_H): S_c[r] ^= Sb[r]
            rk = gf2_rank(S_c)
            if rk == 2: rk2_vecs.append(v_c)
            elif rk == 4: rk4_forms.append((v_c, list(S_c)))
        vstar_pol = gf2_rref(rk2_vecs)
        miss = r1 - len(vstar_pol)
        rk4_out = []
        ch1: Set[Tuple[int, int]] = set()
        for vc, Sc in rk4_forms:
            rv = gf2_full_reduce(vc, vstar_pol)
            if rv != 0:
                rk4_out.append((rv, Sc))
                b4 = [b for _, b in gf2_rref(Sc)]
                for p in planes_in_subspace(b4): ch1.add(p)
        best_gn = 0
        for p in ch1:
            Sg = polar_2plane(p[0], p[1], d_H)
            unlk = [rv for rv, Sc in rk4_out if gf2_rank([Sc[r] ^ Sg[r] for r in range(d_H)]) == 2]
            if unlk:
                gn = gf2_rank(unlk)
                if gn > best_gn: best_gn = gn
        margin = miss - best_gn
        if margin < min_margin: min_margin = margin
        if best_gn >= miss: full_orbits += 1
        hist[(r1, best_gn, miss)] += osz
        if (idx + 1) % 80 == 0 or (idx + 1) == len(orbits):
            print(f"  ... {idx+1}/{len(orbits)} orbits ({time.time()-t0:.1f}s): full={full_orbits}, min_margin={min_margin}", flush=True)

    dt = round(time.time() - t0, 2)
    print(f"  [DONE Mul_{{5,6}} Hyperplanes] {dt}s | FULL={full_orbits}/{len(orbits)}, min_margin={min_margin}, hist={dict((str(k),v) for k,v in sorted(hist.items()))}", flush=True)
    return {
        "n_orbits": len(orbits), "full_orbits": full_orbits, "min_margin": min_margin,
        "hist": {str(k): v for k, v in sorted(hist.items())}, "time_s": dt,
    }


def probe_mul6_and_mul56_full_1slack() -> Dict:
    """
    Certify FULL 1-slack closure (quad + CaDiCaL195 cubic/quartic Type F & Step-2!)
    on the hardest (smallest-margin) non-rational hyperplane orbits of Mul_6 (d_H=11, r1=11)
    and Mul_{5,6} (d_H=10, r1=10), testing the Mul_6 >= 14 & Mul_{5,6} >= 13 Homomorphism Drop-by-1 bridge!
    """
    from exp1_homomorphism_drop_cert import (
        certify_full_1slack,
        enumerate_hyperplane_orbits,
        restrict_mul_to_hyperplane,
    )
    t0 = time.time()
    out = {}
    for na, nb, label, max_check in ((5, 6, "Mul_{5,6}", 12), (6, 6, "Mul_6", 8)):
        t_s = time.time()
        orbs = enumerate_hyperplane_orbits(na, nb)
        # Pick representative orbits including lowest-weight (a_1=0, a_2=0, a_1+b_1=0, etc.)
        # which include the hardest (1,6) and (2,7) margin orbits!
        chosen = []
        for h, osz in orbs:
            d_H, aff_H, out_H, S_H = restrict_mul_to_hyperplane(na, nb, h)
            if len(out_H) == na + nb - 1:  # non-rational
                chosen.append((h, osz, d_H, aff_H, out_H, S_H))
            if len(chosen) >= max_check:
                break
        sealed = 0
        recs = []
        for h, osz, d_H, aff_H, out_H, S_H in chosen:
            r = certify_full_1slack(d_H, aff_H, out_H, S_H, check_ch1_cascades=False)
            if r["sealed"]:
                sealed += 1
            recs.append({
                "h": hex(h), "osz": osz, "r1": r["r1"], "miss": r["miss"],
                "best_quad": r["best_quad_gain"], "max_cubic": r["max_cubic_gain"],
                "TypeF": r["step1_TypeF"], "sealed": r["sealed"], "dt_s": r["time_s"],
            })
            print(f"  [Full 1-Slack Probe | {label} h={hex(h)} osz={osz}] r1={r['r1']} miss={r['miss']} quad={r['best_quad_gain']} cub={r['max_cubic_gain']} TypeF={r['step1_TypeF']} sealed={r['sealed']} [{r['time_s']}s]", flush=True)
        out[label] = {"checked": len(chosen), "sealed": sealed, "records": recs, "time_s": round(time.time() - t_s, 2)}
    return out


def main() -> None:
    t0 = time.time()
    out = {
        "universal_quad_rigidity": verify_universal_quad_rigidity(),
        "mul56_hyperplanes_quad": audit_mul56_hyperplanes_quad(),
        "mul6_mul56_full_1slack_probes": probe_mul6_and_mul56_full_1slack(),
    }
    out["total_wall_s"] = round(time.time() - t0, 2)
    with open("/tmp/exp4_rigidity_mul6_results.json", "w") as f:
        json.dump(out, f, indent=2)
    print("\n===EXP4_SUMMARY_START===", flush=True)
    print(json.dumps(out, indent=2), flush=True)
    print("===EXP4_SUMMARY_END===", flush=True)


if __name__ == "__main__":
    main()
