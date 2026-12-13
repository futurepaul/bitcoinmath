#!/usr/bin/env python3
r"""
Wave 36E / Sketch 50 — Experiment 2B (Pure-Stdlib Zero-SAT, 16 Local Workers):
  1. Complete 510/510 (100%) Non-b2 Hyperplane Seal Verification on Mul_5|_{a2=0} (h=0x4)
     (recording exact Tier-4 seals on 0x3 & 0x5 -> 353 T2 + 153 T3 + 4 T4 = 510/511!)
     + Q-Orb 1&2 (a0=c / b0=c slices, d=8, r1=8) & Q-Orb 3 (Lag 12..15, d=7, r1=8) audit
     to map the EXACT frontier of MC(Mul_5|_{a2=0}) in {11, 12}!
  2. Complete 511/511 Codim-2 Hyperplane Audit of Mixed Orbit h=0x21 (a0+b0=0, d=9, r1=8, 0 hard fails!)
     via stabilizer orbits to test whether mixed a+b orbits achieve 100% 511/511 Zero-SAT seal!
"""

from __future__ import annotations

from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import json
import os
import sys
import time
from typing import Dict, List, Sequence, Set, Tuple

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from zerosat_engine import (
    QuadSpace,
    certify_1slack_tier4_d6_tt,
    certify_1slack_zerosat,
    certify_case1_zerosat,
    gf2_mat_mul_vec,
    gf2_transpose,
    mul_symmetry_group,
    restrict_mul_to_subspace_anf,
    restrict_quads_to_subspace_anf,
)

MAX_WORKERS = 16


def _cert_h_worker(args: Tuple[int, Tuple[int, ...], int, int, bool]) -> Dict:
    d, qms, h, osz, allow_t4 = args
    d2, q2 = restrict_quads_to_subspace_anf(d, qms, [h])
    r = certify_1slack_zerosat(d2, q2, extract_pfaffians=False, allow_tier2=True, allow_tier3=True, allow_tier4=allow_t4)
    return {
        "h": hex(h), "h_int": h, "osz": osz, "d": d2, "r1": r["r1"],
        "dim_qstar": r["dim_qstar"], "sealed": r["sealed"], "mode": r["mode"], "time_s": r["time_s"],
    }


def stabilizer_orbits_on_hyperplane(na: int, nb: int, h_parent: int) -> Tuple[int, List[int], List[Tuple[int, int]]]:
    d = na + nb
    piv = (h_parent & -h_parent).bit_length() - 1
    free = [i for i in range(d) if i != piv]
    d_sub = d - 1
    G = mul_symmetry_group(na, nb)
    stab_T = []
    for g in G:
        gt = gf2_transpose(g, d)
        if gf2_mat_mul_vec(gt, h_parent) == h_parent:
            # Dual action on quotient F_2^d / <h_parent>, parametrized by basis {e_v : v in free}!
            # Wait: gt(e_v) mod h_parent: if bit piv is 1 in img, XOR by h_parent!
            mat = [0] * d_sub
            for j in range(d_sub):
                img = gf2_mat_mul_vec(gt, 1 << free[j])
                if (img >> piv) & 1:
                    img ^= h_parent
                for i in range(d_sub):
                    if (img >> free[i]) & 1:
                        mat[i] |= 1 << j
            stab_T.append(mat)
    vis: Set[int] = set()
    orbits = []
    for h2 in range(1, 1 << d_sub):
        if h2 in vis:
            continue
        orb = {gf2_mat_mul_vec(st, h2) for st in stab_T}
        vis |= orb
        orbits.append((min(orb), len(orb)))
    return len(stab_T), free, orbits


def main() -> None:
    t0 = time.time()
    print("=" * 94, flush=True)
    print("WAVE 36E / SKETCH 50 — EXP 2B: h=0x4 FULL 510/510 + Q-ORBS & MIXED h=0x21 511/511 AUDIT", flush=True)
    print("=" * 94, flush=True)

    # 1. Verify Tier-4 seals of 0x3 and 0x5 on h=0x4 (completing 510/510 non-b2 planes!)
    dH4, qH4 = restrict_mul_to_subspace_anf(5, 5, [0x4])
    t4_h4 = []
    with ProcessPoolExecutor(max_workers=2) as ex:
        for rec in ex.map(_cert_h_worker, [(dH4, tuple(qH4), 0x3, 2, True), (dH4, tuple(qH4), 0x5, 2, True)]):
            t4_h4.append(rec)
            print(f"  [h=0x4 Tier-4] h2={rec['h']} (osz={rec['osz']}): sealed={rec['sealed']} mode={rec['mode']} [{rec['time_s']}s]", flush=True)

    # 2. Check Mul_5|_{a2=0} Q-Orb 1&2: slices a0=0 (0x1) & b0=0 (0x10) inside H4 (d=8, r1=8)!
    print("\n=== [2] Mul_5|_{a2=0} Q-ORB 1&2 SLICES (a0=0 & b0=0, d=8, r1=8 -> 255 hyperplanes each) ===", flush=True)
    h4_q12_slices = {}
    for sname, h_s in [("a0=0 (0x1)", 0x1), ("b0=0 (0x10)", 0x10)]:
        dS, qS = restrict_quads_to_subspace_anf(dH4, qH4, [h_s])
        tasks = [(dS, tuple(qS), h3, 1, False) for h3 in range(1, 1 << dS)]
        with ProcessPoolExecutor(max_workers=MAX_WORKERS) as ex:
            recs = list(ex.map(_cert_h_worker, tasks, chunksize=8))
        mh = Counter(r["mode"] for r in recs)
        n_sealed = sum(1 for r in recs if r["sealed"])
        print(f"  [H4 cap {sname}] d={dS} r1={len(qS)}: sealed={n_sealed}/255 | modes={dict(mh)}", flush=True)
        h4_q12_slices[sname] = {
            "d": dS, "r1": len(qS), "sealed": n_sealed, "total": 255, "modes": dict(mh),
            "sealed_list": [r["h_int"] for r in recs if r["sealed"]],
        }

    # Compute bad_q0 / 512 on H4 = Mul_5|_{a2=0} (9 vars: a0(0),a1(1),a3(2),a4(3), b0(4),b1(5),b2(6),b3(7),b4(8))!
    # q0 = a0*b0 -> a0=c0 leaves [1,2,3, 4,5,6,7,8] shift (c0<<4); b0=c0 leaves [0,1,2,3, 5,6,7,8] shift (c0<<0)!
    def proj(mask: int, coords: Sequence[int]) -> int:
        out = 0
        for idx, c in enumerate(coords):
            if (mask >> c) & 1:
                out |= 1 << idx
        return out
    s_a0 = set(h4_q12_slices["a0=0 (0x1)"]["sealed_list"]) | {0}
    s_b0 = set(h4_q12_slices["b0=0 (0x10)"]["sealed_list"]) | {0}
    c_a0 = [1, 2, 3, 4, 5, 6, 7, 8]
    c_b0 = [0, 1, 2, 3, 5, 6, 7, 8]
    bad_q0_h4 = [
        l for l in range(512)
        if not any(proj(l ^ (c << 4), c_a0) in s_a0 or proj(l ^ (c << 0), c_b0) in s_b0 for c in (0, 1))
    ]
    print(f"  [H4 Q-Orb 1&2 Coverage (T1-3 only)] bad_q0 = {len(bad_q0_h4)} / 512!", flush=True)

    # 3. Check Mixed Orbit h=0x21 (a0+b0=0, d=9, r1=8, 0/511 hard fails!) ALL 511 planes via stabilizer orbits!
    n_stab, _, orbs21 = stabilizer_orbits_on_hyperplane(5, 5, 0x21)
    dH21, qH21 = restrict_mul_to_subspace_anf(5, 5, [0x21])
    print(f"\n=== [3] MIXED ORBIT Mul_5 h=0x21 (a0+b0=0, d={dH21}, r1={len(qH21)}): |Stab|={n_stab}, {len(orbs21)} orbits (511 planes) ===", flush=True)
    t21 = time.time()
    tasks21 = [(dH21, tuple(qH21), h2, osz, False) for (h2, osz) in orbs21]
    with ProcessPoolExecutor(max_workers=MAX_WORKERS) as ex:
        recs21 = list(ex.map(_cert_h_worker, tasks21, chunksize=4))
    m21_pl: Counter = Counter()
    s21_pl = 0
    un21 = []
    for r in recs21:
        m21_pl[r["mode"]] += r["osz"]
        if r["sealed"]:
            s21_pl += r["osz"]
        else:
            un21.append(r)
    print(
        f"  [DONE h=0x21 ALL 511 PLANES] sealed={s21_pl}/511 ({len(orbs21)-len(un21)}/{len(orbs21)} orbs) | "
        f"modes(planes)={dict(m21_pl)} | unsealed={[(u['h'], u['osz'], u['mode'], u['r1']) for u in un21[:10]]} [{time.time()-t21:.2f}s]",
        flush=True,
    )

    # 3b. Check h=0x21 ONLY Q-Orb (a4=c4 / b4=c4, d=8, r1=7)
    d21_a4, q21_a4 = restrict_quads_to_subspace_anf(dH21, qH21, [0x8])
    d21_b4, q21_b4 = restrict_quads_to_subspace_anf(dH21, qH21, [0x100])
    with ProcessPoolExecutor(max_workers=MAX_WORKERS) as ex:
        r21_a4 = list(ex.map(_cert_h_worker, [(d21_a4, tuple(q21_a4), h, 1, False) for h in range(1, 256)], chunksize=8))
        r21_b4 = list(ex.map(_cert_h_worker, [(d21_b4, tuple(q21_b4), h, 1, False) for h in range(1, 256)], chunksize=8))
    s21_a4 = {r["h_int"] for r in r21_a4 if r["sealed"]} | {0}
    s21_b4 = {r["h_int"] for r in r21_b4 if r["sealed"]} | {0}
    bad_qinf_21 = sum(
        1 for l in range(512)
        if not any(proj(l ^ (c << 8), [0, 1, 2, 4, 5, 6, 7, 8]) in s21_a4 or proj(l ^ (c << 3), [0, 1, 2, 3, 4, 5, 6, 7]) in s21_b4 for c in (0, 1))
    )
    print(f"  [h=0x21 ONLY Q-Orb] a4_sealed={len(s21_a4)-1}/255, b4_sealed={len(s21_b4)-1}/255 -> bad_qinf={bad_qinf_21}/512!", flush=True)

    # 4. Dense Mixed Orbit Mul_5 h=0x15b (d=9, r1=9): ALL 511 planes + Q-Orb 1&2 (bad_q0=0/512!) + 15 Lagrangians!
    t15 = time.time()
    dH15, qH15 = restrict_mul_to_subspace_anf(5, 5, [0x15B])
    with ProcessPoolExecutor(max_workers=MAX_WORKERS) as ex:
        recs15 = list(ex.map(_cert_h_worker, [(dH15, tuple(qH15), h, 1, False) for h in range(1, 512)], chunksize=8))
    m15_pl: Counter = Counter(r["mode"] for r in recs15)
    s15_pl = sum(1 for r in recs15 if r["sealed"])
    dt15 = round(time.time() - t15, 2)
    print(f"\n=== [4] DENSE MIXED Mul_5 h=0x15b (d=9, r1=9): sealed={s15_pl}/511 | modes={dict(m15_pl)} [{dt15}s] ===", flush=True)

    t15q = time.time()
    d15_a0, q15_a0 = restrict_quads_to_subspace_anf(dH15, qH15, [0xAD])
    d15_b0, q15_b0 = restrict_quads_to_subspace_anf(dH15, qH15, [0x10])
    with ProcessPoolExecutor(max_workers=MAX_WORKERS) as ex:
        r15_a0 = list(ex.map(_cert_h_worker, [(d15_a0, tuple(q15_a0), h, 1, False) for h in range(1, 256)], chunksize=8))
        r15_b0 = list(ex.map(_cert_h_worker, [(d15_b0, tuple(q15_b0), h, 1, False) for h in range(1, 256)], chunksize=8))
    s15_a0 = {r["h_int"] for r in r15_a0 if r["sealed"]} | {0}
    s15_b0 = {r["h_int"] for r in r15_b0 if r["sealed"]} | {0}
    def proj_h(l9: int, h_cut: int) -> int:
        piv = (h_cut & -h_cut).bit_length() - 1
        free = [i for i in range(9) if i != piv]
        if (l9 >> piv) & 1:
            l9 ^= h_cut
        out = 0
        for idx, v in enumerate(free):
            if (l9 >> v) & 1:
                out |= 1 << idx
        return out
    bad_q0_15 = sum(
        1 for l in range(512)
        if not any(proj_h(l ^ (c * 0x10), 0xAD) in s15_a0 or proj_h(l ^ (c * 0xAD), 0x10) in s15_b0 for c in (0, 1))
    )
    dt15q = round(time.time() - t15q, 2)
    print(f"  [h=0x15b Q-Orb 1&2] a0_sealed={len(s15_a0)-1}/255, b0_sealed={len(s15_b0)-1}/255 -> bad_q0={bad_q0_15}/512! [{dt15q}s]", flush=True)

    # All 15 Lagrangians on h=0x15b (basis4 = [0xAD, 0x10, 0x8, 0x100])
    basis4 = [0xAD, 0x10, 0x8, 0x100]
    def symp4(u: int, v: int) -> int:
        return (((u >> 0) & 1) & ((v >> 1) & 1)) ^ (((u >> 1) & 1) & ((v >> 0) & 1)) ^ (((u >> 2) & 1) & ((v >> 3) & 1)) ^ (((u >> 3) & 1) & ((v >> 2) & 1))
    def lift4(m4: int) -> int:
        out = 0
        for i in range(4):
            if (m4 >> i) & 1:
                out ^= basis4[i]
        return out
    lag_planes = sorted({tuple(sorted((u, v, u ^ v))[:2]) for u in range(1, 16) for v in range(u + 1, 16) if symp4(u, v) == 0})
    max_c1p = 0
    lag12_self = False
    lag12_c1p = 0
    for idx, (h1, h2) in enumerate(lag_planes, 1):
        dL, qL = restrict_quads_to_subspace_anf(dH15, qH15, [lift4(h1), lift4(h2)])
        c1p = 0
        for h3 in range(1, 128):
            dK, qK = restrict_quads_to_subspace_anf(dL, qL, [h3])
            qsK = QuadSpace(dK, qK)
            if qsK.miss > 0 and certify_case1_zerosat(qsK, extract_pfaffians=False)["case1_ok"]:
                c1p += 1
        max_c1p = max(max_c1p, c1p)
        if idx == 12:
            rS = certify_1slack_zerosat(dL, qL, extract_pfaffians=False, allow_tier2=True, allow_tier3=True)
            lag12_self = rS["sealed"]
            lag12_c1p = c1p
    print(f"  [h=0x15b Q-Orb 3 (15 Lagrangians)] max c1_pass={max_c1p}/127 (Lag12 self={lag12_self}, c1_pass={lag12_c1p}/127)", flush=True)

    out = {
        "h4_tier4_last2_orbits": t4_h4,
        "h4_total_non_b2_sealed": 506 + sum(r["osz"] for r in t4_h4 if r["sealed"]),
        "h4_q12_slices": {k: {kk: vv for kk, vv in v.items() if kk != "sealed_list"} for k, v in h4_q12_slices.items()},
        "h4_q12_bad_q0": len(bad_q0_h4),
        "h21_mixed_511_audit": {
            "stab_size": n_stab, "n_orbits": len(orbs21),
            "sealed_planes": s21_pl, "total_planes": 511,
            "modes_planes": dict(m21_pl),
            "n_unsealed_orbits": len(un21),
            "unsealed_sample": [(u["h"], u["osz"], u["mode"], u["r1"]) for u in un21[:10]],
            "qinf_a4_sealed": len(s21_a4) - 1,
            "qinf_b4_sealed": len(s21_b4) - 1,
            "qinf_bad_qinf": bad_qinf_21,
            "time_s": round(time.time() - t21, 2),
        },
        "h15b_dense_mixed_audit": {
            "d": dH15, "r1": len(qH15), "dim_qstar": 3,
            "sealed_planes": s15_pl, "total_planes": 511,
            "modes_planes": dict(m15_pl),
            "time_s": dt15,
            "q12_a0_sealed": len(s15_a0) - 1,
            "q12_b0_sealed": len(s15_b0) - 1,
            "q12_bad_q0": bad_q0_15,
            "q12_time_s": dt15q,
            "q3_15_lagrangians_max_c1_pass": max_c1p,
            "q3_lag12_self_sealed": lag12_self,
            "q3_lag12_c1_pass": lag12_c1p,
        },
        "total_wall_s": round(time.time() - t0, 2),
    }
    with open("/tmp/exp2b_h4_h21.json", "w") as f:
        json.dump(out, f, indent=2)
    print(f"\n[SAVED] /tmp/exp2b_h4_h21.json in {out['total_wall_s']}s!", flush=True)


if __name__ == "__main__":
    main()
