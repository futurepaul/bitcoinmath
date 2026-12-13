#!/usr/bin/env python3
r"""
Wave 37D / Sketch 55 — Experiment 0 (Fast Scouting Probe, 16 Local Workers, Pure Stdlib):
  1. MISSION 1 SCOUT: Can Double Homomorphism Drop-by-1 (`3-slack -> 2-slack -> 1-slack`)
     prove FIRST-EVER `MC(Mul_6) >= 15` (`r_1 + 4 = 2n + 3`)?!
     - Test ALL pure-a hyperplane orbits of Mul_6 (d=11) across ALL 2,047 codim-2 planes
       for `0slack_full` and `case1_fail` hard fails!
     - Test representative mixed a+b orbits of Mul_6 across ALL 2,047 codim-2 planes!
     - Test ALL 15 symplectic Lagrangians of Mul_6 (q0 + qinf = a0 b0 + a5 b5, d=10)
       and check `dim Q*`, `self` 1-slack, AND their 1,023 hyperplanes (`c1_pass`, hard fails)!
     - Test ALL pure-a + representative mixed orbits of Mul_{5,6} (for Mul_6 Q-Orb 1&2 at 2-slack!)
       across ALL 1,023 codim-2 planes!
  2. MISSION 2 SCOUT: Exact Scaling of `Q*`, `R_{<=4}`, `Lambda = 108`, `Q_trap`,
     Middle-Cut `{a_k = 0, b_k = 0}`, Pure-a Cuts, & `Mul_{2,n} / Mul_{3,n}` Across n = 3..8!
"""

from __future__ import annotations

from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import os
import sys
import time
from typing import Dict, List, Sequence, Set, Tuple

# Reuse Wave 36E pure-stdlib zero-SAT engine directly!
sys.path.insert(
    0,
    os.path.join(
        os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
        "colab-mul6-mc14-exact-mul5",
    ),
)
from zerosat_engine import (
    QuadSpace,
    certify_1slack_zerosat,
    certify_case1_zerosat,
    enumerate_hyperplane_orbits,
    gf2_mat_mul_vec,
    gf2_nullspace_of_rows,
    gf2_rank,
    gf2_rref,
    gf2_transpose,
    mul_pure_quads,
    mul_symmetry_group,
    restrict_mul_to_subspace_anf,
    restrict_quads_to_subspace_anf,
)

MAX_WORKERS = 16


def _scan_codim2_batch(args: Tuple[int, Tuple[int, ...], List[int]]) -> Tuple[List[Tuple[int, str, int, int]], int]:
    """Scan a batch of hyperplanes h2 of (dH, qH) for 0slack_full or case1_fail."""
    dH, qH, h2_list = args
    fails: List[Tuple[int, str, int, int]] = []
    c1_pass = 0
    for h2 in h2_list:
        d2, q2 = restrict_quads_to_subspace_anf(dH, qH, [h2])
        qs2 = QuadSpace(d2, q2)
        if qs2.miss <= 0:
            fails.append((h2, "0slack_full", qs2.r1, qs2.dim_qstar))
        else:
            c1 = certify_case1_zerosat(qs2, extract_pfaffians=False)
            if not c1["case1_ok"]:
                fails.append((h2, "case1_fail", qs2.r1, qs2.dim_qstar))
            else:
                c1_pass += 1
    return fails, c1_pass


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


def scan_hyperplane_codim2_hardfails(na: int, nb: int, h_parent: int, use_stab: bool = True) -> Dict:
    t0 = time.time()
    dH, qH = restrict_mul_to_subspace_anf(na, nb, [h_parent])
    qsH = QuadSpace(dH, qH)
    if use_stab:
        n_stab, free, orbs = stabilizer_orbits_on_hyperplane(na, nb, h_parent)
        h2_reps = [o[0] for o in orbs]
        osz_map = {o[0]: o[1] for o in orbs}
    else:
        n_stab = 1
        h2_reps = list(range(1, 1 << dH))
        osz_map = {h2: 1 for h2 in h2_reps}

    # Split into chunks across 16 workers
    chunk = max(1, (len(h2_reps) + MAX_WORKERS * 2 - 1) // (MAX_WORKERS * 2))
    batches = [(dH, tuple(qH), h2_reps[i:i + chunk]) for i in range(0, len(h2_reps), chunk)]
    all_fails: List[Tuple[int, str, int, int, int]] = []
    c1_pass_planes = 0
    with ProcessPoolExecutor(max_workers=MAX_WORKERS) as ex:
        for fails, _ in ex.map(_scan_codim2_batch, batches):
            for (h2, kind, r1, dq) in fails:
                all_fails.append((h2, kind, r1, dq, osz_map[h2]))
    fail_planes = sum(x[4] for x in all_fails)
    total_planes = (1 << dH) - 1
    c1_pass_planes = total_planes - fail_planes
    z0_planes = sum(x[4] for x in all_fails if x[1] == "0slack_full")
    c1f_planes = sum(x[4] for x in all_fails if x[1] == "case1_fail")
    return {
        "h": hex(h_parent), "dH": dH, "r1H": qsH.r1, "dimQstarH": qsH.dim_qstar,
        "stab": n_stab, "n_orbs": len(h2_reps), "total_planes": total_planes,
        "c1_pass_planes": c1_pass_planes,
        "fail_orbs": len(all_fails), "fail_planes": fail_planes,
        "z0_planes": z0_planes, "c1f_planes": c1f_planes,
        "sample_fails": [(hex(x[0]), x[1], x[2], x[3], x[4]) for x in sorted(all_fails)[:10]],
        "time_s": round(time.time() - t0, 2),
    }


def main() -> None:
    t_all = time.time()
    print("=" * 96, flush=True)
    print("WAVE 37D / SKETCH 55 — EXP 0: FAST SCOUTING PROBE (Mul_6 3-SLACK + ASYMPTOTIC ALL-n LAW)", flush=True)
    print("=" * 96, flush=True)

    # ------------------------------------------------------------------
    # PART A: ALL Pure-a Hyperplane Orbits of Mul_6 (2,047 codim-2 planes each!)
    # ------------------------------------------------------------------
    orbs6 = enumerate_hyperplane_orbits(6, 6)
    pure_a_6 = [(h, osz) for (h, osz) in orbs6 if h < 64]
    print(f"\n=== [A] ALL {len(pure_a_6)} PURE-a HYPERPLANE ORBITS OF Mul_6 (d=11, 2,047 codim-2 planes each) ===", flush=True)
    for (h, osz) in pure_a_6:
        rep = scan_hyperplane_codim2_hardfails(6, 6, h, use_stab=True)
        print(
            f"  Mul_6 pure-a h={rep['h']:>4s} (osz={osz:2d}, r1={rep['r1H']}, Q*={rep['dimQstarH']}, stab={rep['stab']:2d}, orbs={rep['n_orbs']:4d}): "
            f"c1_pass={rep['c1_pass_planes']}/{rep['total_planes']} | HARD_FAILS={rep['fail_planes']} "
            f"(0slack={rep['z0_planes']}, c1f={rep['c1f_planes']}) sample={rep['sample_fails'][:5]} [{rep['time_s']}s]",
            flush=True,
        )

    # Also test 3 representative mixed a+b orbits of Mul_6!
    mixed_6 = [0x41, 0x15B, 0xFFF]
    print(f"\n=== [A2] REPRESENTATIVE MIXED a+b ORBITS OF Mul_6 ===", flush=True)
    for h in mixed_6:
        rep = scan_hyperplane_codim2_hardfails(6, 6, h, use_stab=True)
        print(
            f"  Mul_6 mixed  h={rep['h']:>5s} (r1={rep['r1H']}, Q*={rep['dimQstarH']}, stab={rep['stab']:2d}, orbs={rep['n_orbs']:4d}): "
            f"c1_pass={rep['c1_pass_planes']}/{rep['total_planes']} | HARD_FAILS={rep['fail_planes']} "
            f"(0slack={rep['z0_planes']}, c1f={rep['c1f_planes']}) [{rep['time_s']}s]",
            flush=True,
        )

    # ------------------------------------------------------------------
    # PART B: ALL Pure-a Orbits + Mixed Orbits of Mul_{5,6} (for Mul_6 Q-Orb 1&2 at 2-slack!)
    # ------------------------------------------------------------------
    orbs56 = enumerate_hyperplane_orbits(5, 6)
    pure_a_56 = [(h, osz) for (h, osz) in orbs56 if h < 32]
    pure_b_56 = [(h, osz) for (h, osz) in orbs56 if (h & 31) == 0]
    print(f"\n=== [B] PURE-a ({len(pure_a_56)}) & PURE-b ({len(pure_b_56)}) + MIXED ORBITS OF Mul_{{5,6}} (1,023 codim-2 planes each) ===", flush=True)
    for tag, lst in [("pure-a", pure_a_56), ("pure-b", pure_b_56[:5]), ("mixed", [(0x21, 3), (0x15B, 6), (0x7FF, 1)])]:
        for (h, osz) in lst:
            rep = scan_hyperplane_codim2_hardfails(5, 6, h, use_stab=True)
            print(
                f"  Mul_{{5,6}} {tag:6s} h={rep['h']:>5s} (r1={rep['r1H']}, Q*={rep['dimQstarH']}): "
                f"c1_pass={rep['c1_pass_planes']}/{rep['total_planes']} | HARD_FAILS={rep['fail_planes']} "
                f"(0slack={rep['z0_planes']}, c1f={rep['c1f_planes']}) sample={rep['sample_fails'][:3]} [{rep['time_s']}s]",
                flush=True,
            )

    # ------------------------------------------------------------------
    # PART C: ALL 15 Symplectic Lagrangians of Mul_6 (q0 + qinf = a0*b0 + a5*b5, d=10!)
    # ------------------------------------------------------------------
    print("\n=== [C] ALL 15 SYMPLECTIC LAGRANGIANS OF Mul_6 (q0+qinf = a0 b0 + a5 b5, d=10) ===", flush=True)
    # Mul_6 coords: a0=0..a5=5, b0=6..b5=11. Symplectic basis: [a0=0x1, b0=0x40, a5=0x20, b5=0x800]
    basis4 = [0x1, 0x40, 0x20, 0x800]
    def symp4(u: int, v: int) -> int:
        return (
            (((u >> 0) & 1) & ((v >> 1) & 1))
            ^ (((u >> 1) & 1) & ((v >> 0) & 1))
            ^ (((u >> 2) & 1) & ((v >> 3) & 1))
            ^ (((u >> 3) & 1) & ((v >> 2) & 1))
        )
    def lift4(m4: int) -> int:
        out = 0
        for i in range(4):
            if (m4 >> i) & 1:
                out ^= basis4[i]
        return out
    lag_planes = sorted({
        tuple(sorted((u, v, u ^ v))[:2])
        for u in range(1, 16) for v in range(u + 1, 16)
        if symp4(u, v) == 0
    })
    for idx, (h1, h2) in enumerate(lag_planes, 1):
        H1, H2 = lift4(h1), lift4(h2)
        dL, qL = restrict_mul_to_subspace_anf(6, 6, [H1, H2])
        qsL = QuadSpace(dL, qL)
        # Scan all 1,023 hyperplanes of Lag idx in parallel!
        h3_all = list(range(1, 1 << dL))
        chunk = max(1, (len(h3_all) + MAX_WORKERS * 2 - 1) // (MAX_WORKERS * 2))
        batches = [(dL, tuple(qL), h3_all[i:i + chunk]) for i in range(0, len(h3_all), chunk)]
        fails = []
        with ProcessPoolExecutor(max_workers=MAX_WORKERS) as ex:
            for fl, _ in ex.map(_scan_codim2_batch, batches):
                fails.extend(fl)
        z0 = sum(1 for x in fails if x[1] == "0slack_full")
        c1f = sum(1 for x in fails if x[1] == "case1_fail")
        print(
            f"  Mul_6 Lag {idx:2d} ({hex(H1):>5s},{hex(H2):>5s}) d={dL} r1={qsL.r1:2d} dimQ*={qsL.dim_qstar} | "
            f"1023 hyperplanes: c1_pass={1023 - len(fails):4d}/1023 (0slack={z0}, c1f={c1f})",
            flush=True,
        )

    # ------------------------------------------------------------------
    # PART D: ASYMPTOTIC SCALING ACROSS n = 3..7 (Middle-Cut, Pure-a Cuts, R_{<=4}, Lambda=108!)
    # ------------------------------------------------------------------
    print("\n=== [D] ASYMPTOTIC SCALING OF Mul_n & Mul_{n-1,n} (n = 3..7) ===", flush=True)
    for (na, nb) in [(3, 3), (3, 4), (4, 4), (4, 5), (5, 5), (5, 6), (6, 6), (6, 7), (7, 7)]:
        t1 = time.time()
        d, qms = mul_pure_quads(na, nb)
        qs = QuadSpace(d, qms)
        rle4 = [m for m in range(1 << qs.r1) if qs.ranks[m] <= 4]
        dim_rle4 = len(gf2_rref(rle4))
        ann = gf2_nullspace_of_rows([bv for _, bv in gf2_rref(rle4)], qs.r1)
        has_108 = (108 < (1 << qs.r1)) and all((m & 108).bit_count() % 2 == 0 for m in rle4)
        print(
            f"  Mul_{{{na},{nb}}} (d={d:2d}, r1={qs.r1:2d}): dimQ*={qs.dim_qstar}, #rk2={len(qs.rk2_list)}, "
            f"dim(R<=4)={dim_rle4}, codim(R<=4)={qs.r1 - dim_rle4}, 108_in_perp={has_108}, "
            f"ann_basis={[hex(x) for x in ann[:4]]} [{time.time()-t1:.2f}s]",
            flush=True,
        )

    # Check middle-cut {a_k = 0, b_k = 0} for n = 5, 6, 7!
    print("\n=== [D2] MIDDLE-CUT & SINGLE-COORD CUTS {a_i = 0, b_j = 0} ON Mul_5, Mul_6, Mul_7 ===", flush=True)
    for n in (5, 6, 7):
        hits = []
        for i in range(1, n - 1):
            for j in range(1, n - 1):
                if i > j:
                    continue
                d2, q2 = restrict_mul_to_subspace_anf(n, n, [1 << i, 1 << (n + j)])
                qs2 = QuadSpace(d2, q2)
                c1_ok = (qs2.miss > 0) and certify_case1_zerosat(qs2, extract_pfaffians=False)["case1_ok"]
                hits.append((i, j, qs2.r1, qs2.dim_qstar, qs2.miss, c1_ok))
        print(f"  Mul_{n} interior {{a_i=0, b_j=0}}: {[(f'({i},{j})', f'r1={r1}', f'Q*={dq}', f'c1={c1}') for (i,j,r1,dq,ms,c1) in hits]}", flush=True)

    # Check Mul_{2, n} and Mul_{3, n} for n = 3..7!
    print("\n=== [D3] ASYMMETRIC Mul_{k, n} THRESHOLD (k = 2, 3, 4; n = 4..7) ===", flush=True)
    for k in (2, 3, 4):
        for n in range(max(k, 4), 8):
            d, qms = mul_pure_quads(k, n)
            qs = QuadSpace(d, qms)
            c1 = certify_case1_zerosat(qs, extract_pfaffians=False) if qs.miss > 0 else {"case1_ok": False, "mode": "0slack_full"}
            print(f"  Mul_{{{k},{n}}} (d={d:2d}, r1={qs.r1:2d}): dimQ*={qs.dim_qstar}, miss={qs.miss}, c1_ok={c1['case1_ok']} ({c1['mode']})", flush=True)

    print(f"\n[EXP 0 DONE] total wall = {time.time() - t_all:.2f}s", flush=True)


if __name__ == "__main__":
    main()
