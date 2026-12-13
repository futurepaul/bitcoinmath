#!/usr/bin/env python3
r"""
Wave 37D / Sketch 55 — Exp 1B (5-Second Critical Falsify-First Check on ALL 381 Mul_6 Orbits' Q*!):
  For EVERY ONE of the 381 hyperplane orbits H_1 of Mul_6 (d=11):
    - Compute (r1, dim Q*, #rk2, rank spectrum of Q*, and for EVERY 2-plane Pi = {q1, q2, q1^q2} <= Q*,
      compute min_rank(Pi) = min(rk(q1), rk(q2), rk(q1^q2))!)
  CRITICAL QUESTION FOR MC(Mul_6) >= 15 (Double Drop-by-1):
    Does ANY of the 381 Mul_6 hyperplanes have a 2-plane in Q* whose MINIMUM rank is >= 6
    (forcing codim >= 4 drop to d <= 7)?!
    And on Mul_6 h = 0x1b (dim Q* = 5), test ALL 2-planes with min_rank == 4 or >= 6!
"""

from __future__ import annotations

from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import os
import sys
import time
from typing import Dict, List, Tuple

sys.path.insert(
    0,
    os.path.join(
        os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
        "colab-mul6-mc14-exact-mul5",
    ),
)
from zerosat_engine import (
    QuadSpace,
    enumerate_hyperplane_orbits,
    get_ctx,
    gf2_rank,
    gf2_rref,
    planes_in_basis,
    restrict_mul_to_subspace_anf,
    span_elements,
)

MAX_WORKERS = 16


def _audit_orbit_qstar(args: Tuple[int, int]) -> Dict:
    h, osz = args
    d, qms = restrict_mul_to_subspace_anf(6, 6, [h])
    ctx = get_ctx(d)
    r1 = len(qms)
    basis_S = [ctx.qmask_to_alt(q) for q in qms]
    N = 1 << r1
    ranks = [0] * N
    rk2 = []
    S_c = [0] * d
    prev_g = 0
    for st in range(1, N):
        g = st ^ (st >> 1)
        bit = (g ^ prev_g).bit_length() - 1
        prev_g = g
        Sb = basis_S[bit]
        for r in range(d):
            S_c[r] ^= Sb[r]
        rk = gf2_rank(S_c)
        ranks[g] = rk
        if rk == 2:
            rk2.append(g)
    qstar_b = [bv for _, bv in gf2_rref(rk2)]
    dim_qs = len(qstar_b)
    planes = planes_in_basis(qstar_b)
    min_rk_hist: Counter = Counter()
    max_min_rk = 0
    hard_planes = []
    for (u, v) in planes:
        mr = min(ranks[u], ranks[v], ranks[u ^ v])
        min_rk_hist[mr] += 1
        if mr > max_min_rk:
            max_min_rk = mr
        if mr >= 6:
            hard_planes.append((hex(u), hex(v), ranks[u], ranks[v], ranks[u ^ v]))
    return {
        "h": hex(h), "h_int": h, "osz": osz, "r1": r1,
        "dim_qstar": dim_qs, "n_rk2": len(rk2),
        "n_planes": len(planes),
        "max_min_rk": max_min_rk,
        "min_rk_hist": dict(sorted(min_rk_hist.items())),
        "hard_planes": hard_planes[:5],
    }


def main() -> None:
    t0 = time.time()
    orbs = enumerate_hyperplane_orbits(6, 6)
    print(f"=== AUDITING Q* 2-PLANE MIN-RANKS ACROSS ALL {len(orbs)} Mul_6 HYPERPLANE ORBITS ===", flush=True)
    with ProcessPoolExecutor(max_workers=MAX_WORKERS) as ex:
        recs = list(ex.map(_audit_orbit_qstar, orbs, chunksize=8))

    dq_hist = Counter(r["dim_qstar"] for r in recs)
    mmr_hist = Counter(r["max_min_rk"] for r in recs)
    print(f"  dim(Q*) across 381 orbits: {dict(sorted(dq_hist.items()))}", flush=True)
    print(f"  max(min_rank(Pi)) across 381 orbits: {dict(sorted(mmr_hist.items()))}", flush=True)

    ge6 = [r for r in recs if r["max_min_rk"] >= 6]
    print(f"  Orbits with SOME 2-plane having min_rank >= 6: {len(ge6)} / 381", flush=True)
    for r in ge6[:20]:
        print(
            f"    h={r['h']:>5s} (osz={r['osz']:2d}, r1={r['r1']}, Q*={r['dim_qstar']}, #rk2={r['n_rk2']}): "
            f"min_rk_hist={r['min_rk_hist']} hard={r['hard_planes'][:3]}",
            flush=True,
        )

    q4plus = [r for r in recs if r["dim_qstar"] >= 4]
    print(f"\n  ALL orbits with dim(Q*) >= 4 ({len(q4plus)} / 381):", flush=True)
    for r in q4plus:
        print(
            f"    h={r['h']:>5s} (osz={r['osz']:2d}, r1={r['r1']}, Q*={r['dim_qstar']}, #rk2={r['n_rk2']}): "
            f"min_rk_hist={r['min_rk_hist']}",
            flush=True,
        )
    print(f"\n[DONE in {time.time()-t0:.2f}s]", flush=True)


if __name__ == "__main__":
    main()
