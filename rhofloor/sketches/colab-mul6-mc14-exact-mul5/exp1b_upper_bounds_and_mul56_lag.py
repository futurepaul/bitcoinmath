#!/usr/bin/env python3
r"""
Wave 36E / Sketch 50 — Experiment 1B:
  1. Explicit Verified Upper-Bound Circuits for Mul_6 (<= 17 AND) & Mul_{5,6} (<= 16 AND),
     plus non-bilinear depth-1 QuadFlip & BilinFlip hunt for tighter 16-AND Mul_6 / 15-AND Mul_{5,6}!
  2. Complete 15-Lagrangian Sp_4(F_2) Audit on Mul_{5,6} Q-Orb 3 (q_0 + q_inf = a_0*b_0 + a_4*b_5),
     comparing Bipartite Mul_{4,5} cuts vs. Cross-Mixed Symplectic Lagrangians (Lag 12..15)!
"""

from __future__ import annotations

from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import json
import os
import random
import sys
import time
from typing import Dict, List, Sequence, Set, Tuple

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from zerosat_engine import (
    QuadSpace,
    certify_1slack_zerosat,
    certify_case1_zerosat,
    gf2_mat_mul,
    gf2_mat_mul_vec,
    gf2_transpose,
    mul_pure_quads,
    restrict_quads_to_subspace_anf,
)

MAX_WORKERS = 16


# =============================================================================
# 1. Bilinear Flip-Graph & Non-Bilinear Depth-1 QuadFlip for Mul_6 & Mul_{5,6}
# =============================================================================

def outer_bits(u: int, v: int, na: int, nb: int) -> int:
    out = 0
    for i in range(na):
        if (u >> i) & 1:
            out |= v << (i * nb)
    return out


def mul_ab_tensor(na: int, nb: int) -> List[int]:
    targets = []
    for k in range(na + nb - 1):
        bits = 0
        for i in range(na):
            j = k - i
            if 0 <= j < nb:
                bits |= 1 << (i * nb + j)
        targets.append(bits)
    return targets


def schoolbook_scheme(na: int, nb: int) -> List[Tuple[int, int, int]]:
    return [(1 << i, 1 << j, 1 << (i + j)) for i in range(na) for j in range(nb)]


def karatsuba6_scheme() -> List[Tuple[int, int, int]]:
    """Standard 18-mult Karatsuba for Mul_6 = 3 x Mul_3 (each Mul_3 = 6 mults)."""
    # Mul_3 exact 6-mult bilinear scheme on 3 bits -> 5 outputs:
    m3 = [
        (0b001, 0b001, 0b00001),  # a0*b0 -> c0
        (0b010, 0b010, 0b00100),  # a1*b1 -> c2
        (0b100, 0b100, 0b10000),  # a2*b2 -> c4
        (0b011, 0b011, 0b00010),  # (a0+a1)(b0+b1) + a0b0 + a1b1 -> c1
        (0b110, 0b110, 0b01000),  # (a1+a2)(b1+b2) + a1b1 + a2b2 -> c3
        (0b101, 0b101, 0b00100),  # (a0+a2)(b0+b2) + a0b0 + a2b2 + a1b1 -> c2
    ]
    # Let's build exact Mul_3 cleanly:
    m3_exact = [
        (0b001, 0b001, 0b00111),  # a0*b0 contributes to c0, c1, c2
        (0b010, 0b010, 0b01110),  # a1*b1 contributes to c1, c2, c3
        (0b100, 0b100, 0b11100),  # a2*b2 contributes to c2, c3, c4
        (0b011, 0b011, 0b00010),  # (a0+a1)(b0+b1) -> c1
        (0b110, 0b110, 0b01000),  # (a1+a2)(b1+b2) -> c3
        (0b101, 0b101, 0b00100),  # (a0+a2)(b0+b2) -> c2
    ]
    # Verify Mul_3
    acc3 = [0] * 5
    for u, v, w in m3_exact:
        ob = outer_bits(u, v, 3, 3)
        for k in range(5):
            if (w >> k) & 1:
                acc3[k] ^= ob
    assert acc3 == mul_ab_tensor(3, 3)

    # Combine A0 + x^3 A1 and B0 + x^3 B1:
    # A0*B0 contributes to shift 0 and shift 3; A1*B1 to shift 3 and shift 6; (A0+A1)(B0+B1) to shift 3
    terms = []
    for u, v, w in m3_exact:
        terms.append((u, v, w ^ (w << 3)))
        terms.append((u << 3, v << 3, (w << 3) ^ (w << 6)))
        terms.append((u | (u << 3), v | (v << 3), w << 3))
    return terms


def verify_bilin_exhaustive(na: int, nb: int, scheme: Sequence[Tuple[int, int, int]]) -> None:
    M = na + nb - 1
    acc = [0] * M
    for u, v, w in scheme:
        ob = outer_bits(u, v, na, nb)
        for k in range(M):
            if (w >> k) & 1:
                acc[k] ^= ob
    assert acc == mul_ab_tensor(na, nb), "Tensor mismatch!"
    # Also brute-force check all 2^{na+nb} inputs!
    for a in range(1 << na):
        for b in range(1 << nb):
            prod = 0
            for i in range(na):
                if (a >> i) & 1:
                    prod ^= b << i
            out = 0
            for u, v, w in scheme:
                if ((u & a).bit_count() & 1) and ((v & b).bit_count() & 1):
                    out ^= w
            assert out == prod


def bilin_flip_search(
    na: int, nb: int, seed_scheme: List[Tuple[int, int, int]],
    restarts: int = 40, steps: int = 120000, rng_seed: int = 2026
) -> Tuple[int, List[Tuple[int, int, int]], List[List[Tuple[int, int, int]]]]:
    rng = random.Random(rng_seed)
    M = na + nb - 1
    target = mul_ab_tensor(na, nb)

    def reduce_terms(terms):
        ts = [t for t in terms if t[0] and t[1] and t[2]]
        changed = True
        while changed:
            changed = False
            for axis_a, axis_b, axis_c in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
                by_ab: Dict[Tuple[int, int], int] = {}
                for t in ts:
                    k = (t[axis_a], t[axis_b])
                    if k in by_ab:
                        by_ab[k] ^= t[axis_c]
                        changed = True
                    else:
                        by_ab[k] = t[axis_c]
                new_ts = []
                for (va, vb), vc in by_ab.items():
                    if vc:
                        rec = [0, 0, 0]
                        rec[axis_a] = va; rec[axis_b] = vb; rec[axis_c] = vc
                        new_ts.append((rec[0], rec[1], rec[2]))
                ts = new_ts
        return ts

    def verify(terms):
        acc = [0] * M
        for u, v, w in terms:
            ob = outer_bits(u, v, na, nb)
            for k in range(M):
                if (w >> k) & 1:
                    acc[k] ^= ob
        return acc == target

    best = reduce_terms(seed_scheme)
    assert verify(best)
    distinct = {tuple(sorted(best)): list(best)}

    for r in range(restarts):
        ts = list(rng.choice(list(distinct.values())))
        max_len = len(best) + 2
        for st in range(steps):
            L = len(ts)
            if L < max_len and rng.random() < 0.015:
                i, j = rng.sample(range(L), 2)
                u1, v1, w1 = ts[i]; u2, v2, w2 = ts[j]
                mode = rng.randrange(3)
                new_ts = [ts[k] for k in range(L) if k != i and k != j]
                if mode == 0:
                    new_ts.extend([(u1, v1 ^ v2, w1), (u1 ^ u2, v2, w1), (u2, v2, w1 ^ w2)])
                elif mode == 1:
                    new_ts.extend([(u1 ^ u2, v1, w1), (u2, v1 ^ v2, w1), (u2, v2, w1 ^ w2)])
                else:
                    new_ts.extend([(u1, v1, w1 ^ w2), (u1 ^ u2, v1, w2), (u2, v1 ^ v2, w2)])
                ts = reduce_terms(new_ts)
            else:
                axis = rng.randrange(3)
                buckets: Dict[int, List[int]] = {}
                for idx, t in enumerate(ts):
                    buckets.setdefault(t[axis], []).append(idx)
                cands = [idxs for idxs in buckets.values() if len(idxs) >= 2]
                if not cands:
                    continue
                i, j = rng.sample(rng.choice(cands), 2)
                u1, v1, w1 = ts[i]; u2, v2, w2 = ts[j]
                if axis == 0:
                    if rng.getrandbits(1): ts[i], ts[j] = (u1, v1 ^ v2, w1), (u2, v2, w1 ^ w2)
                    else: ts[i], ts[j] = (u1, v1, w1 ^ w2), (u2, v1 ^ v2, w2)
                elif axis == 1:
                    if rng.getrandbits(1): ts[i], ts[j] = (u1 ^ u2, v1, w1), (u2, v2, w1 ^ w2)
                    else: ts[i], ts[j] = (u1, v1, w1 ^ w2), (u1 ^ u2, v2, w2)
                else:
                    if rng.getrandbits(1): ts[i], ts[j] = (u1 ^ u2, v1, w1), (u2, v1 ^ v2, w2)
                    else: ts[i], ts[j] = (u1, v1 ^ v2, w1), (u1 ^ u2, v2, w2)
                ts = reduce_terms(ts)

            if len(ts) < len(best):
                assert verify(ts)
                best = list(ts)
                distinct = {tuple(sorted(best)): list(best)}
                max_len = len(best) + 2
                print(f"    [BilinFlip Mul_{{{na},{nb}}}] improved -> {len(best)} mults (restart {r}, step {st})!", flush=True)
            elif len(ts) == len(best) and len(distinct) < 8:
                key = tuple(sorted(ts))
                if key not in distinct:
                    assert verify(ts)
                    distinct[key] = list(ts)
    return len(best), best, list(distinct.values())


def quad_depth1_flip_search(
    na: int, nb: int, seed_bilin: List[Tuple[int, int, int]],
    restarts: int = 24, steps: int = 60000, rng_seed: int = 31337
) -> Tuple[int, List[Tuple[int, int, int]]]:
    rng = random.Random(rng_seed)
    d = na + nb
    init_ts = [(u, v << na, w) for (u, v, w) in seed_bilin]

    def canon_pair(u: int, v: int) -> Tuple[int, int]:
        if u == 0 or v == 0 or u == v:
            return (0, 0)
        arr = sorted((u, v, u ^ v))
        return (arr[0], arr[1])

    def reduce_alt(terms):
        ts = []
        for u, v, w in terms:
            cp = canon_pair(u, v)
            if cp[0] and w:
                ts.append((cp[0], cp[1], w))
        changed = True
        while changed:
            changed = False
            by_uv: Dict[Tuple[int, int], int] = {}
            for u, v, w in ts:
                k = (u, v)
                if k in by_uv:
                    by_uv[k] ^= w; changed = True
                else:
                    by_uv[k] = w
            ts = [(u, v, w) for (u, v), w in by_uv.items() if w]
            by_w: Dict[int, List[int]] = {}
            for idx, (u, v, w) in enumerate(ts):
                by_w.setdefault(w, []).append(idx)
            merged = False
            for w, idxs in by_w.items():
                if len(idxs) < 2:
                    continue
                vec_owner: Dict[int, Tuple[int, int]] = {}
                for idx in idxs:
                    u, v, _ = ts[idx]
                    for vec, other in ((u, v), (v, u), (u ^ v, u)):
                        if vec in vec_owner:
                            pidx, pother = vec_owner[vec]
                            if pidx != idx:
                                cp = canon_pair(vec, pother ^ other)
                                new_ts = [ts[k] for k in range(len(ts)) if k != pidx and k != idx]
                                if cp[0]:
                                    new_ts.append((cp[0], cp[1], w))
                                ts = new_ts; changed = True; merged = True; break
                        else:
                            vec_owner[vec] = (idx, other)
                    if merged:
                        break
                if merged:
                    break
        return ts

    best = reduce_alt(init_ts)
    for r in range(restarts):
        ts = list(best)
        max_len = len(best) + 3
        for st in range(steps):
            L = len(ts)
            if L < max_len and rng.random() < 0.02:
                if rng.getrandbits(1):
                    i = rng.randrange(L)
                    u, v, w = ts[i]
                    if rng.getrandbits(1): u, v = v, u
                    elif rng.getrandbits(1): u, v = u ^ v, v
                    x = rng.randrange(1, 1 << d)
                    if x not in (0, u, v, u ^ v):
                        ts = reduce_alt([ts[k] for k in range(L) if k != i] + [(u, v ^ x, w), (u, x, w)])
                else:
                    i, j = rng.sample(range(L), 2)
                    u1, v1, w1 = ts[i]; u2, v2, w2 = ts[j]
                    if w1 != w2:
                        ts = reduce_alt([ts[k] for k in range(L) if k != i and k != j] + [(u1, v1, w1 ^ w2), (u1, v1, w2), (u2, v2, w2)])
                if len(ts) < len(best):
                    best = list(ts); max_len = len(best) + 3
                    print(f"    [!!! QuadDepth1Flip Mul_{{{na},{nb}}} BREAKTHROUGH -> {len(best)} !!!]", flush=True)
                continue
            if rng.random() < 0.72:
                vmap: Dict[int, List[Tuple[int, int]]] = {}
                for idx, (u, v, w) in enumerate(ts):
                    vmap.setdefault(u, []).append((idx, v))
                    vmap.setdefault(v, []).append((idx, u))
                    vmap.setdefault(u ^ v, []).append((idx, u))
                cands = [(vec, lst) for vec, lst in vmap.items() if len(lst) >= 2]
                if not cands: continue
                vec, lst = rng.choice(cands)
                (i, o1), (j, o2) = rng.sample(lst, 2)
                w1, w2 = ts[i][2], ts[j][2]
                if rng.getrandbits(1): ts[i], ts[j] = (vec, o1 ^ o2, w1), (vec, o2, w1 ^ w2)
                else: ts[i], ts[j] = (vec, o1, w1 ^ w2), (vec, o1 ^ o2, w2)
                ts = reduce_alt(ts)
            else:
                wmap: Dict[int, List[int]] = {}
                for idx, (_, _, w) in enumerate(ts): wmap.setdefault(w, []).append(idx)
                cands = [idxs for idxs in wmap.values() if len(idxs) >= 2]
                if not cands: continue
                i, j = rng.sample(rng.choice(cands), 2)
                u1, v1, w1 = ts[i]; u2, v2, w2 = ts[j]
                if rng.getrandbits(1): u1, v1 = v1, u1
                if rng.getrandbits(1): u2, v2 = v2, u2
                ts[i], ts[j] = (u1 ^ u2, v1, w1), (u2, v1 ^ v2, w2)
                ts = reduce_alt(ts)
            if len(ts) < len(best):
                best = list(ts); max_len = len(best) + 3
                print(f"    [!!! QuadDepth1Flip Mul_{{{na},{nb}}} BREAKTHROUGH -> {len(best)} !!!]", flush=True)
    return len(best), best


# =============================================================================
# 2. All 15 Symplectic Lagrangian 2-Planes of Sp_4(F_2) on Mul_{5,6}
# =============================================================================

def enumerate_sp4_lagrangian_planes() -> List[Tuple[int, int]]:
    def symp(u: int, v: int) -> int:
        return (
            (((u >> 0) & 1) & ((v >> 1) & 1)) ^ (((u >> 1) & 1) & ((v >> 0) & 1))
            ^ (((u >> 2) & 1) & ((v >> 3) & 1)) ^ (((u >> 3) & 1) & ((v >> 2) & 1))
        )
    planes: Set[Tuple[int, int]] = set()
    for u in range(1, 16):
        for v in range(u + 1, 16):
            if symp(u, v) == 0:
                arr = sorted((u, v, u ^ v))
                planes.add((arr[0], arr[1]))
    return sorted(planes)


def lift_4bit(m4: int, coords4: Sequence[int]) -> int:
    out = 0
    for i, c in enumerate(coords4):
        if (m4 >> i) & 1:
            out |= 1 << c
    return out


def _check_lag_h3_worker(args: Tuple[int, Tuple[int, ...], int]) -> Tuple[int, bool, str, int]:
    dL, qL, h3 = args
    dK, qK = restrict_quads_to_subspace_anf(dL, qL, [h3])
    r = certify_1slack_zerosat(dK, qK, extract_pfaffians=False, allow_tier2=True, allow_tier3=True)
    return h3, r["sealed"], r["mode"], r["r1"]


def main() -> None:
    t0 = time.time()
    print("=" * 94, flush=True)
    print("WAVE 36E / SKETCH 50 — EXP 1B: Mul_6 & Mul_{5,6} UPPER BOUNDS + 15-LAGRANGIAN Sp_4 AUDIT", flush=True)
    print("=" * 94, flush=True)

    # 1. Mul_6 & Mul_{5,6} Bilinear & QuadDepth1 Upper Bounds
    print("\n=== [1] UPPER-BOUND CIRCUIT SYNTHESIS & EXHAUSTIVE VERIFICATION ===", flush=True)
    k6 = karatsuba6_scheme()
    verify_bilin_exhaustive(6, 6, k6)
    print(f"  [Mul_6] Karatsuba seed verified: {len(k6)} mults (4,096/4,096)", flush=True)
    rk6, best6, dist6 = bilin_flip_search(6, 6, k6, restarts=36, steps=100000, rng_seed=2026)
    verify_bilin_exhaustive(6, 6, best6)
    print(f"  [Mul_6] BilinFlip BEST = {rk6} AND gates ({len(dist6)} distinct schemes, 4,096/4,096 VERIFIED!)", flush=True)

    # Seed Mul_{5,6} by dropping a_5 from best6!
    seed56 = [(u & 0x1F, v, w & 0x3FF) for (u, v, w) in best6 if (u & 0x1F) and (w & 0x3FF)]
    rk56, best56, dist56 = bilin_flip_search(5, 6, seed56, restarts=36, steps=100000, rng_seed=2027)
    verify_bilin_exhaustive(5, 6, best56)
    print(f"  [Mul_{{5,6}}] BilinFlip BEST = {rk56} AND gates ({len(dist56)} distinct schemes, 2,048/2,048 VERIFIED!)", flush=True)

    # Also test QuadDepth1Flip (non-bilinear mixing a & b!) on both!
    q6_best, _ = quad_depth1_flip_search(6, 6, best6, restarts=16, steps=50000, rng_seed=31337)
    q56_best, _ = quad_depth1_flip_search(5, 6, best56, restarts=16, steps=50000, rng_seed=31338)
    print(f"  [QuadDepth1Flip] Mul_6 best = {q6_best} | Mul_{{5,6}} best = {q56_best}", flush=True)

    # 2. Complete 15-Lagrangian Sp_4(F_2) Audit on Mul_{5,6} (a0=0, b0=5, a4=4, b5=10)
    print("\n=== [2] ALL 15 SYMPLECTIC LAGRANGIAN 2-PLANES ON Mul_{5,6} (q_0 + q_inf = a_0*b_0 + a_4*b_5) ===", flush=True)
    d11, q11 = mul_pure_quads(5, 6)
    coords4 = [0, 5, 4, 10]
    lag_planes = enumerate_sp4_lagrangian_planes()
    lag_summaries = []
    for idx, (h1_4, h2_4) in enumerate(lag_planes):
        h1_11 = lift_4bit(h1_4, coords4)
        h2_11 = lift_4bit(h2_4, coords4)
        dL, qL = restrict_quads_to_subspace_anf(d11, q11, [h1_11, h2_11])
        r_self = certify_1slack_zerosat(dL, qL, extract_pfaffians=False, allow_tier2=True, allow_tier3=True)
        entry = {
            "idx": idx + 1, "h1_4": h1_4, "h2_4": h2_4,
            "h1_11": hex(h1_11), "h2_11": hex(h2_11),
            "d_L": dL, "r1_L": len(qL), "dim_qstar": r_self["dim_qstar"],
            "self_sealed": r_self["sealed"], "self_mode": r_self["mode"],
            "self_time_s": r_self["time_s"],
        }
        lag_summaries.append(entry)
        print(
            f"  [Mul_{{5,6}} Lag {idx+1:2d}/15] ({hex(h1_11):>5s},{hex(h2_11):>5s}) d={dL} r1={len(qL)} Q*={r_self['dim_qstar']} "
            f"self={r_self['sealed']} ({r_self['mode']}) [{r_self['time_s']}s]",
            flush=True,
        )

    # Full 511-hyperplane audit of Cross-Mixed Lag 12 ({a4+b0=0, a0+b5=0}, index 12 -> idx 11)!
    lag12 = lag_summaries[11]
    h1_11, h2_11 = int(lag12["h1_11"], 16), int(lag12["h2_11"], 16)
    dL12, qL12 = restrict_quads_to_subspace_anf(d11, q11, [h1_11, h2_11])
    print(f"\n  [Auditing ALL 511 hyperplanes of Mul_{{5,6}} Cross-Mixed Lag 12 ({hex(h1_11)}, {hex(h2_11)}), d={dL12}, r1={len(qL12)}...]", flush=True)
    t_l12 = time.time()
    tasks = [(dL12, tuple(qL12), h3) for h3 in range(1, 512)]
    with ProcessPoolExecutor(max_workers=MAX_WORKERS) as ex:
        l12_res = list(ex.map(_check_lag_h3_worker, tasks, chunksize=8))
    l12_modes = Counter(m for _, _, m, _ in l12_res)
    l12_sealed = [h3 for h3, ok, _, _ in l12_res if ok]
    dt_l12 = round(time.time() - t_l12, 2)
    print(
        f"  [Mul_{{5,6}} Lag 12 DONE] sealed={len(l12_sealed)}/511 ({100*len(l12_sealed)/511:.1f}%)! "
        f"modes={dict(l12_modes)} [{dt_l12}s]",
        flush=True,
    )

    out = {
        "upper_bounds": {
            "Mul_6_bilin_best": rk6,
            "Mul_6_quad1_best": q6_best,
            "Mul_6_17_hex": [[hex(u), hex(v), hex(w)] for (u, v, w) in best6],
            "Mul_56_bilin_best": rk56,
            "Mul_56_quad1_best": q56_best,
            "Mul_56_16_hex": [[hex(u), hex(v), hex(w)] for (u, v, w) in best56],
        },
        "mul56_15_lagrangians": lag_summaries,
        "mul56_lag12_511_audit": {
            "h1_11": hex(h1_11), "h2_11": hex(h2_11),
            "d_L": dL12, "r1_L": len(qL12),
            "sealed_count": len(l12_sealed),
            "total": 511,
            "mode_hist": dict(l12_modes),
            "time_s": dt_l12,
        },
        "total_wall_s": round(time.time() - t0, 2),
    }
    with open("/tmp/exp1b_ub_and_lag.json", "w") as f:
        json.dump(out, f, indent=2)
    print(f"\n[SAVED] /tmp/exp1b_ub_and_lag.json in {out['total_wall_s']}s!", flush=True)


if __name__ == "__main__":
    main()
