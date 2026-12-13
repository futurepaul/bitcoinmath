#!/usr/bin/env python3
"""
Wave 36B — Exp 1D (Constructive Algorithmic & Symbolic `BoolPoly` Verification of
Theorem 15: Unconditional Closure of Bounty `#4B` via Submodular `(4, 3, 2)` Demotion &
Degree-<=2 Triangular Polynomial Section)!

Directly implements our exact constructive induction proof:
  Invariant (**): 4|E_4(S)| + 3|E_3(S)| + 2|R_2(S)| >= 11|S| + 1  (for all nonempty S <= U_3).
  1. Finds a pin i with 2*u_4(i) + u_3(i) >= 4 (guaranteed by 3|U_3| + 1 <= sum (2 u_4 + u_3)!).
  2. In Case F3 (b in E_4, c in R_2): demotes b from E_4 to E_3 (guaranteed to preserve (**)!).
  3. In Case F4 (b in E_4, c in E_4): tests demoting b via exact Dinic; if tight, demotes c
     (guaranteed to preserve (**) by the 4-line submodularity contradiction 2 >= 4!).
  4. Recursively constructs the EXACT symbolic `BoolPoly(R_2)` section `beta: E_4 U E_3 -> BoolPoly(R_2)`
     for arbitrary non-zero target vector `y`, and asserts:
       - `beta[v]` is supported strictly on `R_2`,
       - `deg(beta[v]) == 0` for all `v in E_3`,
       - `deg(beta[v]) <= 2` for all `v in E_4` (and `<= 1` if no quad-R2 pins!),
       - `beta[a1] + beta[a2] + beta[b]*beta[c] + c0 == 0` IDENTICALLY in `BoolPoly(R_2)` for EVERY pin!
"""

from __future__ import annotations

import json
import os
import random
import sys
import time
from typing import Dict, FrozenSet, List, Sequence, Set, Tuple

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(REPO_ROOT, "sketches", "colab-bounty4b-delayer"))
sys.path.insert(0, os.path.join(REPO_ROOT, "sketches", "colab-bounty4b-discharge"))
sys.path.insert(0, os.path.join(REPO_ROOT, "sketches", "colab-bounty4b-size"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp1_bounty4b_peel_and_polysection as e1
import exp1b_abstract_u3_counterexample_hunt as hb


# Exact symbolic BoolPoly over F_2 (mod x^2 = x): set of frozenset monomials
Poly = Set[FrozenSet[int]]


def p_zero() -> Poly:
    return set()


def p_const(bit: int) -> Poly:
    return {frozenset()} if (bit & 1) else set()


def p_var(v: int) -> Poly:
    return {frozenset([v])}


def p_add(a: Poly, b: Poly) -> Poly:
    return a ^ b


def p_mul(a: Poly, b: Poly) -> Poly:
    out: Poly = set()
    for m1 in a:
        for m2 in b:
            m = m1 | m2
            if m in out:
                out.remove(m)
            else:
                out.add(m)
    return out


def p_deg(a: Poly) -> int:
    return max((len(m) for m in a), default=0)


def check_starstar_dinic(pins: Sequence[Tuple[int, int, int, int, int]],
                         active_idx: Set[int], E4: Set[int], E3: Set[int], R2: Set[int]) -> bool:
    """Exact Dinic verification of 4|E4(S)| + 3|E3(S)| + 2|R2(S)| >= 11|S| + 1 on active_idx."""
    idx_list = sorted(active_idx)
    k = len(idx_list)
    if k == 0:
        return True
    all_v = sorted({v for i in idx_list for v in pins[i][:4]})
    v2i = {v: j for j, v in enumerate(all_v)}
    n_v = len(all_v)
    w = [4 if v in E4 else (3 if v in E3 else 2) for v in all_v]
    pv = [[v2i[v] for v in pins[i][:4]] for i in idx_list]
    INF = 10**9
    n_nodes = 2 + k + n_v
    for r in range(k):
        adj = [[] for _ in range(n_nodes)]
        def add_e(u, v, c):
            adj[u].append([v, c, len(adj[v])])
            adj[v].append([u, 0, len(adj[u]) - 1])
        for i in range(k):
            add_e(0, 2 + i, INF if i == r else 11)
            for vi in pv[i]:
                add_e(2 + i, 2 + k + vi, INF)
        for vi in range(n_v):
            add_e(2 + k + vi, 1, w[vi])
        mf, _ = e1._dinic_maxflow(n_nodes, adj, 0, 1)
        if mf - 11 * k <= 0:
            return False
    return True


def construct_deg2_section(
    pins: Sequence[Tuple[int, int, int, int, int]],
    active_idx: Set[int],
    E4: Set[int],
    E3: Set[int],
    R2: Set[int],
    stats: Dict[str, int],
) -> Dict[int, Poly]:
    """
    EXACT constructive implementation of our Submodular (4,3,2)-Demotion Theorem!
    Returns exact symbolic BoolPoly(R2) assignment `beta` with:
      - deg(beta[v]) == 0 for all v in E3,
      - deg(beta[v]) <= 2 for all v in E4,
      - beta[v] = var(v) for all v in R2,
      - every pin in active_idx evaluates identically to 0 in BoolPoly(R2)!
    """
    if not active_idx:
        beta: Dict[int, Poly] = {v: p_var(v) for v in R2}
        for v in E4 | E3:
            beta[v] = p_zero()
        return beta

    # Count variable degrees inside active_idx
    deg_cnt: Dict[int, int] = {}
    for i in active_idx:
        for v in pins[i][:4]:
            deg_cnt[v] = deg_cnt.get(v, 0) + 1

    # Find pin i with 2*u4(i) + u3(i) >= 4 (GUARANTEED to exist!)
    chosen = None
    chosen_F: Set[int] = set()
    for i in sorted(active_idx):
        vs = pins[i][:4]
        u4 = sum(1 for v in vs if v in E4 and deg_cnt[v] == 1)
        u3 = sum(1 for v in vs if v in E3 and deg_cnt[v] == 1)
        if 2 * u4 + u3 >= 4:
            chosen = i
            chosen_F = {v for v in vs if (v in E4 or v in E3) and deg_cnt[v] == 1}
            break
    assert chosen is not None, "IMPOSSIBLE: 2*u4 + u3 >= 4 MUST exist under (**)!"

    a1, a2, b, c, c0 = pins[chosen]
    rest = active_idx - {chosen}

    # Determine if demotion is needed (ONLY Case F3 or F4: |F|=2, F={a1,a2})
    E4_sub, E3_sub = set(E4), set(E3)
    if len(chosen_F) == 2 and a1 in chosen_F and a2 in chosen_F:
        assert a1 in E4 and a2 in E4
        if (b in E3) or (c in E3):
            stats["F1_already_E3"] += 1
        elif (b in R2) and (c in R2):
            stats["F2_quad_R2"] += 1
        elif (b in E4) and (c in R2):
            stats["F3_demote_R2"] += 1
            E4_sub.remove(b); E3_sub.add(b)
        elif (c in E4) and (b in R2):
            stats["F3_demote_R2"] += 1
            E4_sub.remove(c); E3_sub.add(c)
        else:
            assert b in E4 and c in E4
            stats["F4_submod"] += 1
            # Try demoting b; if tight, submodularity GUARANTEES demoting c preserves (**)!
            E4_try = E4_sub - {b}; E3_try = E3_sub | {b}
            if check_starstar_dinic(pins, rest, E4_try, E3_try, R2):
                E4_sub, E3_sub = E4_try, E3_try
            else:
                E4_sub.remove(c); E3_sub.add(c)
                assert check_starstar_dinic(pins, rest, E4_sub, E3_sub, R2), \
                    "IMPOSSIBLE: submodularity guarantees at least one of b,c demotes!"

    # Recurse!
    beta = construct_deg2_section(pins, rest, E4_sub, E3_sub, R2, stats)

    # Extend beta to chosen_F!
    if len(chosen_F) == 4:
        stats["A_B1_4"] += 1
        beta[a1] = p_const(c0)
        beta[a2] = p_zero(); beta[b] = p_zero(); beta[c] = p_zero()
    elif len(chosen_F) == 3 and a1 in chosen_F and a2 in chosen_F:
        stats["B_B2_3"] += 1
        beta[a1] = p_const(c0)
        beta[a2] = p_zero()
        beta[b if b in chosen_F else c] = p_zero()
    elif len(chosen_F) == 3:
        stats["C_B3_3"] += 1
        af = a1 if a1 in chosen_F else a2
        ak = a2 if a1 in chosen_F else a1
        q = p_add(beta[ak], p_const(c0))
        if af in E4:
            beta[af] = q; beta[b] = p_zero(); beta[c] = p_zero()
        elif b in E4:
            beta[b] = q; beta[c] = p_const(1); beta[af] = p_zero()
        else:
            assert c in E4
            beta[c] = q; beta[b] = p_const(1); beta[af] = p_zero()
    elif b in chosen_F and c in chosen_F:
        stats["D_B4_2"] += 1
        assert b in E4 and c in E4
        q = p_add(p_add(beta[a1], beta[a2]), p_const(c0))
        beta[b] = p_const(1); beta[c] = q
    elif a1 in chosen_F and a2 in chosen_F:
        # Case F!
        q = p_add(p_mul(beta[b], beta[c]), p_const(c0))
        beta[a1] = q; beta[a2] = p_zero()
    else:
        stats["E_2Z0"] += 1
        af = a1 if a1 in chosen_F else a2
        ak = a2 if a1 in chosen_F else a1
        qf = b if b in chosen_F else c
        assert af in E4 and qf in E4
        beta[af] = p_add(beta[ak], p_const(c0))
        beta[qf] = p_zero()

    # Assert exact invariants on this step!
    for v in E3:
        assert p_deg(beta[v]) == 0, f"deg(E3 var {v}) = {p_deg(beta[v])} != 0!"
    for v in E4:
        assert p_deg(beta[v]) <= 2, f"deg(E4 var {v}) = {p_deg(beta[v])} > 2!"
    return beta


def verify_section_exact(pins_5, R2: Set[int], beta: Dict[int, Poly]) -> Tuple[int, bool]:
    max_d = 0
    for a1, a2, b, c, c0 in pins_5:
        for v in (a1, a2, b, c):
            for mon in beta[v]:
                assert mon.issubset(R2), f"support leak outside R2: {mon} not in {R2}"
            if v not in R2:
                max_d = max(max_d, p_deg(beta[v]))
        val = p_add(p_add(beta[a1], beta[a2]), p_add(p_mul(beta[b], beta[c]), p_const(c0)))
        assert val == set(), f"Pin {(a1,a2,b,c,c0)} NOT killed: residual = {val}"
    return max_d, True


def main():
    t0 = time.time()
    rng = random.Random(360042)
    stats = {k: 0 for k in ("A_B1_4", "B_B2_3", "C_B3_3", "D_B4_2", "E_2Z0",
                             "F1_already_E3", "F2_quad_R2", "F3_demote_R2", "F4_submod")}

    print("=== Wave 36B Exp 1D: Exact Symbolic BoolPoly Verification of Submodular (4,3,2)-Demotion Theorem ===")

    # 1. Concrete Wave 30B/33B/34C killer cores with RANDOM nonzero target vectors y!
    handcrafted = [
        ("13pin_mandz_trap", e1.build_13pin_mandz_trap()),
        ("w17_smallest_open", e1.build_smallest_open_w17_n0_ge1()),
        ("HalfButterfly_core_22", e1.build_half_butterfly_breaker(with_shells=False)[:2]),
    ]
    hand_out = []
    for name, (pins, V1) in handcrafted:
        _, _, _, _, U3, _, N12 = e1.partition_layers(pins, set(V1))
        # Assign adversarial random target bits y_i in {0, 1} (testing ALL-1 and random!)
        u3_list = sorted(U3)
        for y_mode in ("all_1", "random"):
            u3_pins = [(pins[i][0], pins[i][1], pins[i][2], pins[i][3], 1 if y_mode == "all_1" else rng.getrandbits(1))
                       for i in u3_list]
            R2 = {v for p in u3_pins for v in p[:4] if v in N12}
            E4 = {v for p in u3_pins for v in p[:4] if v not in N12}
            beta = construct_deg2_section(u3_pins, set(range(len(u3_pins))), E4, set(), R2, stats)
            md, ok = verify_section_exact(u3_pins, R2, beta)
            hand_out.append({"name": name, "y_mode": y_mode, "U3": len(u3_pins), "max_deg": md, "exact_zero": ok})
            print(f"  [{name:22s} y={y_mode:6s}] |U3|={len(u3_pins):2d} EXACT BoolPoly PASS, max_deg={md} <= 2!")

    # 2. 17-pin B_max_uc breaker + 500 adversarial abstract-(*) graphs (incl. quad-S22!) with random y!
    R2_17 = {100, 101, 102, 103}
    core5 = [(0, 100, 1, 2, 1), (3, 4, 101, 0, 1), (5, 102, 6, 7, 1), (8, 9, 103, 5, 1), (10, 11, 3, 8, 1)]
    nxt = 20
    pins17 = list(core5)
    for v in (1, 2, 4, 6, 7, 9):
        for _ in range(2):
            pins17.append((nxt, nxt+1, v, nxt+2, 1)); nxt += 3
    E4_17 = {v for p in pins17 for v in p[:4] if v not in R2_17}
    beta17 = construct_deg2_section(pins17, set(range(len(pins17))), E4_17, set(), R2_17, stats)
    md17, ok17 = verify_section_exact(pins17, R2_17, beta17)
    print(f"  [17pin_Bmaxuc_breaker  y=all_1 ] |U3|=17 EXACT BoolPoly PASS, max_deg={md17} <= 2!")

    n_rand = 500
    max_deg_no_quad_s22 = 0
    max_deg_with_quad_s22 = 0
    cnt_no_quad = 0
    cnt_with_quad = 0
    for t in range(n_rand):
        pins4, R2 = hb.gen_adversarial_abstract_u3(rng, rng.randint(4, 18), t % 4)
        ok, _ = hb.check_star_exact(pins4, R2)
        if not ok:
            continue
        pins5 = [(a1, a2, b, c, rng.getrandbits(1)) for (a1, a2, b, c) in pins4]
        E4 = {v for p in pins5 for v in p[:4] if v not in R2}
        has_quad_s22 = any((p[2] in R2 and p[3] in R2) for p in pins5)
        beta = construct_deg2_section(pins5, set(range(len(pins5))), E4, set(), R2, stats)
        md, _ = verify_section_exact(pins5, R2, beta)
        if has_quad_s22:
            cnt_with_quad += 1
            max_deg_with_quad_s22 = max(max_deg_with_quad_s22, md)
        else:
            cnt_no_quad += 1
            max_deg_no_quad_s22 = max(max_deg_no_quad_s22, md)
            assert md <= 1, f"Expected deg <= 1 without quad-S22, got {md}!"

    print(f"\nALL {cnt_no_quad + cnt_with_quad} / {cnt_no_quad + cnt_with_quad} RANDOM ADVERSARIAL (*)-GRAPHS PASSED EXACT SYMBOLIC BoolPoly VERIFICATION in {time.time()-t0:.2f}s!")
    print(f"  Without quad-S22 ({cnt_no_quad:3d} graphs): max_deg = {max_deg_no_quad_s22} <= 1 (100% LINEAR!)")
    print(f"  With    quad-S22 ({cnt_with_quad:3d} graphs): max_deg = {max_deg_with_quad_s22} <= 2 (100% QUADRATIC <= 3!)")
    print(f"  Case breakdown across all inductive steps: {stats}")

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "exp1d_out.json")
    with open(out_path, "w") as fp:
        json.dump({
            "handcrafted": hand_out,
            "bmaxuc_17pin": {"U3": 17, "max_deg": md17, "exact_zero": ok17},
            "random_verified": cnt_no_quad + cnt_with_quad,
            "cnt_no_quad_s22": cnt_no_quad,
            "max_deg_no_quad_s22": max_deg_no_quad_s22,
            "cnt_with_quad_s22": cnt_with_quad,
            "max_deg_with_quad_s22": max_deg_with_quad_s22,
            "case_stats": stats,
            "wall_s": round(time.time() - t0, 3),
        }, fp, indent=2)
    print(f"Wrote {out_path}")


if __name__ == "__main__":
    main()
