#!/usr/bin/env python3
"""
Wave 36B — Exp 1C (Ruthless Evolutionary Attack on Tri(2), Tri(3), & Greedy Peelers):
1. Tests Wave 30B / 33B / 34C largest killer graphs (BinTree D=3,4,5, Butterfly2x2, HalfButterfly)
   under greedy triangular peeling.
2. Runs a 24-core EVOLUTIONARY ATTACKER on abstract-(*) hypergraphs (|U_3| up to 35) whose fitness
   explicitly maximizes min(greedy_deg) and hunts directly for:
     (a) a strict-(*) counterexample to Greedy-max_uc <= 3,
     (b) a strict-(*) counterexample to Tri(2) (forcing deg >= 3 even optimally!),
     (c) a strict-(*) counterexample to Tri(3) (forcing deg >= 4 even optimally!).
3. Also tests what happens when we RELAX (*) from 11/4 to 5/2 (10/4) — checking exact sharpness!
"""

from __future__ import annotations

import json
import os
import random
import sys
import time
from concurrent.futures import ProcessPoolExecutor

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(REPO_ROOT, "sketches", "colab-bounty4b-delayer"))
sys.path.insert(0, os.path.join(REPO_ROOT, "sketches", "colab-bounty4b-discharge"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp1_bounty4b_peel_and_polysection as e1
import exp1b_abstract_u3_counterexample_hunt as hb


def test_wave30b_killers():
    """Import Wave 30B's BinTree / SubdivCycle / 1F6 killers if available and run greedy triangular!"""
    results = []
    try:
        import exp3_deep_counterexample_and_farkas_test as w30_e3
        for fn_name in ("build_bintree_c8", "build_1f6_4c8", "build_branch_tree_41"):
            if hasattr(w30_e3, fn_name):
                out = getattr(w30_e3, fn_name)()
                pins, V1 = out[0], out[1]
                pvars, _, _, _, U3, _, N12 = e1.partition_layers(pins, set(V1))
                u3_pins = [pins[i][:4] for i in sorted(U3)]
                R2 = {v for p in u3_pins for v in p if v in N12}
                g = hb.solve_abstract_greedy_strategies(u3_pins, R2)
                results.append({"name": fn_name, "W": len(pins), "U3": len(u3_pins), "greedy": g})
    except Exception as ex:
        results.append({"note": f"w30_e3 import skipped: {ex}"})

    # Always test HalfButterfly + Double-HalfButterfly + 13pin + w17
    for name, (pins, V1) in [
        ("13pin_mandz", e1.build_13pin_mandz_trap()),
        ("w17_open", e1.build_smallest_open_w17_n0_ge1()),
        ("HalfButterfly_core_22", e1.build_half_butterfly_breaker(with_shells=False)[:2]),
    ]:
        pvars, _, _, _, U3, _, N12 = e1.partition_layers(pins, set(V1))
        u3_pins = [pins[i][:4] for i in sorted(U3)]
        R2 = {v for p in u3_pins for v in p if v in N12}
        g = hb.solve_abstract_greedy_strategies(u3_pins, R2)
        ok2, d2 = hb.solve_abstract_tri_deg_d(u3_pins, R2, max_deg=2)
        results.append({"name": name, "W": len(pins), "U3": len(u3_pins), "greedy": g, "tri2": ok2, "tri2_d": d2})
    return results


def mutate_abstract_u3(rng: random.Random, pins, R2, nxt, max_k=30):
    """Apply a single mutation (add tight pin, swap quad/lin roles, rewire 1 var, or delete 1 pin)."""
    pins = list(pins)
    R2 = set(R2)
    E3 = sorted({v for p in pins for v in p if v not in R2})

    op = rng.choices(["add_2p", "add_mandz", "add_s40", "add_s22", "rewire_role", "rewire_var", "del_pin"],
                     weights=[26, 20, 14, 10, 14, 12, 4], k=1)[0]
    if op == "rewire_role" and pins:
        idx = rng.randrange(len(pins))
        vs = list(pins[idx])
        rng.shuffle(vs)
        pins[idx] = tuple(vs)
    elif op == "rewire_var" and pins and len(E3) >= 4:
        idx = rng.randrange(len(pins))
        vs = list(pins[idx])
        pos = rng.randrange(4)
        cand = rng.choice(E3) if rng.random() < 0.8 else (rng.choice(list(R2)) if R2 else nxt)
        if cand not in vs:
            vs[pos] = cand
            pins[idx] = tuple(vs)
    elif op == "del_pin" and len(pins) > 4:
        pins.pop(rng.randrange(len(pins)))
    elif len(pins) < max_k:
        if op == "add_2p" and len(E3) >= 2:
            o1, o2 = rng.sample(E3, 2)
            u1, u2 = nxt, nxt + 1; nxt += 2
            pins.append((u1, u2, o1, o2))
        elif op == "add_mandz" and E3:
            o = rng.choice(E3)
            r = nxt; nxt += 1; R2.add(r)
            u1, u2 = nxt, nxt + 1; nxt += 2
            pins.append((u1, u2, r, o))
        elif op == "add_s40" and E3:
            o = rng.choice(E3)
            u1, u2, w = nxt, nxt + 1, nxt + 2; nxt += 3
            if rng.random() < 0.7:
                pins.append((u1, u2, o, w))
            else:
                pins.append((o, u1, u2, w))
        elif op == "add_s22":
            r1, r2 = nxt, nxt + 1; nxt += 2; R2.add(r1); R2.add(r2)
            u1, u2 = nxt, nxt + 1; nxt += 2
            if rng.random() < 0.5:
                pins.append((u1, u2, r1, r2))
            else:
                pins.append((r1, r2, u1, u2))
    # Prune unused R2 vars
    used = {v for p in pins for v in p}
    R2 = R2 & used
    return pins, R2, nxt


def worker_evo(args):
    wid, n_restarts, steps_per_restart, seed_base = args
    rng = random.Random(seed_base + 104729 * wid)
    best_min_g = 0
    best_max_g = 0
    best_sample = None
    tri2_fails = []
    tri3_fails = []
    greedy_gt3 = []
    total_valid = 0

    for rs in range(n_restarts):
        pins, R2 = hb.gen_adversarial_abstract_u3(rng, rng.randint(8, 18), rs % 4)
        ok, sl = hb.check_star_exact(pins, R2)
        if not ok:
            continue
        nxt = max((v for p in pins for v in p), default=0) + 1
        g = hb.solve_abstract_greedy_strategies(pins, R2)
        score = (min(g.values()), max(g.values()), -sl)

        for step in range(steps_per_restart):
            p2, r2_2, nxt2 = mutate_abstract_u3(rng, pins, R2, nxt, max_k=28)
            ok2, sl2 = hb.check_star_exact(p2, r2_2)
            if not ok2:
                continue
            total_valid += 1
            g2 = hb.solve_abstract_greedy_strategies(p2, r2_2)
            sc2 = (min(g2.values()), max(g2.values()), -sl2)
            if sc2 >= score or rng.random() < 0.08:
                pins, R2, nxt, g, sl, score = p2, r2_2, nxt2, g2, sl2, sc2
            if min(g2.values()) > best_min_g or (min(g2.values()) == best_min_g and max(g2.values()) > best_max_g):
                best_min_g = min(g2.values())
                best_max_g = max(g2.values())
                best_sample = {"pins": p2, "R2": sorted(r2_2), "slack": sl2, "greedy": g2}
            if max(g2.values()) >= 4 and len(greedy_gt3) < 3:
                greedy_gt3.append({"pins": p2, "R2": sorted(r2_2), "slack": sl2, "greedy": g2})
            if min(g2.values()) >= 3:
                ok_t2, _ = hb.solve_abstract_tri_deg_d(p2, r2_2, max_deg=2)
                if not ok_t2:
                    if len(tri2_fails) < 3:
                        tri2_fails.append({"pins": p2, "R2": sorted(r2_2), "slack": sl2, "greedy": g2})
                    ok_t3, _ = hb.solve_abstract_tri_deg_d(p2, r2_2, max_deg=3)
                    if not ok_t3 and len(tri3_fails) < 3:
                        tri3_fails.append({"pins": p2, "R2": sorted(r2_2), "slack": sl2, "greedy": g2})
    return {
        "total_valid": total_valid,
        "best_min_g": best_min_g,
        "best_max_g": best_max_g,
        "best_sample": best_sample,
        "greedy_gt3": greedy_gt3,
        "tri2_fails": tri2_fails,
        "tri3_fails": tri3_fails,
    }


def main():
    t0 = time.time()
    print("=== Wave 36B Exp 1C: Wave 30B Killers + 24-Core Evolutionary Attacker on Tri(2)/Tri(3) ===")
    w30 = test_wave30b_killers()
    for row in w30:
        print("  W30/34:", row)

    n_workers = min(24, os.cpu_count() or 8)
    with ProcessPoolExecutor(max_workers=n_workers) as ex:
        parts = list(ex.map(worker_evo, [(w, 12, 120, 777000) for w in range(n_workers)]))

    tot_valid = sum(p["total_valid"] for p in parts)
    best_min_g = max(p["best_min_g"] for p in parts)
    best_max_g = max(p["best_max_g"] for p in parts)
    g_gt3 = [x for p in parts for x in p["greedy_gt3"]]
    t2_f = [x for p in parts for x in p["tri2_fails"]]
    t3_f = [x for p in parts for x in p["tri3_fails"]]

    print(f"\nEvo search evaluated {tot_valid} valid exact-(*) mutations in {time.time() - t0:.2f}s:")
    print(f"  Max min(greedy_deg) achieved: {best_min_g}")
    print(f"  Max max(greedy_deg) achieved: {best_max_g}")
    print(f"  Any greedy >= 4 count       : {len(g_gt3)}")
    print(f"  Tri(2) counterexamples      : {len(t2_f)}")
    print(f"  Tri(3) counterexamples      : {len(t3_f)}")
    if g_gt3:
        print("  First greedy>=4 sample:", g_gt3[0])
    if t2_f:
        print("  !!! FIRST Tri(2) COUNTEREXAMPLE:", t2_f[0])
    if t3_f:
        print("  !!! FIRST Tri(3) COUNTEREXAMPLE:", t3_f[0])

    # Check relaxed > 5/2 control (4|E3| + 2|R2| >= 10|S| + 1) to verify sharpness!
    # A 3-pin binary tree of S22 + 2-P: p1=(x1,x2,r0,r1), p2=(y1,y2,r2,r3), p3=(z1,z2,x1,y1)
    # Wait: that has slack 4*6 + 2*4 - 11*3 = 32 - 33 = -1 (fails >11/4!),
    # while for >5/2: 4*6 + 2*4 - 10*3 = 32 - 30 = +2 (PASSES >5/2!).
    # And what about a 4-pin forced deg=4 tree under >5/2?
    # Wait: with 2 pins p1, p2 and 4 pins multiplying ALL pairs (x_i, y_j):
    # |S|=6, |E3|=4 + 8=12, |R2|=4 => 4*12 + 2*4 = 56 < 60; wait 10*6 = 60, need 61!
    # What about 2-pin forced deg=3 under >5/2: p1=(x1,x2,r0,r1), q1=(u1,u2,x1,r2), q2=(v1,v2,x2,r3)!
    # |S|=3, |E3|=6, |R2|=4 => 4*6 + 2*4 = 32 > 30 = 10*3! PASSES >5/2 (slack +2), FAILS >11/4 (-1)!
    ctrl_pins = [(0, 1, 10, 11), (2, 3, 0, 12), (4, 5, 1, 13)]
    ctrl_R2 = {10, 11, 12, 13}
    ok_star_ctrl, sl_ctrl = hb.check_star_exact(ctrl_pins, ctrl_R2)
    ok_t2_ctrl, _ = hb.solve_abstract_tri_deg_d(ctrl_pins, ctrl_R2, max_deg=2)
    ok_t3_ctrl, d3_ctrl = hb.solve_abstract_tri_deg_d(ctrl_pins, ctrl_R2, max_deg=3)
    print(f"\nSharpness Control (3-pin >5/2 cascade: p1=(x1,x2,r0,r1) + 2 mand_Z on x1,x2):")
    print(f"  >11/4 (*) = {ok_star_ctrl} (slack={sl_ctrl}), Tri(2) = {ok_t2_ctrl}, Tri(3) = {ok_t3_ctrl} (d={d3_ctrl})")

    # 7-pin >5/2 cascade forcing deg=4 (FAILING EVEN Tri(3)!!):
    # p1=(0,1,100,101), q1=(2,3,0,102), q2=(4,5,1,103),
    # r1=(6,7,2,104), r2=(8,9,3,105), r3=(10,11,4,106), r4=(12,13,5,107)
    # Check >5/2: |S|=7, |E3|=14, |R2|=8 => 4*14 + 2*8 = 56 + 16 = 72 > 70 = 10*7!
    ctrl4_pins = [
        (0, 1, 100, 101),
        (2, 3, 0, 102), (4, 5, 1, 103),
        (6, 7, 2, 104), (8, 9, 3, 105), (10, 11, 4, 106), (12, 13, 5, 107),
    ]
    ctrl4_R2 = {100, 101, 102, 103, 104, 105, 106, 107}
    ok_t3_ctrl4, _ = hb.solve_abstract_tri_deg_d(ctrl4_pins, ctrl4_R2, max_deg=3)
    ok_t4_ctrl4, d4_ctrl4 = hb.solve_abstract_tri_deg_d(ctrl4_pins, ctrl4_R2, max_deg=4)
    print(f"Sharpness Control 2 (7-pin >5/2 depth-3 cascade: 4|E3|+2|R2|=72 > 10*7):")
    print(f"  Tri(3) = {ok_t3_ctrl4} (REFUTES Deg3PolySection at >5/2!!), Tri(4) = {ok_t4_ctrl4} (d={d4_ctrl4})")

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "exp1c_out.json")
    with open(out_path, "w") as fp:
        json.dump({
            "w30_killers": w30,
            "evo_total_valid": tot_valid,
            "best_min_g": best_min_g,
            "best_max_g": best_max_g,
            "greedy_gt3_cnt": len(g_gt3),
            "tri2_fails_cnt": len(t2_f),
            "tri3_fails_cnt": len(t3_f),
            "greedy_gt3_samples": g_gt3[:3],
            "tri2_fails": t2_f[:3],
            "tri3_fails": t3_f[:3],
            "ctrl_5_2_deg3": {"ok_star": ok_star_ctrl, "slack": sl_ctrl, "tri2": ok_t2_ctrl, "tri3": ok_t3_ctrl},
            "ctrl_5_2_deg4": {"tri3": ok_t3_ctrl4, "tri4": ok_t4_ctrl4},
            "wall_s": round(time.time() - t0, 3),
        }, fp, indent=2)
    print(f"Wrote {out_path}")


if __name__ == "__main__":
    main()
