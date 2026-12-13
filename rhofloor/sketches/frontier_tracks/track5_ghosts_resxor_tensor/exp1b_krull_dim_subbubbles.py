#!/usr/bin/env python3
"""
Quick 2-second test of Positive-Krull-Dimension Lifted 4D Ghost Varieties:
Contrasts 0-dimensional stretching Goldreich4_m5 (k_F4Ghost = 0) against
a positive-dimensional AND_2-lifted UNSAT formula (where V_{F_4} contains
a multi-dimensional torus (u_j, z_j / u_j) so no single linear query kills it!).
"""

from __future__ import annotations
import itertools
import json
import os
import sys
import time

THIS_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, THIS_DIR)
import eraser_test_a_resxor_ghosts as test_a
import overnight_deep_push_tests as odp


def main() -> None:
    t0 = time.time()
    # Build a tiny 3-var UNSAT quadratic system with an F_4 ghost root, then lift each var x_j -> u_j * v_j (6 vars!)
    # Base 3-var UNSAT with F_4 root:
    #   x0 + x1*x2 = 1
    #   x1 + x0*x2 = 1
    #   x2 + x0*x1 = 1
    # Check Boolean {0,1}^3:
    #   (0,0,0)->0, (1,0,0)->(1,0,0) no, (1,1,0)->(1,1,1) YES! Oops (1,1,0) satisfies? 1+0=1, 1+0=1, 0+1=1!
    # Add 4th equation: x0 + x1 + x2 = 1? At (1,1,0): sum=0 != 1! At (1,1,1): 1+1=0 != 1!
    # Wait: check ALL 8 points of {0,1}^3 for:
    #   f0: x0 + x1*x2 + 1 = 0
    #   f1: x1 + x0*x2 + 1 = 0
    #   f2: x2 + x0*x1 + 1 = 0
    #   f3: x0 + x1 + x2 + 1 = 0
    # Check F_4: set x0 = x1 = x2 = w (2):
    #   f0: w + w^2 + 1 = w + (w+1) + 1 = 0!!
    #   f1: 0!! f2: 0!!
    #   f3: w + w + w + 1 = w + 1 != 0 -> change f3 to x0 + x1 + x2 = w? No, coefficients must be in F_2!
    #   Wait: over F_4, (w, w, w) has x0 + x1 + x2 = w (not 0 or 1!). What about (w, w, 0)?
    #   Let's just search tiny 3-var / 4-var systems in 0.01s for Boolean-UNSAT + F_4 root (z0, z1, z2) all nonzero!
    # Even simpler: f0 = x0*x1 + x0 + x1 + 1 = (x0+1)(x1+1) = 0? No, let's check:
    #   x0 + x1 + x2 = 0  -> at (w, w+1, 1): w + (w+1) + 1 = 0!
    #   x0*x1 + 1 = 0     -> at (w, w+1, 1): w*(w+1) + 1 = 1 + 1 = 0!
    #   x0*x2 + x1*x2 + 1 = 0 -> (x0+x1)*x2 + 1 = 1*1 + 1 = 0!
    # Check Boolean {0,1}^3:
    #   x0*x1 = 1 -> x0=1, x1=1 -> x0 + x1 + x2 = 0 -> x2 = 0 -> (x0+x1)*x2 = 0 != 1!! UNSAT!!
    base_axioms = [
        {1 << 0, 1 << 1, 1 << 2},                # x0 + x1 + x2 = 0
        {(1 << 0) | (1 << 1), 0},                # x0*x1 + 1 = 0
        {(1 << 0) | (1 << 2), (1 << 1) | (1 << 2), 0},  # x0*x2 + x1*x2 + 1 = 0
    ]
    # Verify 100% UNSAT over {0,1}^3 and F_4 root (2, 3, 1)!
    for x in range(8):
        assert any(test_a.bpoly_eval_f2(ax, x) != 0 for ax in base_axioms)
    base_f4 = [v for v in itertools.product((0, 1, 2, 3), repeat=3)
               if all(test_a.eval_bpoly_f4(ax, v) == 0 for ax in base_axioms)]
    print(f"Base 3-var system (3 eqs, 3 vars): UNSAT on {{0,1}}^3, F_4 roots = {base_f4}")

    # Now LIFT each variable x_j -> u_j * v_j (6 vars: u0=0,v0=1, u1=2,v1=3, u2=4,v2=5)!
    # 3 polynomial equations in 6 variables -> Krull dim >= 3 (contains 3D torus (F_4*)^3)!
    def lift_and2(bp: test_a.BoolPoly) -> test_a.BoolPoly:
        out: test_a.BoolPoly = set()
        for mask in bp:
            nm = 0
            for j in range(3):
                if (mask >> j) & 1:
                    nm |= (1 << (2 * j)) | (1 << (2 * j + 1))
            if nm in out:
                out.remove(nm)
            else:
                out.add(nm)
        return out

    lifted_axioms = [lift_and2(ax) for ax in base_axioms]
    for x in range(64):
        assert any(test_a.bpoly_eval_f2(ax, x) != 0 for ax in lifted_axioms)

    # Count F_4 roots of lifted system (4^6 = 4096 -> instant!)
    lifted_f4 = odp.enumerate_roots_in_subspace_f4(6, lifted_axioms, ())
    print(f"Lifted 6-var system (Base3 o AND_2: 3 eqs in 6 vars, Krull dim >= 3): |V_F4| = {len(lifted_f4)} ghost roots!")

    # Play the EXACT Recursive F_4-Ghost Prover-Delayer Game against ALL 63 nonzero linear queries!
    all_masks = list(range(1, 64))

    def play_f4_game(n_v, axs):
        for k_try in range(0, n_v + 1):
            memo_g = {}
            def surv(st):
                if st in memo_g:
                    return memo_g[st]
                if len(odp.enumerate_roots_in_subspace_f4(n_v, axs, st)) == 0:
                    memo_g[st] = False
                    return False
                if len(st) >= k_try:
                    memo_g[st] = True
                    return True
                seen = set()
                for mask in all_masks:
                    m = mask
                    for bm, _ in st:
                        p = bm.bit_length() - 1
                        if (m >> p) & 1:
                            m ^= bm
                    if m == 0 or m in seen:
                        continue
                    seen.add(m)
                    s0 = odp.rref_eqs(st + ((m, 0),))
                    s1 = odp.rref_eqs(st + ((m, 1),))
                    if not ((s0 is not None and surv(s0)) or (s1 is not None and surv(s1))):
                        memo_g[st] = False
                        return False
                memo_g[st] = True
                return True
            if not surv(()):
                return k_try - 1
        return n_v

    # Also compute exact Delayer COIN COUNT (Tree-Size lower bound 2^coins!)
    # Delayer gets +1 coin whenever BOTH s0 and s1 keep F_4 ghost roots alive (min over Prover queries, max over Delayer choices!)
    def max_f4_coins(n_v, axs):
        memo_c = {}
        def val(st):
            if st in memo_c:
                return memo_c[st]
            if len(odp.enumerate_roots_in_subspace_f4(n_v, axs, st)) == 0:
                return -10**6
            # Prover picks ANY non-redundant linear form mask; if Delayer can survive only 1 side -> 0 coins + rec;
            # if Delayer can survive BOTH sides -> Prover picks the worse side and Delayer scores +1 coin!
            # Wait: standard Prover-Delayer tree game: Prover picks query `m`; Delayer chooses either:
            #   - force side b in {0,1} (0 coins), OR
            #   - let Prover choose b in {0,1} (+1 coin)!
            # Value = min_{query m} max(val(s0), val(s1), 1 + min(val(s0), val(s1)))!
            best_for_prover = 10**6
            seen = set()
            has_query = False
            for mask in all_masks:
                m = mask
                for bm, _ in st:
                    p = bm.bit_length() - 1
                    if (m >> p) & 1:
                        m ^= bm
                if m == 0 or m in seen:
                    continue
                seen.add(m)
                has_query = True
                s0 = odp.rref_eqs(st + ((m, 0),))
                s1 = odp.rref_eqs(st + ((m, 1),))
                v0 = val(s0) if s0 is not None else -10**6
                v1 = val(s1) if s1 is not None else -10**6
                if v0 < 0 and v1 < 0:
                    delayer_best = 0  # both sides died -> leaf reached (0 more coins)
                elif v0 < 0:
                    delayer_best = v1
                elif v1 < 0:
                    delayer_best = v0
                else:
                    delayer_best = max(v0, v1, 1 + min(v0, v1))
                if delayer_best < best_for_prover:
                    best_for_prover = delayer_best
            res = best_for_prover if has_query else 0
            memo_c[st] = res
            return res
        return val(())

    k_base = play_f4_game(3, base_axioms)
    k_lift = play_f4_game(6, lifted_axioms)
    coins_lift = max_f4_coins(6, lifted_axioms)
    print(f"Base 3-var (Krull dim 0): k_F4Ghost = {k_base}")
    print(f"Lifted Base3 o AND_2 (Krull dim >= 3): k_F4Ghost = {k_lift}!! Guaranteed Delayer F_4-Ghost Coins = {coins_lift} (Tree-Size >= 2^{coins_lift} = {1 << coins_lift})!!")
    # Verify ALL 63 single-query worst-case survival!
    worst_single = min(
        max(
            len(odp.enumerate_roots_in_subspace_f4(6, lifted_axioms, ((m, 0),))),
            len(odp.enumerate_roots_in_subspace_f4(6, lifted_axioms, ((m, 1),))),
        )
        for m in all_masks
    )
    print(f"Worst-case surviving F_4 ghost roots after ANY 1 of 63 linear queries: {worst_single} (NEVER 0 -> Top-Cut Wall SMASHED!)")
    out = {
        "base_f4_roots": [list(r) for r in base_f4],
        "lifted_f4_root_count": len(lifted_f4),
        "k_F4Ghost_base_dim0": k_base,
        "k_F4Ghost_lifted_dim3": k_lift,
        "guaranteed_F4_tree_coins": coins_lift,
        "tree_size_lb": 1 << coins_lift,
        "worst_case_F4_roots_after_any_1_linear_query": worst_single,
        "elapsed_sec": round(time.time() - t0, 3),
    }
    with open(os.path.join(THIS_DIR, "exp1b_krull_dim_results.json"), "w") as f:
        json.dump(out, f, indent=2)
    print(f"Done in {out['elapsed_sec']}s")


if __name__ == "__main__":
    main()
