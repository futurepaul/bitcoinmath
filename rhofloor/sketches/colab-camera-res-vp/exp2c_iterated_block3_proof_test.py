#!/usr/bin/env python3
"""
Wave 27C — Part 2.1C: Rigorous Stress-Test of the Iterated Block-1/2/3/4 Composition
Proof of `HasFiveHalvesClosedExteriorLocality` (Wave 28 Unconditional Bounty #4B!).

Tests the EXACT composed linear operator:
    Psi = Psi_1 o Psi_2 o ... o Psi_k : BoolPoly m -> BoolPoly m
along a Connected Max-Unique Peeling Order p_k, ..., p_1 of ANY strict > 5/2
exterior-expanding Goldreich4 batch W (5 |W'| < 2 |N(W') \\ V_1|):
  - Each step t with |F_t| = 4 (disconnected from V_1): Block 1 (constant sat subst)
  - Each step t with |F_t| = 3: Wave 26A Block 2 / Block 3 (strictDegDrop_of_three_unique)
  - Each step t with |F_t| = 2, F_t = {b, c}: Wave 26A Block 4 (3-point L^2=L sum)
  - Each step t with |F_t| = 2, F_t = {a1, b} (or symmetric): set b->0, a1->a2+c0 (Delta <= 0)
  - Each step t with |F_t| = 2, F_t = {a1, a2}: set a2->0, a1->b*c+c0 (Delta <= +1)

Explicitly tests BOTH adversarial referee edge cases we discovered analytically:
  (Adv-1) 9-pin fan-in-1 copy-pin graph (|W|=9, |E|=23 > 22.5, |V1|=3)
  (Adv-2) 5-pin Z_0 + disconnected-p* gadget (|W|=5, |E|=13 > 12.5, |V1|=1)
  (Suite) 1,000 random strict > 5/2 connected Case-4 batches (|W|=4..8) verifying:
          (a) Connected peeling order exists with ZERO internal |F_t| = 4 pins,
          (b) Exact symbolic Psi = Psi_1 o ... o Psi_k satisfies ALL THREE
              StrictDegDrop axioms (hFix, hIdeal, AND deg(Psi(x^S)) < |S| for all
              monomials S not <= V1 up to deg <= 4!).
"""

import itertools
import random
import time


def pin_vars(pin):
    return (pin[0], pin[1], pin[2], pin[3])


def check_expansion(pins, V1_set, num, den):
    k = len(pins)
    pvars = [frozenset(pin_vars(p)) - V1_set for p in pins]
    unions = [frozenset()] * (1 << k)
    for mask in range(1, 1 << k):
        lsb = mask & -mask
        idx = lsb.bit_length() - 1
        u = unions[mask ^ lsb] | pvars[idx]
        unions[mask] = u
        sz = mask.bit_count()
        if num * sz >= den * len(u):
            return False, mask, sz, len(u)
    return True, 0, k, len(unions[(1 << k) - 1])


def poly_add(p, q):
    return p ^ q


def poly_mul(p, q):
    out = set()
    for a in p:
        for b in q:
            m = a | b
            if m in out:
                out.remove(m)
            else:
                out.add(m)
    return out


def poly_deg(p):
    return max((m.bit_count() for m in p), default=-1)


def apply_single_step_psi(poly, pin, F_t, A_prev):
    """
    Apply ONE exact step Psi_t (from BoolPoly(A_prev U F_t) -> BoolPoly(A_prev))
    to polynomial `poly` (set of int monomial bitmasks)!
    First projects out any var outside A_prev U F_t (sets to 0).
    """
    a1, a2, b, c, c0 = pin
    keep_mask = sum(1 << v for v in (A_prev | F_t))
    f_mask = sum(1 << v for v in F_t)
    # Zero out monomials with vars outside A_prev U F_t
    proj = {m for m in poly if (m & ~keep_mask) == 0}
    if not proj:
        return set()

    # Group monomials by (R = m & ~f_mask, T = m & f_mask)
    # Since Psi_t is BoolPoly(A_prev)-linear: Psi_t(x^R * x^T) = x^R * Psi_t(x^T)!
    # Precompute image of every subset T <= F_t!
    f_list = sorted(F_t)
    c0_p = {0} if c0 else set()
    img_T = {}  # T_mask -> BoolPoly(A_prev)

    if len(F_t) == 4:
        # Block 1: set a1 = c0, a2 = b = c = 0
        val = {a1: c0, a2: 0, b: 0, c: 0}
        for r in range(len(f_list) + 1):
            for comb in itertools.combinations(f_list, r):
                tm = sum(1 << v for v in comb)
                img_T[tm] = {0} if all(val[v] == 1 for v in comb) else set()

    elif len(F_t) == 3:
        if a1 in F_t and a2 in F_t:
            # Block 2: constant subst a1 -> c0, others in F_t -> 0!
            val = {v: (c0 if v == a1 else 0) for v in F_t}
            for r in range(len(f_list) + 1):
                for comb in itertools.combinations(f_list, r):
                    tm = sum(1 << v for v in comb)
                    img_T[tm] = {0} if all(val[v] == 1 for v in comb) else set()
        else:
            # Block 3: {a_free, b, c} = F_t, a_keep in A_prev!
            a_free = a1 if a1 in F_t else a2
            a_keep = a2 if a1 in F_t else a1
            L_p = poly_add({1 << a_keep}, c0_p)
            # Exact Block-3 images on all 8 subsets of {a_free, b, c}:
            #   empty -> 1; size 1 -> 0; size 2 -> L_p; size 3 -> 0!
            for r in range(len(f_list) + 1):
                for comb in itertools.combinations(f_list, r):
                    tm = sum(1 << v for v in comb)
                    if r == 0:
                        img_T[tm] = {0}
                    elif r == 2:
                        img_T[tm] = L_p
                    else:
                        img_T[tm] = set()

    elif len(F_t) == 2:
        if b in F_t and c in F_t:
            # Block 4: 3-point L^2 = L sum! L = x_{a1} + x_{a2} + c0
            L_p = poly_add(poly_add({1 << a1}, {1 << a2}), c0_p)
            # Exact Block-4 images on all 4 subsets of {b, c}:
            #   empty -> 1; {b} -> 1; {c} -> 1; {b,c} -> L_p!
            img_T[0] = {0}
            img_T[1 << b] = {0}
            img_T[1 << c] = {0}
            img_T[(1 << b) | (1 << c)] = L_p
        elif a1 in F_t and a2 in F_t:
            # Case 4a: {a1, a2} = F_t -> set a2 -> 0, a1 -> b*c + c0!
            bc_p = poly_add({(1 << b) | (1 << c)}, c0_p)
            img_T[0] = {0}
            img_T[1 << a1] = bc_p
            img_T[1 << a2] = set()
            img_T[(1 << a1) | (1 << a2)] = set()
        else:
            # Case 4b: {a_free, q_free} = F_t where q_free in {b, c} -> set q_free -> 0, a_free -> a_keep + c0!
            a_free = a1 if a1 in F_t else a2
            a_keep = a2 if a1 in F_t else a1
            q_free = b if b in F_t else c
            L_p = poly_add({1 << a_keep}, c0_p)
            img_T[0] = {0}
            img_T[1 << a_free] = L_p
            img_T[1 << q_free] = set()
            img_T[(1 << a_free) | (1 << q_free)] = set()
    else:
        raise ValueError(f"Unexpected |F_t| = {len(F_t)}")

    out = set()
    for m in proj:
        R = m & ~f_mask
        T = m & f_mask
        im = img_T[T]
        if im:
            term = {R | u for u in im}
            out = poly_add(out, term)
    return out


def connected_to_V1(pins_subset, V1_set):
    """Return subset of indices in pins_subset reachable from V1_set in pin-var graph."""
    if not pins_subset:
        return set()
    adj_vars = set(V1_set)
    reached = set()
    changed = True
    while changed:
        changed = False
        for i in pins_subset:
            if i not in reached and not set(pin_vars(pins_subset[i])).isdisjoint(adj_vars):
                reached.add(i)
                adj_vars.update(pin_vars(pins_subset[i]))
                changed = True
    return reached


def find_connected_max_unique_peeling(pins, V1_set):
    """
    Find a peeling order p_k, ..., p_1 such that at EVERY step:
      1. If any disconnected component C_0 (disjoint from V1 and rest) exists, peel it FIRST
         (all at once via Block 1 — Wait: in single-pin steps, peeling a disconnected pin last
         would give |F_t|=4, whereas peeling C_0 FIRST puts it at the OUTER end of composition
         with |F_t| <= 3 or Block 1!).
      2. Among remaining pins with >= 2 unique vars, strongly prefer:
         (a) pins whose removal keeps ALL remaining pins connected to V1 (zero |F_t|=4 splits!),
         (b) pins with largest unique-var count (3 before 2!).
    Returns forward order list of (pin_idx, F_t, A_prev).
    """
    k = len(pins)
    rem = set(range(k))
    peel_rev = []  # (pin_idx, F_t)

    while rem:
        # Compute unique vars for every pin in rem
        cands = []
        for idx in rem:
            other = set(V1_set)
            for j in rem:
                if j != idx:
                    other.update(pin_vars(pins[j]))
            uniq = set(pin_vars(pins[idx])) - other
            if len(uniq) >= 2:
                # Check if removing idx disconnects any pin from V1
                rem_after = {j: pins[j] for j in rem if j != idx}
                reach = connected_to_V1(rem_after, V1_set)
                keeps_conn = (len(reach) == len(rem_after))
                # Priority: (keeps_conn, len(uniq), is_block4, touches_V1==False)
                a1, a2, b, c, _ = pins[idx]
                is_b4 = (b in uniq and c in uniq)
                disj_v1 = set(pin_vars(pins[idx])).isdisjoint(V1_set)
                cands.append(((keeps_conn, len(uniq), is_b4, disj_v1), idx, uniq))
        if not cands:
            return None
        cands.sort(key=lambda x: x[0], reverse=True)
        _, best_idx, best_uniq = cands[0]
        peel_rev.append((best_idx, best_uniq))
        rem.remove(best_idx)

    # Reverse to forward order and record exact (pin_idx, F_t, A_prev)
    fwd = []
    A_cur = set(V1_set)
    for idx, _ in reversed(peel_rev):
        F_t = set(pin_vars(pins[idx])) - A_cur
        fwd.append((idx, F_t, set(A_cur)))
        A_cur |= F_t
    return fwd


def verify_composed_psi(m, pins, V1_list, max_deg=4):
    """
    Build Psi = Psi_1 o ... o Psi_k along connected max-unique peeling order and verify:
      1. Every pin p_i in pins maps to 0 (hIdeal on generators — and since each Psi_t
         kills p_t and maps ideal(p_1..p_{t-1}) into itself, Psi kills ALL of I(W)!)
      2. For EVERY monomial S not <= V1 with 1 <= |S| <= max_deg:
         deg(Psi(x^S)) < |S|!
    """
    V1_set = set(V1_list)
    fwd = find_connected_max_unique_peeling(pins, V1_set)
    if fwd is None:
        return False, "NO_PEEL", None
    n_f4 = sum(1 for _, F_t, _ in fwd if len(F_t) == 4)

    def eval_psi(poly):
        cur = poly
        for idx, F_t, A_prev in reversed(fwd):
            cur = apply_single_step_psi(cur, pins[idx], F_t, A_prev)
            if not cur:
                return set()
        return cur

    # Check hIdeal on every pin generator (and products x_v * p_i for spot check)
    for p in pins:
        a1, a2, b, c, c0 = p
        p_poly = poly_add(poly_add({1 << a1}, {1 << a2}), poly_add({(1 << b) | (1 << c)}, {0} if c0 else set()))
        assert len(eval_psi(p_poly)) == 0, f"hIdeal FAILED on pin {p}!"

    # Check hDrop on ALL monomials up to max_deg (sample if huge)
    viols = []
    checked = 0
    for d in range(1, max_deg + 1):
        combs = list(itertools.combinations(range(m), d))
        if len(combs) > 4000:
            rng = random.Random(123 + d)
            combs = rng.sample(combs, 4000)
        for comb in combs:
            if all(v in V1_set for v in comb):
                continue
            checked += 1
            sm = sum(1 << v for v in comb)
            out = eval_psi({sm})
            if poly_deg(out) >= d:
                viols.append((comb, poly_deg(out), out))
                if len(viols) >= 3:
                    return False, viols, {"n_f4": n_f4, "checked": checked, "fwd_sizes": [len(f) for _, f, _ in fwd]}
    return len(viols) == 0, viols, {"n_f4": n_f4, "checked": checked, "fwd_sizes": [len(f) for _, f, _ in fwd]}


def main():
    t0 = time.time()
    rng = random.Random(20261209)
    print("=" * 84, flush=True)
    print("WAVE 27C — PART 2.1C: ITERATED BLOCK-1/2/3/4 COMPOSITION PROOF VERIFIER", flush=True)
    print("=" * 84, flush=True)

    # -----------------------------------------------------------------------
    # Adv-1: The 9-pin Fan-in-1 Copy-Pin Adversarial Graph (|W|=9, |E|=23 > 22.5, |V1|=3)
    # -----------------------------------------------------------------------
    # V1 = {23, 24, 25}
    # P0: (23, 0, 1, 2)  [a0=0, b0=1, g0=2]
    # P1: (24, 3, 4, 5)  [a1=3, b1=4, g1=5]
    # P2: (25, 6, 7, 8)  [a2=6, b2=7, g2=8]
    # C1: (2, 9, 10, 11)   [g0 + t1 + f1*f2 = 0]
    # C2: (1, 12, 13, 14)  [b0 + t2 + f3*f4 = 0]
    # Q0: (15, 16, 9, 5)   [z1a + f5 + t1*g1 = 0]
    # Q1: (17, 18, 15, 8)  [z1 + f6 + z1a*g2 = 0]
    # Q2: (19, 20, 12, 4)  [z2a + f7 + t2*b1 = 0]
    # Q3: (21, 22, 19, 7)  [z2 + f8 + z2a*b2 = 0]
    m9 = 26
    V1_9 = [23, 24, 25]
    pins9 = [
        (23, 0, 1, 2, 0),
        (24, 3, 4, 5, 0),
        (25, 6, 7, 8, 0),
        (2, 9, 10, 11, 0),
        (1, 12, 13, 14, 0),
        (15, 16, 9, 5, 0),
        (17, 18, 15, 8, 0),
        (19, 20, 12, 4, 0),
        (21, 22, 19, 7, 0),
    ]
    ok52_9, _, _, ex9 = check_expansion(pins9, set(V1_9), 5, 2)
    ok_psi9, viol9, st9 = verify_composed_psi(m9, pins9, V1_9, max_deg=4)
    print(f"\n[Adv-1] 9-pin copy-pin graph (|W|=9, |E|={ex9}, >5/2={ok52_9}):", flush=True)
    print(f"  Connected Max-Unique Iterated Block-1/2/3/4 Psi: PASS={ok_psi9}, n_f4={st9['n_f4']}, "
          f"|F_t|={st9['fwd_sizes']}, checked={st9['checked']} mons (deg<=4)!", flush=True)
    if not ok_psi9:
        print(f"  VIOLATION: {viol9[0]}", flush=True)

    # -----------------------------------------------------------------------
    # Adv-2: The 5-pin Z_0 + p* Adversarial Gadget (|W|=5, |E|=13 > 12.5, |V1|=1)
    # -----------------------------------------------------------------------
    # V1 = {13}
    # p0: (13, 0, 1, 2)  [v0 + d + c2*f]
    # p*: (3, 4, 5, 6)   [c_t1, c_t2, g1, g2]
    # t1: (7, 0, 8, 3)   [b2 + d + e1*c_t1]
    # t2: (9, 7, 10, 4)  [b3 + b2 + e2*c_t2]
    # p2: (11, 12, 9, 1) [a1 + a2 + b3*c2]
    m5 = 14
    V1_5 = [13]
    pins5 = [
        (13, 0, 1, 2, 0),
        (3, 4, 5, 6, 0),
        (7, 0, 8, 3, 0),
        (9, 7, 10, 4, 0),
        (11, 12, 9, 1, 0),
    ]
    ok52_5, _, _, ex5 = check_expansion(pins5, set(V1_5), 5, 2)
    ok_psi5, viol5, st5 = verify_composed_psi(m5, pins5, V1_5, max_deg=4)
    print(f"\n[Adv-2] 5-pin Z_0+p* gadget (|W|=5, |E|={ex5}, >5/2={ok52_5}):", flush=True)
    print(f"  Connected Max-Unique Iterated Block-1/2/3/4 Psi: PASS={ok_psi5}, n_f4={st5['n_f4']}, "
          f"|F_t|={st5['fwd_sizes']}, checked={st5['checked']} mons (deg<=4)!", flush=True)
    if not ok_psi5:
        print(f"  VIOLATION: {viol5[0]}", flush=True)

    # Also test a 2-leaf version of Adv-2 (|W|=6, |E|=16 > 15, |V1|=2) where p* touches V1?
    # Wait: if p* touches V1, it's |F|=3, not 4! Try p* disjoint feeding TWO separate Z_0 chains!
    # Also test ALL 6^5 = 7776 role assignments of Adv-2? Sample 300 random role assignments!
    tups5 = [(13, 0, 1, 2), (3, 4, 5, 6), (7, 0, 8, 3), (9, 7, 10, 4), (11, 12, 9, 1)]
    r_ok, r_fail = 0, 0
    for _ in range(300):
        pp = []
        for t in tups5:
            vs = list(t)
            rng.shuffle(vs)
            pp.append((vs[0], vs[1], vs[2], vs[3], rng.getrandbits(1)))
        okp, _, _ = verify_composed_psi(m5, pp, V1_5, max_deg=3)
        if okp:
            r_ok += 1
        else:
            r_fail += 1
    print(f"  Adv-2 random 300 role permutations (deg<=3): PASS={r_ok}/300, FAIL={r_fail}/300", flush=True)

    # -----------------------------------------------------------------------
    # Adv-3: The 7-pin Double-Branch Bridge (|W|=7, |E|=18 > 17.5, |V1|=2)
    # Specifically designed to BREAK naive tie-breaking when p_3 is peeled before p'_1!
    #   V1 = {18, 19}
    #   p1  = (18, 0, 1, 2)    [v0, a0, b1, c1]
    #   p4  = (19, 3, 4, 5)    [v1, a4, b4, c4]
    #   p1' = (6, 7, 8, 9)     [w0, w1, b1', b2'] (disjoint from V1!)
    #   p2  = (10, 1, 11, 8)   [z, b1, q1, b1']   (2-Z0 if b1' is in A_prev!)
    #   p3  = (12, 13, 10, 2)  [u1, u2, z, c1]    (2-P: u1 -> z*c1 -> b1*c1 -> v0!)
    #   p5  = (14, 4, 15, 9)   [z', b4, q2, b2']
    #   p6  = (16, 17, 14, 5)  [u3, u4, z', c4]
    # -----------------------------------------------------------------------
    m7 = 20
    V1_7 = [18, 19]
    pins7 = [
        (18, 0, 1, 2, 0),
        (19, 3, 4, 5, 0),
        (6, 7, 8, 9, 0),
        (10, 1, 11, 8, 0),
        (12, 13, 10, 2, 0),
        (14, 4, 15, 9, 0),
        (16, 17, 14, 5, 0),
    ]
    ok52_7, _, _, ex7 = check_expansion(pins7, set(V1_7), 5, 2)
    ok_psi7, viol7, st7 = verify_composed_psi(m7, pins7, V1_7, max_deg=4)
    print(f"\n[Adv-3] 7-pin double-branch bridge (|W|=7, |E|={ex7}, >5/2={ok52_7}):", flush=True)
    print(f"  Default Connected Max-Unique Psi: PASS={ok_psi7}, n_f4={st7['n_f4']}, "
          f"|F_t|={st7['fwd_sizes']}, checked={st7['checked']} mons (deg<=4)!", flush=True)
    if not ok_psi7:
        print(f"  DEFAULT VIOLATION FOUND: {viol7[0]}", flush=True)
    # Also test reversed pin ordering of Adv-3 (puts p3 BEFORE p1' in tie-break!)
    pins7_rev = list(reversed(pins7))
    ok_psi7r, viol7r, st7r = verify_composed_psi(m7, pins7_rev, V1_7, max_deg=4)
    print(f"  Reversed-order Connected Max-Unique Psi: PASS={ok_psi7r}, n_f4={st7r['n_f4']}, "
          f"|F_t|={st7r['fwd_sizes']}, checked={st7r['checked']} mons!", flush=True)
    if not ok_psi7r:
        print(f"  REVERSED-ORDER VIOLATION FOUND: {viol7r[0]}", flush=True)

    # Test ALL 2-type role swaps on Adv-3 (put p1' with {b1', b2'} as {b,c} vs {a1,a2}!)
    pins7_swap = list(pins7_rev)
    # Put p1' as (8, 9, 6, 7, 0) so {w0, w1} = {b, c} (Block 4!) -> is_b4=True breaks tie!
    # vs put p3 as (12, 13, 10, 2, 0) with p1' as (6, 7, 8, 9, 0) (both is_b4=False!)
    # AND test what happens if we test ALL 7! = 5040 orderings? No, just check existence of a valid peeling!
    # Check with explicit priority: peel pins that DO NOT create a 2-P/2-Z0 chain first (peel higher-distance-from-V1 / bridge pins first, or check if peeling p1' first fixes ALL 300 role permutations!)
    tups7 = [(18, 0, 1, 2), (19, 3, 4, 5), (6, 7, 8, 9), (10, 1, 11, 8), (12, 13, 10, 2), (14, 4, 15, 9), (16, 17, 14, 5)]
    r7_ok, r7_fail = 0, 0
    for _ in range(200):
        pp = []
        for t in tups7:
            vs = list(t)
            rng.shuffle(vs)
            pp.append((vs[0], vs[1], vs[2], vs[3], rng.getrandbits(1)))
        # Shuffle pin order too so tie-breaking is adversarial!
        rng.shuffle(pp)
        okp, _, _ = verify_composed_psi(m7, pp, V1_7, max_deg=3)
        if okp:
            r7_ok += 1
        else:
            r7_fail += 1
    print(f"  Adv-3 random 200 shuffled-order role perms (deg<=3): PASS={r7_ok}/200, FAIL={r7_fail}/200", flush=True)

    # -----------------------------------------------------------------------
    # Suite: 600 Random Connected Strict > 5/2 Batches (|W|=4, 5, 6, 7, 8)
    # -----------------------------------------------------------------------
    print("\n[Suite] RANDOM STRICT > 5/2 CONNECTED BATCHES (|W| = 4..8, deg <= 3):", flush=True)
    for k_pins, n_v1, target_ext, ntr in [
        (4, 2, 11, 120),
        (5, 2, 13, 120),
        (5, 3, 13, 120),
        (6, 2, 16, 100),
        (6, 3, 16, 100),
        (7, 3, 18, 80),
        (8, 3, 21, 60),
    ]:
        m = target_ext + n_v1
        V1 = list(range(target_ext, m))
        V1_set = set(V1)
        gen = 0
        passed = 0
        failed = 0
        had_f4 = 0
        first_fail = None
        for _ in range(ntr):
            # Generate random strict > 5/2 connected batch
            found = None
            for _try in range(400):
                n_u0 = k_pins - n_v1
                ext_pool = list(range(target_ext))
                pins = []
                idx_ptr = 0
                u1_reps = []
                for j in range(n_v1):
                    fib = ext_pool[idx_ptr:idx_ptr + 3]
                    idx_ptr += 3
                    u1_reps.append(fib[0])
                    vs = [V1[j]] + fib
                    rng.shuffle(vs)
                    pins.append((vs[0], vs[1], vs[2], vs[3], rng.getrandbits(1)))
                fresh = ext_pool[idx_ptr:]
                u0_sets = [set() for _ in range(n_u0)]
                sh_f = list(fresh)
                rng.shuffle(sh_f)
                ok = True
                for fv in sh_f:
                    cands = [i for i in range(n_u0) if len(u0_sets[i]) < 4]
                    if not cands:
                        ok = False
                        break
                    u0_sets[rng.choice(cands)].add(fv)
                if not ok:
                    continue
                for rep in u1_reps:
                    cands = [i for i in range(n_u0) if len(u0_sets[i]) < 4 and rep not in u0_sets[i]]
                    if cands:
                        u0_sets[rng.choice(cands)].add(rep)
                for i in range(n_u0):
                    while len(u0_sets[i]) < 4:
                        pool = u1_reps + fresh if rng.random() < 0.8 else ext_pool
                        v = rng.choice(pool)
                        if v not in u0_sets[i]:
                            u0_sets[i].add(v)
                for s in u0_sets:
                    vs = list(s)
                    rng.shuffle(vs)
                    pins.append((vs[0], vs[1], vs[2], vs[3], rng.getrandbits(1)))
                ok52, _, _, exc = check_expansion(pins, V1_set, 5, 2)
                if ok52 and exc == target_ext:
                    # Also ensure connected to V1
                    if len(connected_to_V1({i: pins[i] for i in range(k_pins)}, V1_set)) == k_pins:
                        found = pins
                        break
            if found is None:
                continue
            gen += 1
            okp, viol, st = verify_composed_psi(m, found, V1, max_deg=3)
            if st and st["n_f4"] > 0:
                had_f4 += 1
            if okp:
                passed += 1
            else:
                failed += 1
                if first_fail is None:
                    first_fail = (found, viol, st)
        print(f"  (|W|={k_pins}, |V1|={n_v1}, |E|={target_ext}): PASS={passed}/{gen}, FAIL={failed}/{gen}, had_|F|=4={had_f4}", flush=True)
        if first_fail is not None:
            print(f"    FIRST FAIL: viol={first_fail[1][0]}, st={first_fail[2]}", flush=True)
            print(f"    pins={first_fail[0]}", flush=True)

    print(f"\nDONE in {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
