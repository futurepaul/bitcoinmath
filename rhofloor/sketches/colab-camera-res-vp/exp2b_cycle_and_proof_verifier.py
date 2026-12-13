#!/usr/bin/env python3
"""
Wave 27C — Part 2.1B: Targeted Adversarial Cycle / Multi-Fiber-Touch Audit
& Direct Verification of the Product-Measure StrictDegDrop Theorem!

Tests TWO critical questions discovered after exp2 found 0 / 10,773 leaks:
  1. Adversarial Cycle & Same-Fiber Multi-Touch Attack:
     Can U_0 touching TWO (or THREE) variables of the SAME U_1 fiber F_0 trigger a
     graded-lex leak under strict > 5/2 (or > 11/4), or even at exact 5/2?
  2. Constructive Proof Verification (for Wave 28 unconditional Bounty #4B!):
     Does our explicit Product-Measure StrictDegDrop operator
       Psi(h) = sum_{beta, gamma} (prod_{i in U1_lin} omega_i(x_{v_i}; beta_i, gamma_i)) Phi_{beta,gamma}(h)
     satisfy ALL THREE StrictDegDrop axioms (hFix, hIdeal, AND hDrop deg(Psi(x^S)) < |S|
     for EVERY monomial S not <= V1!) across ALL strict > 5/2 and > 11/4 batches?!
     Specifically tests whether the greedy peeling order on U_0 (fixing unpeeled
     shared vars to 0!) ALWAYS prevents same-fiber quadratic collisions beta_0 * gamma_0!
"""

import itertools
import random
import time
import sys
import os

# Reuse exact utilities from exp2 (inline minimal copies so this script is 100% self-contained on Colab!)

def pin_vars(pin):
    return (pin[0], pin[1], pin[2], pin[3])

def eval_pin(pin, x_mask):
    a1, a2, b, c, c0 = pin
    return (((x_mask >> a1) & 1) ^ ((x_mask >> a2) & 1) ^
            (((x_mask >> b) & 1) & ((x_mask >> c) & 1)) ^ c0)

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

def all_role_assignments(var_tuple):
    v = list(var_tuple)
    out = []
    for b_idx, c_idx in itertools.combinations(range(4), 2):
        lin = [v[i] for i in range(4) if i not in (b_idx, c_idx)]
        out.append((lin[0], lin[1], v[b_idx], v[c_idx]))
    return out

def enumerate_solutions_exact(m, pins, max_points=1 << 15):
    k = len(pins)
    pin_var_sets = [set(pin_vars(p)) for p in pins]
    assigned = set()
    var_order = []
    rem_pins = set(range(k))
    while rem_pins:
        best_p = min(rem_pins, key=lambda i: len(pin_var_sets[i] - assigned))
        rem_pins.remove(best_p)
        for v in sorted(pin_var_sets[best_p] - assigned):
            var_order.append(v)
            assigned.add(v)
    for v in range(m):
        if v not in assigned:
            var_order.append(v)
            assigned.add(v)
    pos = {v: idx for idx, v in enumerate(var_order)}
    triggers = {}
    for p in pins:
        ls = max(pos[v] for v in pin_vars(p))
        triggers.setdefault(ls, []).append(p)
    sols = [0]
    for step, v in enumerate(var_order):
        trig = triggers.get(step, [])
        bit = 1 << v
        lin_pin = None
        other = []
        for p in trig:
            if lin_pin is None and (p[0] == v or p[1] == v):
                lin_pin = p
            else:
                other.append(p)
        nxt = []
        if lin_pin is not None:
            a1, a2, b, c, c0 = lin_pin
            olin = a2 if a1 == v else a1
            for x in sols:
                val = ((x >> olin) & 1) ^ (((x >> b) & 1) & ((x >> c) & 1)) ^ c0
                nx = x | (bit if val else 0)
                if all(eval_pin(op, nx) == 0 for op in other):
                    nxt.append(nx)
        else:
            for x in sols:
                for val in (0, 1):
                    nx = x | (bit if val else 0)
                    if all(eval_pin(op, nx) == 0 for op in trig):
                        nxt.append(nx)
        sols = nxt
        if len(sols) > max_points:
            return None
    return sols

def test_leak_exact(m, pins, V1_list, max_deg=None):
    if max_deg is None:
        max_deg = len(V1_list)
    pts = enumerate_solutions_exact(m, pins, max_points=1 << 16)
    assert pts is not None
    n_pts = len(pts)
    all_ones = (1 << n_pts) - 1
    var_cols = [0] * m
    for j, x in enumerate(pts):
        bit = 1 << j
        tmp = x
        while tmp:
            lsb = tmp & -tmp
            var_cols[lsb.bit_length() - 1] |= bit
            tmp ^= lsb

    target_set = set()
    for d in range(1, min(max_deg, len(V1_list)) + 1):
        for comb in itertools.combinations(V1_list, d):
            target_set.add(sum(1 << v for v in comb))

    mons = []
    for d in range(max_deg + 1):
        layer = [sum(1 << v for v in comb) for comb in itertools.combinations(range(m), d)]
        layer.sort()
        for mask in layer:
            mons.append((d, mask))

    basis_vec = {}
    basis_comb = {}
    hits = []
    for idx, (d, sm) in enumerate(mons):
        vec = all_ones
        tmp = sm
        while tmp:
            lsb = tmp & -tmp
            vec &= var_cols[lsb.bit_length() - 1]
            tmp ^= lsb
        comb = 1 << idx
        while vec:
            p = vec.bit_length() - 1
            b = basis_vec.get(p)
            if b is None:
                break
            vec ^= b
            comb ^= basis_comb[p]
        if vec == 0:
            if sm in target_set:
                wit = []
                t = comb
                while t:
                    lsb = t & -t
                    wit.append(mons[lsb.bit_length() - 1][1])
                    t ^= lsb
                hits.append((d, sm, wit))
        else:
            p = vec.bit_length() - 1
            basis_vec[p] = vec
            basis_comb[p] = comb
    return hits


def mask_to_str(sm):
    vs = []
    t = sm
    while t:
        lsb = t & -t
        vs.append(lsb.bit_length() - 1)
        t ^= lsb
    return "1" if not vs else "*".join(f"x{v}" for v in vs)


# ---------------------------------------------------------------------------
# Direct Symbolic Evaluator of the Product-Measure StrictDegDrop Map Psi!
# ---------------------------------------------------------------------------

def poly_add(p, q):
    return p ^ q  # set of monomial bitmasks over GF(2)

def poly_mul(p, q):
    out = set()
    for a in p:
        for b in q:
            m = a | b  # BoolPoly: x_v^2 = x_v!
            if m in out:
                out.remove(m)
            else:
                out.add(m)
    return out

def poly_deg(p):
    return max((m.bit_count() for m in p), default=-1)


def build_and_verify_product_measure_psi(m, pins, V1_list, max_check_deg=3):
    """
    Construct the EXPLICIT Product-Measure linear map Psi on W = U1 U U0:
      1. Verify U1 has disjoint 3-var fibers F_i and U0 peels by 2-unique peeling
         (proved unconditionally under strict > 5/2!).
      2. For each i in U1:
           - If v_i in {b_i, c_i} (Block 2): 1-point constant measure on F_i
             (x_{a1} = c0, x_{a2} = 0, other quad = 0) with weight 1.
           - If v_i in {a1_i, a2_i} (Block 3): 4-point measure on (beta, gamma) in {0,1}^2:
             x_{b_i} = beta, x_{c_i} = gamma, x_{a_free} = x_{v_i} + c0 + beta*gamma,
             weight omega_i = (1 if beta==0 and gamma==0 else 0) + (x_{v_i} + c0).
      3. For U0: find peeling order (peel pin with >= 2 unique vars outside V1 U N(U1) U N(rem));
         reverse it to get forward extension order.
         EVERY variable of N(U0) \\ (V1 U N(U1)) that is NOT a peeled variable is set to 0!
         At each pin q in forward order, its 2+ peeled vars are solved cleanly:
           - If a1_q or a2_q is peeled: set remaining peeled vars to 0, solve a_piv = other_lin + b*c + c0!
           - Else {b_q, c_q} are peeled: set b_q = 1, c_q = a1 + a2 + c0 (wait: or use 3-point Block 4!).
             Let's test BOTH: simple ring-hom extension (b=1, c=L) AND Block 4 3-point sum!
      4. Check EXPLICITLY on EVERY monomial S (deg <= max_check_deg, S not <= V1):
         Does deg(Psi(x^S)) < |S|?!
         (Notice hFix and hIdeal hold BY CONSTRUCTION for every configuration!)
    Returns (all_drop_ok: bool, violations: list, stats: dict).
    """
    V1_set = set(V1_list)
    U1 = [i for i, p in enumerate(pins) if not set(pin_vars(p)).isdisjoint(V1_set)]
    U0 = [i for i, p in enumerate(pins) if set(pin_vars(p)).isdisjoint(V1_set)]

    # Verify U1 disjoint 3-var fibers
    u1_fibers = {}
    u1_vars = set(V1_set)
    for i in U1:
        fi = set(pin_vars(pins[i])) - V1_set
        assert len(fi) == 3, f"U1 pin {i} has |F_i| = {len(fi)}"
        assert fi.isdisjoint(u1_vars), f"U1 fibers overlap!"
        u1_fibers[i] = fi
        u1_vars.update(fi)

    # Find 2-unique peeling order on U0 outside V1 U N(U1)
    rem = list(U0)
    peel_seq = []  # (pin_idx, uniq_set)
    while rem:
        picked = None
        for idx in rem:
            other = set(u1_vars)
            for j in rem:
                if j != idx:
                    other.update(pin_vars(pins[j]))
            uniq = set(pin_vars(pins[idx])) - other
            if len(uniq) >= 2:
                picked = (idx, uniq)
                break
        if picked is None:
            return False, [("NO_2UNIQUE_PEEL",)], {}
        peel_seq.append(picked)
        rem.remove(picked[0])
    # Forward extension order
    ext_order = list(reversed(peel_seq))

    # Build the discrete measure support points!
    # Each U1_lin pin gives 4 choices; each U1_quad pin gives 1 choice!
    u1_lin = [i for i in U1 if (pins[i][0] in V1_set or pins[i][1] in V1_set)]
    u1_quad = [i for i in U1 if i not in u1_lin]
    assert len(u1_lin) <= 5, "Keep <= 5 U1_lin pins (4^5 = 1024 support points)"

    # Precompute for each choice tuple (beta_i, gamma_i)_{i in u1_lin}:
    #   weight_poly (BoolPoly over V1) and var_poly[v] (BoolPoly over V1 for every v in 0..m-1)
    # Wait: if a U0 pin peels {b, c} using Block 4 (3-point sum), we can optionally branch 3 ways!
    # First test PURE 1-point ring-hom extension on U0 (simplest possible!).
    support_pts = []  # list of (weight_poly, var_polys_dict)

    for bg_tuple in itertools.product([(0, 0), (1, 0), (0, 1), (1, 1)], repeat=len(u1_lin)):
        # Weight poly
        w_poly = {0}  # constant 1
        vpoly = {v: {1 << v} for v in V1_list}
        # Set all unpeeled vars outside V1 U N(U1) to 0 initially
        for v in range(m):
            if v not in V1_set:
                vpoly[v] = set()  # 0

        # Apply U1_quad (Block 2)
        for i in u1_quad:
            a1, a2, b, c, c0 = pins[i]
            vpoly[a1] = {0} if c0 == 1 else set()
            vpoly[a2] = set()
            if b not in V1_set:
                vpoly[b] = set()
            if c not in V1_set:
                vpoly[c] = set()

        # Apply U1_lin (Block 3)
        for idx_l, i in enumerate(u1_lin):
            beta, gamma = bg_tuple[idx_l]
            a1, a2, b, c, c0 = pins[i]
            v_in = a1 if a1 in V1_set else a2
            a_free = a2 if a1 in V1_set else a1
            # L = x_{v_in} + c0
            L_poly = {1 << v_in} if c0 == 0 else {1 << v_in, 0}
            # weight factor: (1 if (0,0) else 0) + L_poly
            if beta == 0 and gamma == 0:
                wf = poly_add({0}, L_poly)
            else:
                wf = L_poly
            w_poly = poly_mul(w_poly, wf)
            vpoly[b] = {0} if beta else set()
            vpoly[c] = {0} if gamma else set()
            # a_free = L + beta*gamma
            vpoly[a_free] = poly_add(L_poly, {0} if (beta & gamma) else set())

        # Extend along ext_order of U0!
        for q_idx, uniq in ext_order:
            a1, a2, b, c, c0 = pins[q_idx]
            c0_p = {0} if c0 else set()
            if a1 in uniq:
                # Set all other uniq vars to 0 (already 0), solve a1 = a2 + b*c + c0
                vpoly[a1] = poly_add(poly_add(vpoly[a2], poly_mul(vpoly[b], vpoly[c])), c0_p)
            elif a2 in uniq:
                vpoly[a2] = poly_add(poly_add(vpoly[a1], poly_mul(vpoly[b], vpoly[c])), c0_p)
            else:
                # {b, c} <= uniq: set b = 1, c = a1 + a2 + c0
                vpoly[b] = {0}
                vpoly[c] = poly_add(poly_add(vpoly[a1], vpoly[a2]), c0_p)

        # Sanity check: EVERY pin in pins MUST evaluate to 0 under vpoly!
        for p in pins:
            a1, a2, b, c, c0 = p
            c0_p = {0} if c0 else set()
            val = poly_add(poly_add(vpoly[a1], vpoly[a2]), poly_add(poly_mul(vpoly[b], vpoly[c]), c0_p))
            assert len(val) == 0, f"Pin {p} NOT killed by extension!"

        support_pts.append((w_poly, vpoly))

    # Sanity check: sum of weights == 1!
    w_sum = set()
    for wp, _ in support_pts:
        w_sum = poly_add(w_sum, wp)
    assert w_sum == {0}, f"Weights do not sum to 1: {w_sum}"

    # Check deg(Psi(x^S)) < |S| for ALL S not <= V1 with 1 <= |S| <= max_check_deg!
    violations = []
    checked = 0
    for d in range(1, max_check_deg + 1):
        for comb in itertools.combinations(range(m), d):
            if all(v in V1_set for v in comb):
                continue
            checked += 1
            out = set()
            for wp, vp in support_pts:
                if not wp:
                    continue
                term = wp
                for v in comb:
                    term = poly_mul(term, vp[v])
                    if not term:
                        break
                if term:
                    out = poly_add(out, term)
            if poly_deg(out) >= d:
                violations.append((comb, poly_deg(out), out))
                if len(violations) >= 5:
                    return False, violations, {"checked": checked, "n_pts": len(support_pts)}
    return len(violations) == 0, violations, {"checked": checked, "n_pts": len(support_pts)}


def main():
    t0 = time.time()
    rng = random.Random(20261208)

    print("=" * 84, flush=True)
    print("WAVE 27C — PART 2.1B: ADVERSARIAL CYCLE AUDIT & PRODUCT-MEASURE StrictDegDrop CHECK", flush=True)
    print("=" * 84, flush=True)

    # -----------------------------------------------------------------------
    # 1. ADVERSARIAL SAME-FIBER MULTI-TOUCH CYCLES!
    # -----------------------------------------------------------------------
    print("\n[1] ADVERSARIAL SAME-FIBER MULTI-TOUCH CYCLES (5/2 BOUNDARY vs. STRICT > 5/2 vs. > 11/4)", flush=True)

    # 1A. 2-pin exact 5/2 same-fiber double-touch: P0(5, 0, 1, 2), q1(3, 4, 1, 2) -> |W|=2, |E|=5
    m, V1, pins = 6, [5], [(5, 0, 1, 2, 0), (3, 4, 1, 2, 0)]
    hits = test_leak_exact(m, pins, V1, max_deg=1)
    print(f"  1A. 2-pin EXACT 5/2 same-fiber (|W|=2,|E|=5,|V1|=1): LEAKS={len(hits)} "
          f"(witness: {' + '.join(mask_to_str(w) for w in hits[0][2]) if hits else 'none'})", flush=True)

    # 1B. 3-pin STRICT > 5/2 same-fiber cycle: |W|=3, |E|=8, |V1|=1
    #     P0(8, 0, 1, 2), q1(1, 3, 4, 5), q2(2, 3, 6, 7)
    m, V1 = 9, [8]
    t_3c = [(8, 0, 1, 2), (1, 3, 4, 5), (2, 3, 6, 7)]
    ok52, _, _, ex = check_expansion([(*t, 0) for t in t_3c], set(V1), 5, 2)
    rl = [all_role_assignments(t) for t in t_3c]
    leaks_1b = 0
    pm_ok_1b = 0
    pm_tot_1b = 0
    for roles in itertools.product(*rl):
        pp = [(*r, 0) for r in roles]
        if test_leak_exact(m, pp, V1, max_deg=1):
            leaks_1b += 1
        if pm_tot_1b < 60:
            pm_tot_1b += 1
            okp, viols, _ = build_and_verify_product_measure_psi(m, pp, V1, max_check_deg=3)
            if okp:
                pm_ok_1b += 1
    print(f"  1B. 3-pin >5/2 same-fiber cycle (|W|=3,|E|={ex},>5/2={ok52}): EXHAUSTIVE 216 roles -> LEAKS={leaks_1b} | "
          f"Product-Measure StrictDegDrop={pm_ok_1b}/{pm_tot_1b}", flush=True)

    # 1C. 4-pin EXACT 5/2 2-leaf cycle (|W|=4, |E|=10, |V1|=2):
    #     P0(10, 0, 1, 2), P1(11, 3, 4, 5), q1(1, 4, 6, 7), q2(2, 5, 8, 9)
    m, V1 = 12, [10, 11]
    t_4c = [(10, 0, 1, 2), (11, 3, 4, 5), (1, 4, 6, 7), (2, 5, 8, 9)]
    ok52, _, _, ex = check_expansion([(*t, 0) for t in t_4c], set(V1), 5, 2)
    rl = [all_role_assignments(t) for t in t_4c]
    leaks_1c = 0
    first_1c = None
    for roles in itertools.product(*rl):
        pp = [(*r, 0) for r in roles]
        h = test_leak_exact(m, pp, V1, max_deg=2)
        if h:
            leaks_1c += 1
            if first_1c is None:
                first_1c = (pp, h)
    print(f"  1C. 4-pin EXACT 5/2 2-leaf cycle (|W|=4,|E|={ex},>5/2={ok52}): EXHAUSTIVE 1296 roles -> LEAKS={leaks_1c}", flush=True)
    if first_1c:
        print(f"      First leak: pins={first_1c[0]}, LM={mask_to_str(first_1c[1][0][1])}, #terms={len(first_1c[1][0][2])}", flush=True)

    # 1D. 4-pin EXACT 5/2 dependency-loop (q1 has ONLY 1 unique var, connecting x1->t->x2!):
    #     P0(10, 0, 1, 2), P1(11, 3, 4, 5), q1(1, 4, 6, 7), q2(6, 2, 8, 9)
    #     Wait: q1 touches 1 (F0), 4 (F1), t=6, f1=7 -> 1 unique var (7); q2 touches t=6, 2 (F0), f2=8, f3=9 -> 2 unique!
    m, V1 = 12, [10, 11]
    t_4d = [(10, 0, 1, 2), (11, 3, 4, 5), (1, 4, 6, 7), (6, 2, 8, 9)]
    ok52, _, _, ex = check_expansion([(*t, 0) for t in t_4d], set(V1), 5, 2)
    rl = [all_role_assignments(t) for t in t_4d]
    leaks_1d = 0
    first_1d = None
    for roles in itertools.product(*rl):
        pp = [(*r, 0) for r in roles]
        h = test_leak_exact(m, pp, V1, max_deg=2)
        if h:
            leaks_1d += 1
            if first_1d is None:
                first_1d = (pp, h)
    print(f"  1D. 4-pin EXACT 5/2 dep-loop (|W|=4,|E|={ex},>5/2={ok52}): EXHAUSTIVE 1296 roles -> LEAKS={leaks_1d}", flush=True)
    if first_1d:
        print(f"      First leak: pins={first_1d[0]}, LM={mask_to_str(first_1d[1][0][1])}, #terms={len(first_1d[1][0][2])}", flush=True)

    # 1E. 5-pin STRICT > 5/2 2-leaf cycle (|W|=5, |E|=13, |V1|=2):
    #     P0(13, 0, 1, 2), P1(14, 3, 4, 5), q1(1, 4, 6, 7), q2(2, 8, 9, 10), q3(8, 5, 11, 12)
    m, V1 = 15, [13, 14]
    t_5c = [(13, 0, 1, 2), (14, 3, 4, 5), (1, 4, 6, 7), (2, 8, 9, 10), (8, 5, 11, 12)]
    ok52, _, _, ex = check_expansion([(*t, 0) for t in t_5c], set(V1), 5, 2)
    rl = [all_role_assignments(t) for t in t_5c]
    leaks_1e = 0
    pm_ok_1e = 0
    pm_fail_1e = []
    for trial in range(400):
        pp = [(*rng.choice(r), rng.getrandbits(1)) for r in rl]
        if test_leak_exact(m, pp, V1, max_deg=2):
            leaks_1e += 1
        if trial < 100:
            okp, viols, _ = build_and_verify_product_measure_psi(m, pp, V1, max_check_deg=3)
            if okp:
                pm_ok_1e += 1
            elif len(pm_fail_1e) < 3:
                pm_fail_1e.append((pp, viols))
    print(f"  1E. 5-pin >5/2 2-leaf cycle (|W|=5,|E|={ex},>5/2={ok52}): 400 random -> LEAKS={leaks_1e} | "
          f"Product-Measure StrictDegDrop={pm_ok_1e}/100", flush=True)
    for pp, viols in pm_fail_1e:
        print(f"      PM violation: {viols[0]}", flush=True)

    # 1F. 5-pin > 11/4 SAME-FIBER CYCLE (|W|=5, |E|=14, |V1|=1):
    #     P0(14, 0, 1, 2), q1(1, 3, 6, 7), q2(3, 4, 8, 9), q3(4, 5, 10, 11), q4(5, 2, 12, 13)
    m, V1 = 15, [14]
    t_5sf = [(14, 0, 1, 2), (1, 3, 6, 7), (3, 4, 8, 9), (4, 5, 10, 11), (5, 2, 12, 13)]
    ok114, _, _, ex = check_expansion([(*t, 0) for t in t_5sf], set(V1), 11, 4)
    rl = [all_role_assignments(t) for t in t_5sf]
    leaks_1f = 0
    pm_ok_1f = 0
    pm_fail_1f = []
    for trial in range(200):
        pp = [(*rng.choice(r), rng.getrandbits(1)) for r in rl]
        if test_leak_exact(m, pp, V1, max_deg=1):
            leaks_1f += 1
        if trial < 100:
            okp, viols, _ = build_and_verify_product_measure_psi(m, pp, V1, max_check_deg=3)
            if okp:
                pm_ok_1f += 1
            elif len(pm_fail_1f) < 3:
                pm_fail_1f.append((pp, viols))
    print(f"  1F. 5-pin >11/4 same-fiber cycle (|W|=5,|E|={ex},>11/4={ok114}): 200 random -> LEAKS={leaks_1f} | "
          f"Product-Measure StrictDegDrop={pm_ok_1f}/100", flush=True)
    for pp, viols in pm_fail_1f:
        print(f"      PM violation: {viols[0]}", flush=True)

    # -----------------------------------------------------------------------
    # 2. DIRECT VERIFICATION OF PRODUCT-MEASURE StrictDegDrop ON ALL KEY TOPOLOGIES!
    #    Test deg <= 3 and deg <= 4 on:
    #      - 5-pin >11/4 Case-4 chain (|W|=5, |E|=14, |V1|=2)
    #      - 5-pin >5/2 3-leaf tree (|W|=5, |E|=13, |V1|=3) -- HAS A 1-UNIQUE PIN Q0!!
    #      - 6-pin >5/2 3-leaf tree (|W|=6, |E|=16, |V1|=3)
    #      - 7-pin >5/2 3-leaf Y-tree (|W|=7, |E|=19, |V1|=3) -- HAS 1-UNIQUE CENTER PIN!
    #      - 7-pin >5/2 4-leaf tree (|W|=7, |E|=18, |V1|=4) -- HAS TWO 1-UNIQUE PINS!
    # -----------------------------------------------------------------------
    print("\n[2] CONSTRUCTIVE PRODUCT-MEASURE StrictDegDrop VERIFICATION (hFix + hIdeal + hDrop)", flush=True)

    topo_tests = [
        ("5-pin >11/4 Case-4 chain (|V1|=2)", 16, [14, 15],
         [(14, 0, 4, 5), (15, 3, 6, 7), (0, 1, 8, 9), (1, 2, 10, 11), (2, 3, 12, 13)], 100, 3),
        ("5-pin >5/2 3-leaf tree (|V1|=3, 1-uniq Q0!)", 16, [13, 14, 15],
         [(13, 0, 7, 8), (14, 1, 9, 10), (15, 2, 11, 12), (0, 1, 3, 4), (3, 2, 5, 6)], 100, 3),
        ("6-pin >5/2 3-leaf tree (|V1|=3)", 19, [16, 17, 18],
         [(16, 0, 10, 11), (17, 1, 12, 13), (18, 2, 14, 15), (0, 3, 5, 6), (1, 4, 7, 8), (2, 3, 4, 9)], 50, 3),
        ("7-pin >5/2 3-leaf Y-tree (|V1|=3)", 22, [19, 20, 21],
         [(19, 0, 13, 14), (20, 1, 15, 16), (21, 2, 17, 18), (0, 3, 6, 7), (1, 4, 8, 9), (2, 5, 10, 11), (3, 4, 5, 12)], 40, 3),
        ("7-pin >5/2 4-leaf tree (|V1|=4, TWO 1-uniq!)", 22, [18, 19, 20, 21],
         [(18, 0, 10, 11), (19, 1, 12, 13), (20, 2, 14, 15), (21, 3, 16, 17), (0, 1, 4, 6), (2, 3, 5, 7), (4, 5, 8, 9)], 25, 3),
    ]

    for name, mm, vv1, tups, ntr, mdeg in topo_tests:
        rl = [all_role_assignments(t) for t in tups]
        ok_cnt = 0
        fail_cnt = 0
        first_fail = None
        for trial in range(ntr):
            # Half with ALL U1 pins linear (hardest case: 4^|U1| points!), half completely random!
            if trial < ntr // 2:
                roles = []
                for idx, t in enumerate(tups):
                    if idx < len(vv1):
                        v1v = vv1[idx]
                        cands = [r for r in rl[idx] if v1v in (r[0], r[1])]
                        roles.append(rng.choice(cands))
                    else:
                        roles.append(rng.choice(rl[idx]))
            else:
                roles = [rng.choice(r) for r in rl]
            pp = [(*r, rng.getrandbits(1)) for r in roles]
            okp, viols, st = build_and_verify_product_measure_psi(mm, pp, vv1, max_check_deg=mdeg)
            if okp:
                ok_cnt += 1
            else:
                fail_cnt += 1
                if first_fail is None:
                    first_fail = (pp, viols)
        print(f"  {name:46s}: PASS={ok_cnt:3d}/{ntr}, FAIL={fail_cnt:3d}/{ntr}", flush=True)
        if first_fail is not None:
            pp_f, viols_f = first_fail
            print(f"    FIRST VIOLATION: S={viols_f[0][0]}, deg(Psi(x^S))={viols_f[0][1]}, "
                  f"out={' + '.join(mask_to_str(w) for w in viols_f[0][2])}", flush=True)
            print(f"    pins = {pp_f}", flush=True)

    print(f"\nDONE in {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
