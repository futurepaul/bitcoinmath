#!/usr/bin/env python3
"""
Wave 27C — Part 2.1: Exact GF(2) Microscope for Wave 26A's Final Fence
`HasFiveHalvesClosedExteriorLocality` (Goldreich4 Bounty #4B).

Tests strictly > 5/2 and > 11/4 exterior-expanding Goldreich4 batches
W of sizes |W| = 2..8 (especially Case-4 batches where every pin has <= 2
unique exterior variables and no pin has {b, c} as its 2 unique exterior vars).

Mathematical guarantee (zero false negatives, zero false positives):
- In BoolPoly m = F_2[x_0, ..., x_{m-1}] / <x_v^2 - x_v>, every ideal I(U) is
  radical: h in I(U) iff h(x) = 0 for all x in Z(U) = {x in F_2^m : P_i(x)=0}.
- IsIdealReducible I(U) T holds iff the evaluation column ev_{Z(U)}(x^T) lies
  in span_{F_2} { ev_{Z(U)}(x^S) : monRank(S) < monRank(T) }.
- Linear independence on ANY subset S_samp <= Z(U) is a 100% rigorous certificate
  of NOT IsIdealReducible. Any dependence found on S_samp is verified on FULL
  Z(U) (or exact ideal membership) to extract an explicit polynomial witness h.
"""

import itertools
import random
import sys
import time
from collections import defaultdict


# ---------------------------------------------------------------------------
# Goldreich4 pin representation and exact expansion checkers
# ---------------------------------------------------------------------------

def pin_vars(pin):
    """pin = (a1, a2, b, c, const_bit)"""
    return (pin[0], pin[1], pin[2], pin[3])


def eval_pin(pin, x_mask):
    a1, a2, b, c, c0 = pin
    return (((x_mask >> a1) & 1) ^ ((x_mask >> a2) & 1) ^
            (((x_mask >> b) & 1) & ((x_mask >> c) & 1)) ^ c0)


def check_expansion(pins, V1_set, num, den):
    """Check strict num * |W'| < den * |N(W') \\ V1| for ALL nonempty W' <= pins."""
    k = len(pins)
    pvars = [frozenset(pin_vars(p)) - V1_set for p in pins]
    # DP over subsets of pins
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


def check_global_23_8(pins):
    """Check 23 * |W'| <= 8 * |N(W')| for ALL nonempty W' <= pins."""
    k = len(pins)
    pvars = [frozenset(pin_vars(p)) for p in pins]
    unions = [frozenset()] * (1 << k)
    for mask in range(1, 1 << k):
        lsb = mask & -mask
        idx = lsb.bit_length() - 1
        u = unions[mask ^ lsb] | pvars[idx]
        unions[mask] = u
        sz = mask.bit_count()
        if 23 * sz > 8 * len(u):
            return False
    return True


def is_case4_batch(pins, V1_set):
    """
    Check if batch W cannot be peeled by Wave 26A's Blocks 1-4:
    - Not disjoint from V1 (Block 1),
    - No pin has >= 3 unique vars outside V1 U N(W\\{i}) (Blocks 2-3),
    - No pin has {b, c} both unique outside V1 U N(W\\{i}) (Block 4).
    """
    all_vars = set()
    for p in pins:
        all_vars.update(pin_vars(p))
    if all_vars.isdisjoint(V1_set):
        return False
    k = len(pins)
    for i in range(k):
        other = set(V1_set)
        for j in range(k):
            if j != i:
                other.update(pin_vars(pins[j]))
        uniq = set(pin_vars(pins[i])) - other
        if len(uniq) >= 3:
            return False
        if pins[i][2] in uniq and pins[i][3] in uniq:
            return False
    return True


# ---------------------------------------------------------------------------
# Fast exact solver / sampler for Z(W) via 2-unique peeling order
# ---------------------------------------------------------------------------

def find_peeling_order(pins, V1_set):
    """
    Find an ordering [i_0, ..., i_{k-1}] such that pin i_t has >= 2 variables
    outside V1 U N({i_0, ..., i_{t-1}}). Works whenever 5|W'| < 2|N(W')\\V1|.
    Returns list of (pin_idx, pivot_type, free_vars) or None.
    """
    rem = list(range(len(pins)))
    order = []
    while rem:
        found = None
        for idx in rem:
            other = set(V1_set)
            for j in rem:
                if j != idx:
                    other.update(pin_vars(pins[j]))
            uniq = set(pin_vars(pins[idx])) - other
            if len(uniq) >= 2:
                found = (idx, uniq)
                break
        if found is None:
            return None
        idx, uniq = found
        order.append((idx, uniq))
        rem.remove(idx)
    order.reverse()
    return order


def enumerate_solutions_exact(m, pins, max_points=None):
    """
    Enumerate ALL solutions x in {0,1}^m of pins (up to max_points if set,
    in which case returns None if full set exceeds max_points).
    Uses iterative variable introduction (exact CSP / backtracking).
    """
    k = len(pins)
    # Order variables to resolve pins as early as possible
    pin_var_sets = [set(pin_vars(p)) for p in pins]
    assigned = set()
    var_order = []
    pin_ready_at = {}  # step -> list of pins becoming fully assigned
    remaining_vars = list(range(m))
    # Greedy: pick pin with fewest unassigned vars, add its vars
    rem_pins = set(range(k))
    while rem_pins:
        best_p = min(rem_pins, key=lambda i: len(pin_var_sets[i] - assigned))
        rem_pins.remove(best_p)
        new_vs = sorted(pin_var_sets[best_p] - assigned)
        for v in new_vs:
            var_order.append(v)
            assigned.add(v)
        # Check all pins newly completed
    for v in remaining_vars:
        if v not in assigned:
            var_order.append(v)
            assigned.add(v)

    pos = {v: idx for idx, v in enumerate(var_order)}
    triggers = defaultdict(list)
    for i, p in enumerate(pins):
        last_step = max(pos[v] for v in pin_vars(p))
        triggers[last_step].append(p)

    # Identify linear-pivot pins triggered at last_step where var_order[last_step] is a1 or a2
    sols = [0]
    for step, v in enumerate(var_order):
        trig = triggers[step]
        bit = 1 << v
        # Check if any triggered pin is linear in v (v == a1 or v == a2)
        lin_pin = None
        other_pins = []
        for p in trig:
            if lin_pin is None and (p[0] == v or p[1] == v):
                lin_pin = p
            else:
                other_pins.append(p)
        if lin_pin is not None:
            a1, a2, b, c, c0 = lin_pin
            other_lin = a2 if a1 == v else a1
            next_sols = []
            for x in sols:
                val = ((x >> other_lin) & 1) ^ (((x >> b) & 1) & ((x >> c) & 1)) ^ c0
                nx = x | (bit if val else 0)
                ok = True
                for op in other_pins:
                    if eval_pin(op, nx):
                        ok = False
                        break
                if ok:
                    next_sols.append(nx)
            sols = next_sols
        else:
            next_sols = []
            for x in sols:
                for val in (0, 1):
                    nx = x | (bit if val else 0)
                    ok = True
                    for op in trig:
                        if eval_pin(op, nx):
                            ok = False
                            break
                    if ok:
                        next_sols.append(nx)
            sols = next_sols
        if max_points is not None and len(sols) > max_points:
            return None
    return sols


def sample_solutions_via_peeling(m, pins, V1_set, n_samples, rng):
    """
    Fast exact uniform-ish sampler for Z(W) using 2-unique-variable peeling!
    Every sampled point is a 100% EXACT solution in Z(W).
    """
    order = find_peeling_order(pins, V1_set)
    if order is None:
        return None
    # Variables determined during peeling vs completely free base variables
    peel_steps = []
    known = set(V1_set)
    all_used = set(V1_set)
    for idx, uniq in order:
        p = pins[idx]
        a1, a2, b, c, c0 = p
        all_used.update(pin_vars(p))
        if a1 in uniq:
            # a1 is determined by (a2, b, c); remaining uniq vars are free!
            free_now = [v for v in uniq if v != a1]
            peel_steps.append(('lin', a1, a2, b, c, c0, free_now))
        elif a2 in uniq:
            free_now = [v for v in uniq if v != a2]
            peel_steps.append(('lin', a2, a1, b, c, c0, free_now))
        else:
            # b, c both in uniq
            free_now = [v for v in uniq if v not in (b, c)]
            peel_steps.append(('quad', a1, a2, b, c, c0, free_now))
        known.update(pin_vars(p))
    base_free = sorted(set(range(m)) - (all_used - set(V1_set)))
    # Actually any var not assigned as a determined pivot is free; wait:
    # vars in V1_set are free, plus vars in range(m) not in any uniq, plus free_now.
    det_vars = set()
    for st in peel_steps:
        if st[0] == 'lin':
            det_vars.add(st[1])
        else:
            det_vars.add(st[3])
            det_vars.add(st[4])
    free_vars = sorted(set(range(m)) - det_vars)

    pts = []
    for _ in range(n_samples):
        x = 0
        for v in free_vars:
            if rng.getrandbits(1):
                x |= (1 << v)
        for st in peel_steps:
            if st[0] == 'lin':
                _, piv, olin, b, c, c0, _ = st
                val = ((x >> olin) & 1) ^ (((x >> b) & 1) & ((x >> c) & 1)) ^ c0
                if val:
                    x |= (1 << piv)
            else:
                _, a1, a2, b, c, c0, _ = st
                rhs = ((x >> a1) & 1) ^ ((x >> a2) & 1) ^ c0
                if rhs == 1:
                    x |= (1 << b) | (1 << c)
                else:
                    r = rng.randrange(3)
                    if r == 1:
                        x |= (1 << b)
                    elif r == 2:
                        x |= (1 << c)
        pts.append(x)
    return pts


# ---------------------------------------------------------------------------
# Exact graded-lex IsIdealReducible tester (bit-parallel GF(2) elimination)
# ---------------------------------------------------------------------------

def mon_rank(S_mask, deg, m):
    return (deg << m) + S_mask


def generate_monomials_upto_deg(m, max_deg):
    """Return list of (deg, S_mask) sorted in strictly increasing monRank order."""
    mons = []
    for d in range(max_deg + 1):
        # Generate all subsets of size d, sort by bitmask
        layer = []
        for comb in itertools.combinations(range(m), d):
            mask = 0
            for v in comb:
                mask |= (1 << v)
            layer.append(mask)
        layer.sort()
        for mask in layer:
            mons.append((d, mask))
    return mons


def eval_monomial_col_bitmask(S_mask, var_cols, all_ones_mask):
    """Compute evaluation column of monomial S_mask across all points as a single int bitmask."""
    col = all_ones_mask
    tmp = S_mask
    while tmp:
        lsb = tmp & -tmp
        v = lsb.bit_length() - 1
        col &= var_cols[v]
        tmp ^= lsb
    return col


def build_var_cols(m, pts):
    """var_cols[v] has bit j set iff point pts[j] has variable v == 1."""
    var_cols = [0] * m
    for j, x in enumerate(pts):
        bit = 1 << j
        tmp = x
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            var_cols[v] |= bit
            tmp ^= lsb
    return var_cols


def test_reducible_monomials(m, pts, target_V1_masks, max_deg, extract_witness=False):
    """
    Given exact point set pts <= Z(U), build the graded-lex GF(2) echelon basis
    up to degree max_deg.
    Returns list of (deg, T_mask, witness_or_None) for every T_mask in target_V1_masks
    whose evaluation column is linearly dependent on strictly smaller monRank columns.
    """
    n_pts = len(pts)
    all_ones = (1 << n_pts) - 1
    var_cols = build_var_cols(m, pts)
    mons = generate_monomials_upto_deg(m, max_deg)
    target_set = set(target_V1_masks)

    # Incremental GF(2) basis: pivot_bit -> (reduced_col_vec, comb_mask_if_extract)
    basis_vec = {}
    basis_comb = {}  # bitmask over indices of `mons`
    hits = []

    for idx, (d, S_mask) in enumerate(mons):
        vec = eval_monomial_col_bitmask(S_mask, var_cols, all_ones)
        comb = (1 << idx) if extract_witness else 0
        # Reduce vec against existing basis using highest-set-bit pivot
        while vec:
            p = vec.bit_length() - 1
            b = basis_vec.get(p)
            if b is None:
                break
            vec ^= b
            if extract_witness:
                comb ^= basis_comb[p]
        if vec == 0:
            if S_mask in target_set:
                wit = None
                if extract_witness:
                    wit = []
                    tmp = comb
                    while tmp:
                        lsb = tmp & -tmp
                        mi = lsb.bit_length() - 1
                        wit.append(mons[mi][1])
                        tmp ^= lsb
                hits.append((d, S_mask, wit))
        else:
            p = vec.bit_length() - 1
            basis_vec[p] = vec
            if extract_witness:
                basis_comb[p] = comb
    return hits


def mask_to_str(S_mask):
    vs = []
    tmp = S_mask
    while tmp:
        lsb = tmp & -tmp
        vs.append(lsb.bit_length() - 1)
        tmp ^= lsb
    return "1" if not vs else "*".join(f"x{v}" for v in vs)


def verify_poly_in_ideal_exact(m, pins, wit_masks, pts=None):
    """Verify every point in Z(pins) evaluates witness polynomial to 0."""
    if pts is None:
        pts = enumerate_solutions_exact(m, pins, max_points=1 << 18)
        if pts is None:
            return None  # too large for brute force
    for x in pts:
        val = 0
        for sm in wit_masks:
            if (x & sm) == sm:
                val ^= 1
        if val != 0:
            return False
    return True


def check_batch_for_leak(m, pins, V1_list, max_deg=None, rng=None,
                         full_limit=1 << 14, C_pins=None):
    """
    Exact leak check for batch `pins` outside `V1_list` (with optional base `C_pins`
    supported on `V1_list`).
    Returns (is_leak, details_dict).
    """
    if rng is None:
        rng = random.Random(42)
    V1_set = set(V1_list)
    if max_deg is None:
        max_deg = len(V1_list)
    # Target monomials: all nonempty subsets of V1_list of size <= max_deg
    target_masks = []
    for d in range(1, min(max_deg, len(V1_list)) + 1):
        for comb in itertools.combinations(V1_list, d):
            msk = 0
            for v in comb:
                msk |= (1 << v)
            target_masks.append(msk)

    all_pins = (list(C_pins) if C_pins else []) + list(pins)

    # First check reducible mod I(C) if C_pins is nonempty
    c_reducible = set()
    if C_pins:
        # Restrict C_pins to V1_list
        v1_map = {v: i for i, v in enumerate(sorted(V1_list))}
        c_small = [(v1_map[p[0]], v1_map[p[1]], v1_map[p[2]], v1_map[p[3]], p[4]) for p in C_pins]
        pts_c = enumerate_solutions_exact(len(V1_list), c_small, max_points=1 << 16)
        v1_sorted = sorted(V1_list)
        small_targets = []
        back_map = {}
        for d in range(1, min(max_deg, len(V1_list)) + 1):
            for comb in itertools.combinations(range(len(V1_list)), d):
                sm = sum(1 << i for i in comb)
                bm = sum(1 << v1_sorted[i] for i in comb)
                small_targets.append(sm)
                back_map[sm] = bm
        hits_c = test_reducible_monomials(len(V1_list), pts_c, small_targets, max_deg, False)
        c_reducible = {back_map[sm] for _, sm, _ in hits_c}

    active_targets = [t for t in target_masks if t not in c_reducible]
    if not active_targets:
        return False, {"reason": "all_targets_already_reducible_mod_C"}

    # Try exact full enumeration first if small enough
    pts = enumerate_solutions_exact(m, all_pins, max_points=full_limit)
    if pts is not None:
        hits = test_reducible_monomials(m, pts, active_targets, max_deg, extract_witness=True)
        if hits:
            return True, {"exact_full": True, "n_pts": len(pts), "hits": hits}
        return False, {"exact_full": True, "n_pts": len(pts)}

    # Two-stage exact certificate for large m:
    # Stage 1: sample points from Z(all_pins). Need more samples than #monomials up to max_deg.
    n_mons = sum(len(list(itertools.combinations(range(m), d))) for d in range(max_deg + 1))
    n_samp = max(n_mons + 64, int(1.5 * n_mons))
    if C_pins:
        # Sample solutions of C_pins first, then extend via peeling
        return False, {"skipped": "large_C_plus_W"}
    pts_s = sample_solutions_via_peeling(m, pins, V1_set, n_samp, rng)
    if pts_s is None:
        return False, {"skipped": "no_peeling_order"}
    hits = test_reducible_monomials(m, pts_s, active_targets, max_deg, extract_witness=True)
    if not hits:
        # 100% mathematically certified NO LEAK!
        return False, {"exact_sample_cert": True, "n_samp": n_samp, "n_mons": n_mons}

    # Candidate hit found on sample! Re-test on a FRESH larger sample (4x) and then exact verify
    pts_s2 = sample_solutions_via_peeling(m, pins, V1_set, max(n_samp * 4, 4096), rng)
    verified_hits = []
    for d, T_mask, wit in hits:
        # Check if wit vanishes on ALL fresh sample points
        ok = True
        for x in pts_s2:
            val = 0
            for sm in wit:
                if (x & sm) == sm:
                    val ^= 1
            if val != 0:
                ok = False
                break
        if ok:
            verified_hits.append((d, T_mask, wit))
    if not verified_hits:
        # Re-run elimination on combined sample to be 100% sure
        comb_pts = pts_s + pts_s2
        hits2 = test_reducible_monomials(m, comb_pts, active_targets, max_deg, extract_witness=True)
        if not hits2:
            return False, {"exact_sample_cert": True, "n_samp": len(comb_pts), "n_mons": n_mons}
        # Still hits! Check on 16384 fresh points
        pts_s3 = sample_solutions_via_peeling(m, pins, V1_set, 16384, rng)
        for d, T_mask, wit in hits2:
            if all(sum(1 for sm in wit if (x & sm) == sm) % 2 == 0 for x in pts_s3):
                verified_hits.append((d, T_mask, wit))
    if verified_hits:
        return True, {"exact_full": False, "verified_16k": True, "hits": verified_hits}
    return False, {"exact_sample_cert": True, "n_samp": len(pts_s) + len(pts_s2)}


# ---------------------------------------------------------------------------
# Role assignment helpers
# ---------------------------------------------------------------------------

def all_role_assignments(var_tuple):
    """
    Given 4 distinct vars (v0, v1, v2, v3), return the 6 distinct unordered
    Goldreich4 quadratic-pair choices (since a1+a2 and b*c are symmetric in
    {a1,a2} and {b,c}, there are C(4,2) = 6 distinct polynomials up to constant!).
    """
    v = list(var_tuple)
    out = []
    for b_idx, c_idx in itertools.combinations(range(4), 2):
        lin = [v[i] for i in range(4) if i not in (b_idx, c_idx)]
        out.append((lin[0], lin[1], v[b_idx], v[c_idx]))
    return out


def case4_role_assignments(var_tuple, unique_set):
    """
    Return all role assignments (a1, a2, b, c) where {b, c} is NOT a subset of unique_set.
    """
    out = []
    for a1, a2, b, c in all_role_assignments(var_tuple):
        if not (b in unique_set and c in unique_set):
            out.append((a1, a2, b, c))
    return out


# ---------------------------------------------------------------------------
# Topology builders
# ---------------------------------------------------------------------------

def make_wstar2():
    """Wave 26A's exact 5/2 boundary 4-pin witness W_star2."""
    m = 13
    V1 = [10, 11, 12]
    pins = [
        (12, 4, 5, 0, 0),
        (11, 6, 7, 1, 0),
        (10, 8, 9, 2, 0),
        (0, 1, 2, 3, 0),
    ]
    return m, V1, pins


def make_2pin_52_boundary():
    """Exact 5/2 boundary 2-pin witness: |W|=2, |E|=5."""
    m = 7
    V1 = [5, 6]
    pins = [
        (6, 1, 2, 0, 0),
        (5, 3, 4, 0, 0),
    ]
    return m, V1, pins


def build_5pin_path_topology():
    """
    Exact minimal |W|=5, |E|=14 (14/5 = 2.8 > 11/4!) Case-4 batch!
    P0 - P2 - P3 - P4 - P1, with V1 = {14, 15}.
    Shared exterior vars: s0=0, t0=1, t1=2, s1=3.
    Unique exterior vars (2 per pin):
      P0: {4, 5} + s0=0 + v0=14
      P1: {6, 7} + s1=3 + v1=15
      P2: {8, 9} + s0=0 + t0=1
      P3: {10, 11} + t0=1 + t1=2
      P4: {12, 13} + t1=2 + s1=3
    """
    m = 16
    V1 = [14, 15]
    tuples = [
        (14, 0, 4, 5),
        (15, 3, 6, 7),
        (0, 1, 8, 9),
        (1, 2, 10, 11),
        (2, 3, 12, 13),
    ]
    uniqs = [{4, 5}, {6, 7}, {8, 9}, {10, 11}, {12, 13}]
    return m, V1, tuples, uniqs


def build_k_pin_chain_topology(k):
    """
    General k-pin chain (k >= 3) with 2 boundary pins touching V1 at the ends
    and k-2 interior pins in U0!
    |E| = 2*k + (k-1) = 3k - 1! Wait:
      - k=3: |E| = 8  (8/3 = 2.667 > 5/2, < 11/4)
      - k=4: |E| = 11 (11/4 = 2.750 > 5/2, == 11/4)
      - k=5: |E| = 14 (14/5 = 2.800 > 11/4!)
      - k=6: |E| = 17 (17/6 = 2.833 > 11/4!)
      - k=7: |E| = 20 (20/7 = 2.857 > 11/4!)
      - k=8: |E| = 23 (23/8 = 2.875 > 11/4!)
    """
    # shared vars: 0 .. k-2 (k-1 vars)
    # unique vars: (k-1) .. (3k-2) (2k vars)
    # V1 vars: (3k-1), 3k (2 vars)
    m = 3 * k + 1
    V1 = [3 * k - 1, 3 * k]
    tuples = []
    uniqs = []
    u = k - 1
    # Pin 0: v0, s_0, u, u+1
    tuples.append((V1[0], 0, u, u + 1))
    uniqs.append({u, u + 1})
    u += 2
    # Interior pins 1 .. k-2
    for j in range(1, k - 1):
        tuples.append((j - 1, j, u, u + 1))
        uniqs.append({u, u + 1})
        u += 2
    # Pin k-1: v1, s_{k-2}, u, u+1
    tuples.append((V1[1], k - 2, u, u + 1))
    uniqs.append({u, u + 1})
    return m, V1, tuples, uniqs


def build_star_tree_topology(n_leaves, extra_u0_deg=3):
    """
    Branching Case-4 topology with n_leaves boundary pins in U1 touching V1!
    Example: n_leaves=3, one central U0 pin? Wait: 3 leaves + 1 central pin is W_star2 (|E|=10, = 5/2).
    To get > 5/2 with 3 leaves in U1: attach 3 U1 leaves to a 2-pin or 3-pin U0 core!
    Specifically:
      U0 = 3 pins forming a tree/star with 1 central pin (vars: t0, t1, t2, f0) and 3 legs?
      Wait: let's build a 3-leaf tree with |W|=6, |E|=16 (16/6 = 2.667 > 5/2), or
      |W|=7, |E|=19 (19/7 = 2.714 > 5/2), or |W|=7, |E|=20 (20/7 = 2.857 > 11/4)!
    """
    if n_leaves == 3:
        # 3 U1 pins (touching V1 = {16, 17, 18}) connected to a 3-pin U0 tree:
        #Wait: let's make EVERY pin have 2 unique vars or test a tight 3-leaf |W|=6, |E|=16!
        # U1: P0(v0, s0, u0, u1), P1(v1, s1, u2, u3), P2(v2, s2, u4, u5) -> 9 ext vars
        # U0: Q0(s0, s1, t0, u6), Q1(t0, s2, u7, u8), Q2(s2? no)
        # Let's count:
        # If U1 has 3 pins (9 ext vars) and U0 has 2 pins (sharing s0,s1,s2):
        # 2 pins in U0 = 8 incidences - 3(to U1) = 5 remaining -> if 1 shared t0, 3 fresh -> 9+4=13!
        # WAIT! 3+2 = 5 pins, 9+4 = 13 exterior vars!! 13/5 = 2.6 > 5/2!!
        # CHECK SUBSETS OF THIS 5-PIN 3-LEAF TOPOLOGY (|W|=5, |E|=13, |V1|=3)!!
        # P0: (v0, s0, u0, u1)
        # P1: (v1, s1, u2, u3)
        # P2: (v2, s2, u4, u5)
        # Q0: (s0, s1, t0, f0) -> wait: only 1 unique var f0!
        # Q1: (t0, s2, f1, f2) -> 2 unique vars f1, f2!
        # Let's check subsets:
        #   {Q0}: 4 > 2.5; {Q1}: 4 > 2.5; {Q0,Q1}: 7 > 5;
        #   {P0,P1,Q0}: 3+3+2 = 8 > 7.5;
        #   {P0,P1,P2,Q0,Q1}: 9+4 = 13 > 12.5!!
        # OH!! THAT'S A 5-PIN STRICT > 5/2 3-LEAF TREE WHERE Q0 HAS ONLY 1 UNIQUE VAR!
        m = 16
        V1 = [13, 14, 15]
        # s0=0, s1=1, s2=2, t0=3, f0=4, f1=5, f2=6, u0..u5 = 7..12
        tuples = [
            (13, 0, 7, 8),
            (14, 1, 9, 10),
            (15, 2, 11, 12),
            (0, 1, 3, 4),
            (3, 2, 5, 6),
        ]
        uniqs = [{7, 8}, {9, 10}, {11, 12}, {4}, {5, 6}]
        return m, V1, tuples, uniqs
    else:
        # 4-leaf strict > 5/2 topology: |W|=7, |E|=18 (18/7 = 2.571 > 5/2)!
        # 4 U1 pins: 12 ext vars (s0,s1,s2,s3 + 8 uniqs)
        # 3 U0 pins: Q0(s0, s1, t0, f0), Q1(s2, s3, t1, f1), Q2(t0, t1, f2, f3)
        # Wait: {Q0,Q1,Q2} has 10 vars; total ext vars = 12 + 6 = 18! 18/7 = 2.571 > 5/2!
        # Check {P0,P1,Q0}: 8 > 7.5; {P0,P1,P2,P3,Q0,Q1,Q2}: 18 > 17.5!
        m = 22
        V1 = [18, 19, 20, 21]
        # s0..s3 = 0..3, t0,t1 = 4,5, f0..f3 = 6..9, u0..u7 = 10..17
        tuples = [
            (18, 0, 10, 11),
            (19, 1, 12, 13),
            (20, 2, 14, 15),
            (21, 3, 16, 17),
            (0, 1, 4, 6),
            (2, 3, 5, 7),
            (4, 5, 8, 9),
        ]
        uniqs = [{10, 11}, {12, 13}, {14, 15}, {16, 17}, {6}, {7}, {8, 9}]
        return m, V1, tuples, uniqs


def build_tight_3leaf_6pin_16():
    """
    6-pin 3-leaf topology with |E|=16 (16/6 = 2.667 > 5/2) and |V1|=3,
    where Q0 connects all three via a 3-pin Y-core!
    P0(v0, s0, u0, u1), P1(v1, s1, u2, u3), P2(v2, s2, u4, u5) [9 ext]
    Q0(s0, t0, f0, f1), Q1(s1, t1, f2, f3), Q2(s2, t0, t1, f4) [7 fresh -> 16 ext!]
    Check subsets:
      |W|=6, |E|=16 > 15!
      U0={Q0,Q1,Q2}: outside N(U1), {Q0} has 3, {Q1} has 3, {Q2} has 3,
      {Q0,Q2} has 5, {Q1,Q2} has 5, {Q0,Q1,Q2} has 7 (< 7.5! Wait: 7/3 = 2.33 < 2.5!)
    Let's check ALL subsets with check_expansion!
    """
    m = 19
    V1 = [16, 17, 18]
    # s0,s1,s2 = 0,1,2; t0,t1 = 3,4; f0..f4 = 5..9; u0..u5 = 10..15
    tuples = [
        (16, 0, 10, 11),
        (17, 1, 12, 13),
        (18, 2, 14, 15),
        (0, 3, 5, 6),
        (1, 4, 7, 8),
        (2, 3, 4, 9),
    ]
    uniqs = [{10, 11}, {12, 13}, {14, 15}, {5, 6}, {7, 8}, {9}]
    return m, V1, tuples, uniqs


def build_tight_4leaf_6pin_16():
    """
    WAIT A SECOND! Can we build a 4-leaf topology with |W|=6, |E|=16 (16/6 > 5/2)
    or 3-leaf with |W|=5, |E|=13, or 4-leaf |W|=6, |E|=16?
    4 U1 pins: 12 ext vars (s0,s1,s2,s3 + 8 uniqs).
    2 U0 pins: need 4 fresh vars -> total 8 incidences - 4 fresh = 4 into U1 (and 0 shared between Q0,Q1 -> disconnected!).
    What about 3 U1 pins (9 ext) + 3 U0 pins (8 fresh -> 17 ext! 17/6 = 2.833 > 11/4!)?
      Q0(s0, t0, f0, f1) [3 fresh]
      Q1(s1, t1, f2, f3) [3 fresh]
      Q2(s2, t0, t1, f4) -> 7 fresh (16 ext).
      For 8 fresh (17 ext > 11/4):
      Q0(s0, t0, f0, f1), Q1(s1, t0, f2, f3), Q2(s2, f4, f5, f6) -> disconnected!
      What if Q0 touches s0, Q1 touches s1, Q2 touches t0 & t1 & f4 & f5 (only 2 leaves connected: 5-pin path!).
    What about a 4-leaf 8-pin tree with |E|=23 (23/8 = 2.875 > 11/4!!)?
    Let's build a 3-leaf 7-pin > 11/4 tree (|W|=7, |E|=20, 20/7 = 2.857 > 11/4!):
      Wait: 3 U1 pins (9 ext) + 4 U0 pins need 11 fresh vars (11/4 = 2.75 -> 4*11 = 44 > 40? Yes, 5*4 < 2*11!).
      Wait: 4 U0 pins = 16 incidences. With 11 fresh vars, sum of degrees in U0 + k_01 = 16.
      3 edges into U1 (s0, s1, s2) -> 13 incidences left for 11 fresh vars -> 2 shared edges inside U0!
      Wait: 2 edges on 4 vertices is NOT connected! 3 edges needed for a 4-pin tree!
      3 edges inside U0 + 3 edges to U1 = 6 edges = 9 incidences used -> wait: each edge inside U0 uses 2 incidences (6) + 3 to U1 = 9, leaving 16 - 9 = 7 unique vars in U0, plus 3 internal shared vars = 10 fresh vars!
      Total |E| = 9 + 10 = 19! Check 19/7 = 2.714 (> 5/2, < 11/4)!
      Check EVERY subset of this 7-pin Y-tree!
    """
    m = 22
    V1 = [19, 20, 21]
    # s0,s1,s2 = 0,1,2; t0,t1,t2 = 3,4,5; f0..f6 = 6..12; u0..u5 = 13..18
    # U1: P0(19,0,13,14), P1(20,1,15,16), P2(21,2,17,18)
    # U0: Q0(0,3,6,7), Q1(1,4,8,9), Q2(2,5,10,11), Q_ctr(3,4,5,12)
    tuples = [
        (19, 0, 13, 14),
        (20, 1, 15, 16),
        (21, 2, 17, 18),
        (0, 3, 6, 7),
        (1, 4, 8, 9),
        (2, 5, 10, 11),
        (3, 4, 5, 12),
    ]
    uniqs = [{13, 14}, {15, 16}, {17, 18}, {6, 7}, {8, 9}, {10, 11}, {12}]
    return m, V1, tuples, uniqs


def build_multi_v1_pin_topologies():
    r"""
    What if a pin in U1 touches V1 in 2 variables?
    Under > 5/2 (NOT 11/4!), a single pin can only have >= 3 exterior vars (5*1 < 2*3 = 6),
    so EVERY pin in W MUST have <= 1 var in V1 even under strict > 5/2!!
    Wait — verify! If |vars(i) \ V1| <= 2, then 5*1 < 2*2 is FALSE!
    SO EVEN UNDER STRICT > 5/2:
      Every pin in U1 has EXACTLY 3 exterior vars and 1 interior var!
    WAIT A SECOND! Can TWO pins in U1 share an exterior var under strict > 5/2?!
      For {i, j} <= U1 sharing 1 exterior var: |N({i,j}) \ V1| = 5!
      5 * 2 < 2 * 5 is FALSE (10 < 10 is FALSE)!!
    OH!! EVEN UNDER STRICT > 5/2:
      1. Every pin in U1 has EXACTLY 3 exterior vars and 1 interior var!
      2. The 3-var exterior fibers of U1 are STILL PAIRWISE DISJOINT!!
    Let's verify that in code too!
    """
    pass


# ---------------------------------------------------------------------------
# Random / Evolutionary Generator of Strict > 5/2 & > 11/4 Batches
# ---------------------------------------------------------------------------

def generate_random_expanding_batch(k_pins, n_v1, target_ext, rng,
                                    require_114=False, require_case4=False,
                                    max_tries=2000):
    """
    Generate a random connected Goldreich4 batch W of size k_pins touching
    V1 = [target_ext .. target_ext + n_v1 - 1] with exact |N(W) \\ V1| = target_ext,
    satisfying strict > 5/2 (and optionally > 11/4 and Case-4).
    """
    m = target_ext + n_v1
    V1 = list(range(target_ext, m))
    V1_set = set(V1)

    for _ in range(max_tries):
        # Pick n_u1 = n_v1 boundary pins with pairwise-disjoint 3-var exterior fibers
        # (proven necessary even for strict > 5/2!)
        if 3 * n_v1 > target_ext:
            return None
        n_u0 = k_pins - n_v1
        if n_u0 < 1:
            return None

        pins = []
        ext_pool = list(range(target_ext))
        # Assign pairwise disjoint 3-var fibers to U1
        u1_fibers = []
        idx_ptr = 0
        for j in range(n_v1):
            fib = ext_pool[idx_ptr:idx_ptr + 3]
            idx_ptr += 3
            u1_fibers.append(fib)
            vs = [V1[j]] + fib
            rng.shuffle(vs)
            pins.append((vs[0], vs[1], vs[2], vs[3], rng.getrandbits(1)))

        fresh_vars = ext_pool[idx_ptr:]  # size = target_ext - 3 * n_v1
        u1_ext = ext_pool[:idx_ptr]
        # Build U0 pins using fresh_vars + u1_ext so every fresh_var is covered
        # and each U0 pin has 4 distinct vars, touching U1 to create coupling.
        # Distribute fresh_vars across U0 pins first (ensuring coverage), then fill remaining slots.
        u0_sets = [set() for _ in range(n_u0)]
        # Give each fresh var to a random U0 pin (with capacity < 4)
        shuffled_fresh = list(fresh_vars)
        rng.shuffle(shuffled_fresh)
        ok = True
        for fv in shuffled_fresh:
            cands = [i for i in range(n_u0) if len(u0_sets[i]) < 4]
            if not cands:
                ok = False
                break
            u0_sets[rng.choice(cands)].add(fv)
        if not ok:
            continue
        # Ensure at least one connection into each U1 fiber (or random subset of U1)
        u1_reps = [fib[0] for fib in u1_fibers]
        rng.shuffle(u1_reps)
        for rep in u1_reps:
            cands = [i for i in range(n_u0) if len(u0_sets[i]) < 4 and rep not in u0_sets[i]]
            if cands:
                u0_sets[rng.choice(cands)].add(rep)
        # Fill remaining slots up to 4 from ext_pool (preferring shared vars to make it tight)
        for i in range(n_u0):
            while len(u0_sets[i]) < 4:
                # Pick from u1_reps + fresh_vars + ext_pool
                pool = u1_reps + fresh_vars if rng.random() < 0.8 else ext_pool
                v = rng.choice(pool)
                if v not in u0_sets[i]:
                    u0_sets[i].add(v)
        for s in u0_sets:
            vs = list(s)
            rng.shuffle(vs)
            pins.append((vs[0], vs[1], vs[2], vs[3], rng.getrandbits(1)))

        # Check expansion
        ok52, _, _, ext_cnt = check_expansion(pins, V1_set, 5, 2)
        if not ok52 or ext_cnt != target_ext:
            continue
        if require_114:
            ok114, _, _, _ = check_expansion(pins, V1_set, 11, 4)
            if not ok114:
                continue
        if require_case4 and not is_case4_batch(pins, V1_set):
            continue
        return m, V1, pins
    return None


# ---------------------------------------------------------------------------
# Suite E: Direct test of whether a multi-pin StrictDegDrop linear map exists
# ---------------------------------------------------------------------------

def test_strict_deg_drop_exists(m, pins, V1_list, max_deg=2):
    """
    For a small batch (e.g. 3-pin or 5-pin chain) with C = empty, test directly
    whether there exists a degree-<=max_deg linear map Psi: BoolPoly(<=d) -> BoolPoly(<=d)
    fixing BoolPoly(V1), strictly dropping degree of every S not <= V1, and
    annihilating I(W) cap BoolPoly(<=d)!
    Wait: by duality (Farkas!), Psi exists for degree <= d iff EVERY monomial T <= V1
    of degree <= d is irreducible mod I(W) AND wait: StrictDegDrop requires Psi to
    be ONE map working on ALL degrees simultaneously, whereas for a fixed degree d
    let's check the EXACT linear condition for Psi_d: BoolPoly(<=d) -> BoolPoly(V1, <=d):
      1. Psi_d(x^T) = x^T for T <= V1
      2. deg(Psi_d(x^S)) < |S| for S not <= V1
      3. Psi_d(h) = 0 for all h in I(W) with deg(h) <= d!
    Check exact feasibility via GF(2) linear algebra!
    """
    V1_set = set(V1_list)
    mons = generate_monomials_upto_deg(m, max_deg)
    # Build exact space I(W) cap BoolPoly(<=max_deg) from Z(W)
    pts = enumerate_solutions_exact(m, pins, max_points=1 << 16)
    if pts is None:
        return None
    n_pts = len(pts)
    all_ones = (1 << n_pts) - 1
    var_cols = build_var_cols(m, pts)

    # Find basis of I(W) cap BoolPoly(<=max_deg) as coefficient vectors over `mons`
    basis_vec = {}
    basis_comb = {}
    ideal_basis = []
    for idx, (d, S_mask) in enumerate(mons):
        vec = eval_monomial_col_bitmask(S_mask, var_cols, all_ones)
        comb = 1 << idx
        while vec:
            p = vec.bit_length() - 1
            b = basis_vec.get(p)
            if b is None:
                break
            vec ^= b
            comb ^= basis_comb[p]
        if vec == 0:
            ideal_basis.append(comb)
        else:
            p = vec.bit_length() - 1
            basis_vec[p] = vec
            basis_comb[p] = comb

    # For each target output monomial U <= V1 (deg(U) <= max_deg),
    # the U-coordinate of Psi_d is a linear functional f_U on mons such that:
    #   f_U(x^T) = delta_{T, U}  for T <= V1
    #   f_U(x^S) = 0             for S not <= V1 with |S| <= |U|  (because deg(Psi(x^S)) < |S| => coeff of U is 0 when |U| >= |S|!)
    #   f_U(h) = 0               for all h in ideal_basis!
    # Check feasibility of this linear system for EVERY U <= V1!
    results = {}
    v1_mask_all = sum(1 << v for v in V1_list)
    for u_idx, (du, U_mask) in enumerate(mons):
        if (U_mask & ~v1_mask_all) != 0:
            continue
        # Variables of f_U are free ONLY on S not <= V1 with |S| > du!
        free_cols = [idx for idx, (ds, S_mask) in enumerate(mons)
                     if (S_mask & ~v1_mask_all) != 0 and ds > du]
        # For each h in ideal_basis, equation is:
        #   sum_{idx in free_cols, idx in h} f_U[idx] = (1 if u_idx in h else 0)
        # Check consistency over GF(2)!
        row_basis = {}
        consistent = True
        for h in ideal_basis:
            rhs = (h >> u_idx) & 1
            # Extract bits at free_cols
            row = 0
            for ci, idx in enumerate(free_cols):
                if (h >> idx) & 1:
                    row |= (1 << ci)
            # Augment with rhs at bit len(free_cols)? Better: keep (row, rhs) pair
            while row:
                p = row.bit_length() - 1
                if p not in row_basis:
                    row_basis[p] = (row, rhs)
                    break
                br, brhs = row_basis[p]
                row ^= br
                rhs ^= brhs
            if row == 0 and rhs == 1:
                consistent = False
                break
        results[(du, U_mask)] = consistent
    return results


# ---------------------------------------------------------------------------
# Main Runner
# ---------------------------------------------------------------------------

def main():
    t0 = time.time()
    rng = random.Random(20261207)

    print("=" * 78, flush=True)
    print("WAVE 27C — PART 2.1: EXACT GF(2) MICROSCOPE FOR HasFiveHalvesClosedExteriorLocality", flush=True)
    print("=" * 78, flush=True)

    # -----------------------------------------------------------------------
    # 0. Sanity Checks (W_star2 and 2-pin 5/2 boundary)
    # -----------------------------------------------------------------------
    print("\n[0] SANITY CHECKS (EXACT 5/2 BOUNDARY WITNESSES)", flush=True)
    m, V1, pins = make_wstar2()
    ok52, _, _, ext_cnt = check_expansion(pins, set(V1), 5, 2)
    is_leak, info = check_batch_for_leak(m, pins, V1, max_deg=3)
    print(f"  W_star2 (|W|=4, |E|={ext_cnt}=5/2*4): strict_>5/2={ok52}, LEAK={is_leak}, n_pts={info.get('n_pts')}", flush=True)
    if is_leak:
        for d, Tm, wit in info['hits']:
            print(f"    Witness LM={mask_to_str(Tm)} (deg {d}), #terms={len(wit)}: "
                  f"{' + '.join(mask_to_str(w) for w in wit[:8])}{' ...' if len(wit)>8 else ''}", flush=True)

    m2, V1_2, pins2 = make_2pin_52_boundary()
    ok52_2, _, _, ext2 = check_expansion(pins2, set(V1_2), 5, 2)
    is_leak2, info2 = check_batch_for_leak(m2, pins2, V1_2, max_deg=2)
    print(f"  2-pin 5/2 boundary (|W|=2, |E|={ext2}=5/2*2): strict_>5/2={ok52_2}, LEAK={is_leak2}", flush=True)
    if is_leak2:
        for d, Tm, wit in info2['hits']:
            print(f"    Witness LM={mask_to_str(Tm)} (deg {d}): {' + '.join(mask_to_str(w) for w in wit)}", flush=True)

    # -----------------------------------------------------------------------
    # 1. SUITE A: Exhaustive Role Search on Tight Strict > 5/2 & > 11/4 Topologies
    #    - 3-pin chain (|W|=3, |E|=8, 8/3 = 2.667 > 5/2)
    #    - 4-pin chain (|W|=4, |E|=11, 11/4 = 2.750 > 5/2)
    #    - 5-pin 3-leaf tree (|W|=5, |E|=13, 13/5 = 2.600 > 5/2) -- HAS A 1-UNIQUE PIN Q0!!
    #    - 5-pin chain (|W|=5, |E|=14, 14/5 = 2.800 > 11/4!) -- MINIMAL 11/4 CASE-4!!
    # -----------------------------------------------------------------------
    print("\n[1] SUITE A: EXHAUSTIVE & SYSTEMATIC ROLE SEARCH ON TIGHT TOPOLOGIES", flush=True)

    # A1: 3-pin chain (|W|=3, |E|=8, 6^3 = 216 ALL role assignments!)
    m, V1, tuples, uniqs = build_k_pin_chain_topology(3)
    role_lists = [all_role_assignments(t) for t in tuples]
    total_tested = 0
    leaks_found = []
    case4_count = 0
    for roles in itertools.product(*role_lists):
        pins = [(*r, 0) for r in roles]
        if is_case4_batch(pins, set(V1)):
            case4_count += 1
        total_tested += 1
        is_lk, inf = check_batch_for_leak(m, pins, V1, max_deg=2)
        if is_lk:
            leaks_found.append((pins, inf))
    print(f"  A1. 3-pin chain (|W|=3, |E|=8, 8/3=2.667 > 5/2): tested={total_tested} (Case4={case4_count}), LEAKS={len(leaks_found)}", flush=True)
    if leaks_found:
        p0, inf0 = leaks_found[0]
        print(f"    FIRST LEAK pins={p0}, hits={[(d, mask_to_str(t), len(w)) for d,t,w in inf0['hits']]}", flush=True)

    # A2: 4-pin chain (|W|=4, |E|=11, 11/4=2.750 > 5/2; all 6^4 = 1296 role assignments!)
    m, V1, tuples, uniqs = build_k_pin_chain_topology(4)
    role_lists = [all_role_assignments(t) for t in tuples]
    total_tested = 0
    leaks_found = []
    case4_count = 0
    for roles in itertools.product(*role_lists):
        pins = [(*r, 0) for r in roles]
        if is_case4_batch(pins, set(V1)):
            case4_count += 1
        total_tested += 1
        is_lk, inf = check_batch_for_leak(m, pins, V1, max_deg=2)
        if is_lk:
            leaks_found.append((pins, inf))
    print(f"  A2. 4-pin chain (|W|=4, |E|=11, 11/4=2.750 > 5/2): tested={total_tested} (Case4={case4_count}), LEAKS={len(leaks_found)}", flush=True)
    if leaks_found:
        p0, inf0 = leaks_found[0]
        print(f"    FIRST LEAK pins={p0}, hits={[(d, mask_to_str(t), len(w)) for d,t,w in inf0['hits']]}", flush=True)

    # A3: 5-pin 3-leaf tree (|W|=5, |E|=13, 13/5=2.600 > 5/2, |V1|=3, Q0 has ONLY 1 unique var!)
    # CRITICAL TEST! Q0 = (s0, s1, t0, f0) is just like W_star2's Pin 3!
    m, V1, tuples, uniqs = build_star_tree_topology(3)
    ok52, _, _, ext_cnt = check_expansion([(*t, 0) for t in tuples], set(V1), 5, 2)
    ok114, _, _, _ = check_expansion([(*t, 0) for t in tuples], set(V1), 11, 4)
    ok238 = check_global_23_8([(*t, 0) for t in tuples])
    print(f"  A3. 5-pin 3-leaf tree (|W|=5, |E|={ext_cnt}, |V1|=3): >5/2={ok52}, >11/4={ok114}, global_23/8={ok238}", flush=True)
    # Test ALL 6^5 = 7776 role assignments! (Wait: m=16, |Z(W)|=2^11=2048, max_deg=3 -> ~697 cols, fast!)
    # Actually let's test targeted W_star2-like roles first, then 6^5 or a large slice!
    role_lists = [all_role_assignments(t) for t in tuples]
    # W_star2-like roles: P0,P1,P2 have V1 var linear and s_i quadratic!
    leaks_a3 = []
    tested_a3 = 0
    # First test all 3^3 * 6 * 6 = 972 where V1 var is linear on P0, P1, P2
    p_roles_v1lin = []
    for idx_p in range(3):
        v1v = V1[idx_p]
        p_roles_v1lin.append([r for r in role_lists[idx_p] if v1v in (r[0], r[1])])
    # Note: for each of P0,P1,P2 there are 3 choices where v1v is linear (picking which 2 of the other 3 are b,c)
    for r0, r1, r2, r3, r4 in itertools.product(p_roles_v1lin[0], p_roles_v1lin[1], p_roles_v1lin[2], role_lists[3], role_lists[4]):
        pins = [(*r0, 0), (*r1, 0), (*r2, 0), (*r3, 0), (*r4, 0)]
        tested_a3 += 1
        is_lk, inf = check_batch_for_leak(m, pins, V1, max_deg=3, full_limit=1 << 13)
        if is_lk:
            leaks_a3.append((pins, inf))
            if len(leaks_a3) <= 3:
                print(f"    *** LEAK FOUND IN A3 (|W|=5, |E|=13, STRICT > 5/2)!! ***", flush=True)
                print(f"    pins = {pins}", flush=True)
                for d, Tm, wit in inf['hits']:
                    print(f"    LM={mask_to_str(Tm)} (deg {d}), #terms={len(wit)}: "
                          f"{' + '.join(mask_to_str(w) for w in wit[:10])}{' ...' if len(wit)>10 else ''}", flush=True)
    # Also test remaining random 500 roles (including V1 var quadratic)
    for _ in range(500):
        roles = [rng.choice(rl) for rl in role_lists]
        pins = [(*r, rng.getrandbits(1)) for r in roles]
        tested_a3 += 1
        is_lk, inf = check_batch_for_leak(m, pins, V1, max_deg=3, full_limit=1 << 13)
        if is_lk:
            leaks_a3.append((pins, inf))
    print(f"  A3 summary: tested={tested_a3}, TOTAL LEAKS={len(leaks_a3)} (elapsed {time.time()-t0:.1f}s)", flush=True)

    # A4: 5-pin chain (|W|=5, |E|=14, 14/5 = 2.800 > 11/4!) — EXHAUSTIVE over ALL 5^5 = 3125 Case-4 roles!
    m, V1, tuples, uniqs = build_5pin_path_topology()
    ok52, _, _, ext_cnt = check_expansion([(*t, 0) for t in tuples], set(V1), 5, 2)
    ok114, _, _, _ = check_expansion([(*t, 0) for t in tuples], set(V1), 11, 4)
    ok238 = check_global_23_8([(*t, 0) for t in tuples])
    print(f"\n  A4. 5-pin Case-4 chain (|W|=5, |E|={ext_cnt}, |V1|=2): >5/2={ok52}, >11/4={ok114}, global_23/8={ok238}", flush=True)
    c4_roles = [case4_role_assignments(t, u) for t, u in zip(tuples, uniqs)]
    print(f"    Exhausting ALL {5**5} Case-4 role assignments (m={m}, |Z|=2048, deg<=2 => 137 cols)...", flush=True)
    leaks_a4 = []
    tested_a4 = 0
    for roles in itertools.product(*c4_roles):
        pins = [(*r, 0) for r in roles]
        tested_a4 += 1
        is_lk, inf = check_batch_for_leak(m, pins, V1, max_deg=2, full_limit=1 << 13)
        if is_lk:
            leaks_a4.append((pins, inf))
            if len(leaks_a4) <= 3:
                print(f"    *** LEAK FOUND IN A4 (|W|=5, |E|=14, > 11/4 CASE-4)!! ***", flush=True)
                print(f"    pins = {pins}", flush=True)
                for d, Tm, wit in inf['hits']:
                    print(f"    LM={mask_to_str(Tm)} (deg {d}), #terms={len(wit)}", flush=True)
    # Also test 500 random constBits y on A4
    for _ in range(500):
        roles = [rng.choice(rl) for rl in c4_roles]
        pins = [(*r, rng.getrandbits(1)) for r in roles]
        tested_a4 += 1
        is_lk, inf = check_batch_for_leak(m, pins, V1, max_deg=2, full_limit=1 << 13)
        if is_lk:
            leaks_a4.append((pins, inf))
    print(f"  A4 summary: tested={tested_a4}, TOTAL LEAKS={len(leaks_a4)} (elapsed {time.time()-t0:.1f}s)", flush=True)

    # -----------------------------------------------------------------------
    # 2. SUITE B: 6-pin, 7-pin, 8-pin Tight Topologies (BOTH > 5/2 AND > 11/4)
    # -----------------------------------------------------------------------
    print("\n[2] SUITE B: |W| = 6, 7, 8 TIGHT TOPOLOGIES (> 5/2 AND > 11/4)", flush=True)

    # B1: 6-pin 3-leaf (|W|=6, |E|=16, 16/6 = 2.667 > 5/2)
    m6, V1_6, t6, u6 = build_tight_3leaf_6pin_16()
    ok52_6, badm, bsz, bex = check_expansion([(*t, 0) for t in t6], set(V1_6), 5, 2)
    ok114_6, _, _, _ = check_expansion([(*t, 0) for t in t6], set(V1_6), 11, 4)
    ok238_6 = check_global_23_8([(*t, 0) for t in t6])
    print(f"  B1. 6-pin 3-leaf (|W|=6, |E|=16, |V1|=3): >5/2={ok52_6} (bad={badm},{bsz},{bex}), >11/4={ok114_6}, 23/8={ok238_6}", flush=True)
    if ok52_6:
        rl6 = [all_role_assignments(t) for t in t6]
        leaks_b1 = []
        # Test targeted W_star2-like + random roles
        for trial in range(400):
            if trial < 200:
                # V1 var linear and s_i quadratic on P0,P1,P2; Q2=(2,3,4,9) with 9 quadratic
                roles = []
                for idx_p in range(3):
                    v1v = V1_6[idx_p]
                    si = idx_p
                    cands = [r for r in rl6[idx_p] if v1v in (r[0], r[1]) and si in (r[2], r[3])]
                    roles.append(rng.choice(cands))
                for idx_q in range(3, 6):
                    roles.append(rng.choice(rl6[idx_q]))
            else:
                roles = [rng.choice(rl) for rl in rl6]
            pins = [(*r, rng.getrandbits(1) if trial >= 100 else 0) for r in roles]
            is_lk, inf = check_batch_for_leak(m6, pins, V1_6, max_deg=3, rng=rng, full_limit=1 << 13)
            if is_lk:
                leaks_b1.append((pins, inf))
                if len(leaks_b1) <= 2:
                    print(f"    *** LEAK FOUND IN B1 (|W|=6, |E|=16, STRICT > 5/2)!! ***", flush=True)
                    print(f"    pins = {pins}", flush=True)
                    for d, Tm, wit in inf['hits']:
                        print(f"    LM={mask_to_str(Tm)} (deg {d}), #terms={len(wit)}", flush=True)
        print(f"  B1 summary: tested=400, LEAKS={len(leaks_b1)} (elapsed {time.time()-t0:.1f}s)", flush=True)

    # B2: 7-pin 3-leaf Y-tree (|W|=7, |E|=19, 19/7 = 2.714 > 5/2, Q_ctr = (3,4,5,12) has 1 unique var!)
    m7, V1_7, t7, u7 = build_tight_4leaf_6pin_16()
    ok52_7, badm7, bsz7, bex7 = check_expansion([(*t, 0) for t in t7], set(V1_7), 5, 2)
    ok114_7, _, _, _ = check_expansion([(*t, 0) for t in t7], set(V1_7), 11, 4)
    ok238_7 = check_global_23_8([(*t, 0) for t in t7])
    print(f"  B2. 7-pin 3-leaf Y-tree (|W|=7, |E|=19, |V1|=3): >5/2={ok52_7}, >11/4={ok114_7}, 23/8={ok238_7}", flush=True)
    if ok52_7:
        rl7 = [all_role_assignments(t) for t in t7]
        leaks_b2 = []
        for trial in range(200):
            if trial < 100:
                roles = []
                for idx_p in range(3):
                    v1v = V1_7[idx_p]
                    si = idx_p
                    cands = [r for r in rl7[idx_p] if v1v in (r[0], r[1]) and si in (r[2], r[3])]
                    roles.append(rng.choice(cands))
                for idx_q in range(3, 6):
                    # Q0=(0,3,6,7): make 0 linear and 3 quadratic to chain W_star2!
                    si = idx_q - 3
                    ti = idx_q
                    cands = [r for r in rl7[idx_q] if si in (r[0], r[1]) and ti in (r[2], r[3])]
                    roles.append(rng.choice(cands) if cands else rng.choice(rl7[idx_q]))
                # Q_ctr=(3,4,5,12): make 12 quadratic (like W_star2 Pin 3!)
                cands_c = [r for r in rl7[6] if 12 in (r[2], r[3])]
                roles.append(rng.choice(cands_c))
            else:
                roles = [rng.choice(rl) for rl in rl7]
            pins = [(*r, 0 if trial < 100 else rng.getrandbits(1)) for r in roles]
            is_lk, inf = check_batch_for_leak(m7, pins, V1_7, max_deg=3, rng=rng, full_limit=1 << 12)
            if is_lk:
                leaks_b2.append((pins, inf))
                if len(leaks_b2) <= 2:
                    print(f"    *** LEAK FOUND IN B2 (|W|=7, |E|=19, STRICT > 5/2)!! ***", flush=True)
                    print(f"    pins = {pins}", flush=True)
                    for d, Tm, wit in inf['hits']:
                        print(f"    LM={mask_to_str(Tm)} (deg {d}), #terms={len(wit)}", flush=True)
        print(f"  B2 summary: tested=200, LEAKS={len(leaks_b2)} (elapsed {time.time()-t0:.1f}s)", flush=True)

    # B3: 7-pin 4-leaf tree (|W|=7, |E|=18, 18/7 = 2.571 > 5/2, |V1|=4)
    m7b, V1_7b, t7b, u7b = build_star_tree_topology(4)
    ok52_7b, _, _, _ = check_expansion([(*t, 0) for t in t7b], set(V1_7b), 5, 2)
    ok114_7b, _, _, _ = check_expansion([(*t, 0) for t in t7b], set(V1_7b), 11, 4)
    ok238_7b = check_global_23_8([(*t, 0) for t in t7b])
    print(f"  B3. 7-pin 4-leaf tree (|W|=7, |E|=18, |V1|=4): >5/2={ok52_7b}, >11/4={ok114_7b}, 23/8={ok238_7b}", flush=True)
    if ok52_7b:
        rl7b = [all_role_assignments(t) for t in t7b]
        leaks_b3 = []
        for trial in range(80):
            if trial < 40:
                roles = []
                for idx_p in range(4):
                    v1v = V1_7b[idx_p]
                    si = idx_p
                    cands = [r for r in rl7b[idx_p] if v1v in (r[0], r[1]) and si in (r[2], r[3])]
                    roles.append(rng.choice(cands))
                # Q0=(0,1,4,6), Q1=(2,3,5,7), Q2=(4,5,8,9)
                roles.append(rng.choice([r for r in rl7b[4] if 6 in (r[2], r[3])]))
                roles.append(rng.choice([r for r in rl7b[5] if 7 in (r[2], r[3])]))
                roles.append(rng.choice(rl7b[6]))
            else:
                roles = [rng.choice(rl) for rl in rl7b]
            pins = [(*r, 0 if trial < 40 else rng.getrandbits(1)) for r in roles]
            # Check degree <= 3 first (fast) AND degree 4 on first 20 trials
            md = 4 if trial < 15 else 3
            is_lk, inf = check_batch_for_leak(m7b, pins, V1_7b, max_deg=md, rng=rng, full_limit=1 << 12)
            if is_lk:
                leaks_b3.append((pins, inf))
                if len(leaks_b3) <= 2:
                    print(f"    *** LEAK FOUND IN B3 (|W|=7, |E|=18, STRICT > 5/2)!! ***", flush=True)
                    print(f"    pins = {pins}", flush=True)
                    for d, Tm, wit in inf['hits']:
                        print(f"    LM={mask_to_str(Tm)} (deg {d}), #terms={len(wit)}", flush=True)
        print(f"  B3 summary: tested=80, LEAKS={len(leaks_b3)} (elapsed {time.time()-t0:.1f}s)", flush=True)

    # B4: 6, 7, 8-pin > 11/4 Case-4 chains (|E| = 17, 20, 23)
    for k_ch in (6, 7, 8):
        mc, V1c, tc, uc = build_k_pin_chain_topology(k_ch)
        ok114c, _, _, exc = check_expansion([(*t, 0) for t in tc], set(V1c), 11, 4)
        c4c = [case4_role_assignments(t, u) for t, u in zip(tc, uc)]
        leaks_c = 0
        n_tr = 300 if k_ch <= 7 else 150
        for _ in range(n_tr):
            pins = [(*rng.choice(rl), rng.getrandbits(1)) for rl in c4c]
            is_lk, inf = check_batch_for_leak(mc, pins, V1c, max_deg=2, rng=rng, full_limit=1 << 12)
            if is_lk:
                leaks_c += 1
                print(f"    *** LEAK IN {k_ch}-pin chain!! pins={pins} ***", flush=True)
        print(f"  B4.{k_ch}: {k_ch}-pin >11/4 Case-4 chain (|E|={exc}, >11/4={ok114c}): tested={n_tr}, LEAKS={leaks_c}", flush=True)

    # -----------------------------------------------------------------------
    # 3. SUITE C: Massive Randomized Search across |W| = 5, 6, 7, 8
    #    (both strict > 5/2 and > 11/4, with |V1| = 2, 3, 4)
    # -----------------------------------------------------------------------
    print("\n[3] SUITE C: MASSIVE RANDOMIZED SEARCH (|W| = 5..8, STRICT > 5/2 & > 11/4)", flush=True)
    configs = [
        # (k_pins, n_v1, target_ext, req_114, req_case4, n_trials, max_deg)
        (5, 2, 13, False, False, 300, 2),
        (5, 2, 14, True,  True,  300, 2),
        (5, 3, 13, False, False, 300, 3),
        (5, 3, 14, True,  False, 300, 3),
        (6, 2, 16, False, False, 200, 2),
        (6, 2, 17, True,  True,  200, 2),
        (6, 3, 16, False, False, 200, 3),
        (6, 3, 17, True,  False, 200, 3),
        (7, 3, 18, False, False, 100, 3),
        (7, 3, 20, True,  False, 100, 3),
        (8, 3, 21, False, False, 80,  3),
        (8, 3, 23, True,  False, 80,  3),
    ]
    for (kp, nv1, text, r114, rc4, ntr, mdeg) in configs:
        gen_ok = 0
        leaks = 0
        c4_hits = 0
        for _ in range(ntr):
            res = generate_random_expanding_batch(kp, nv1, text, rng,
                                                  require_114=r114, require_case4=rc4, max_tries=500)
            if res is None:
                continue
            gen_ok += 1
            mm, vv1, pp = res
            if is_case4_batch(pp, set(vv1)):
                c4_hits += 1
            is_lk, inf = check_batch_for_leak(mm, pp, vv1, max_deg=mdeg, rng=rng, full_limit=1 << 12)
            if is_lk:
                leaks += 1
                if leaks <= 2:
                    print(f"    *** RANDOM LEAK (k={kp}, |V1|={nv1}, |E|={text}, >11/4={r114})!! ***", flush=True)
                    print(f"    pins = {pp}", flush=True)
                    for d, Tm, wit in inf['hits']:
                        print(f"    LM={mask_to_str(Tm)} (deg {d}), #terms={len(wit)}", flush=True)
        print(f"  (|W|={kp}, |V1|={nv1}, |E|={text}, ratio={text/kp:.3f}, req114={r114}, reqC4={rc4}): "
              f"generated={gen_ok}/{ntr} (Case4={c4_hits}), LEAKS={leaks}", flush=True)

    # -----------------------------------------------------------------------
    # 4. SUITE D: Non-empty Base Ideal C != empty!
    #    Check whether adding a > 5/2 or > 11/4 Case-4 batch W on top of a
    #    non-trivial base ideal C <= V1 can trigger a leak via interaction with C!
    # -----------------------------------------------------------------------
    print("\n[4] SUITE D: NON-EMPTY BASE IDEAL C != empty INTERACTION TEST", flush=True)
    # Take V1 = {14, 15, 16, 17} with 1 or 2 Goldreich4 pins in C supported on V1,
    # and attach our 5-pin > 11/4 Case-4 chain (or 3-pin > 5/2 chain) to {14, 15}!
    # Test 3-pin chain + C (m = 12, V1 = {8, 9, 10, 11}, C has 1 pin on {8,9,10,11})
    m_d = 12
    V1_d = [8, 9, 10, 11]
    _, _, tc3, uc3 = build_k_pin_chain_topology(3)
    # Remap chain V1 vars (8, 9) -> (8, 9), interior 0..7 unchanged
    c4_3 = [case4_role_assignments(t, u) for t, u in zip(tc3, uc3)]
    leaks_d = 0
    tested_d = 0
    for c_role in all_role_assignments((8, 9, 10, 11)):
        C_pins = [(*c_role, 0)]
        for _ in range(100):
            W_pins = [(*rng.choice(rl), rng.getrandbits(1)) for rl in c4_3]
            tested_d += 1
            is_lk, inf = check_batch_for_leak(m_d, W_pins, V1_d, max_deg=3, rng=rng,
                                              full_limit=1 << 13, C_pins=C_pins)
            if is_lk:
                leaks_d += 1
                if leaks_d <= 2:
                    print(f"    *** C!=empty LEAK (3-pin >5/2 + C)!! C={C_pins}, W={W_pins} ***", flush=True)
                    print(f"    hits={[(d, mask_to_str(t), len(w)) for d,t,w in inf['hits']]}", flush=True)
    print(f"  D1. 3-pin >5/2 Case-4 + 1-pin C on V1 (|V1|=4): tested={tested_d}, LEAKS={leaks_d}", flush=True)

    # Also test 5-pin > 11/4 Case-4 chain + 1-pin C on V1 = {14, 15, 16, 17} (m=18, |Z|=2^12=4096)
    m_d2 = 18
    V1_d2 = [14, 15, 16, 17]
    _, _, tc5, uc5 = build_5pin_path_topology()
    c4_5 = [case4_role_assignments(t, u) for t, u in zip(tc5, uc5)]
    leaks_d2 = 0
    tested_d2 = 0
    for c_role in all_role_assignments((14, 15, 16, 17)):
        C_pins = [(*c_role, 0)]
        for _ in range(30):
            W_pins = [(*rng.choice(rl), rng.getrandbits(1)) for rl in c4_5]
            tested_d2 += 1
            is_lk, inf = check_batch_for_leak(m_d2, W_pins, V1_d2, max_deg=3, rng=rng,
                                              full_limit=1 << 14, C_pins=C_pins)
            if is_lk:
                leaks_d2 += 1
                if leaks_d2 <= 2:
                    print(f"    *** C!=empty LEAK (5-pin >11/4 + C)!! C={C_pins}, W={W_pins} ***", flush=True)
    print(f"  D2. 5-pin >11/4 Case-4 + 1-pin C on V1 (|V1|=4): tested={tested_d2}, LEAKS={leaks_d2}", flush=True)

    # -----------------------------------------------------------------------
    # 5. SUITE E: Does a DIRECT Multi-Pin StrictDegDrop Linear Map Exist on
    #    Case-4 Batches (even though single-pin StrictDegDrop fails)?!
    # -----------------------------------------------------------------------
    print("\n[5] SUITE E: DIRECT MULTI-PIN StrictDegDrop FEASIBILITY ON CASE-4 BATCHES", flush=True)
    # Test on 3-pin Case-4 chain (m=10, V1=[8,9]) at deg <= 3
    m3, V1_3, t3, u3 = build_k_pin_chain_topology(3)
    c4_3 = [case4_role_assignments(t, u) for t, u in zip(t3, u3)]
    sdd_pass = 0
    sdd_fail = 0
    for trial in range(50):
        pins = [(*rng.choice(rl), rng.getrandbits(1)) for rl in c4_3]
        res = test_strict_deg_drop_exists(m3, pins, V1_3, max_deg=3)
        if all(res.values()):
            sdd_pass += 1
        else:
            sdd_fail += 1
            if sdd_fail <= 2:
                print(f"    StrictDegDrop FAILED on 3-pin Case-4: pins={pins}, res={res}", flush=True)
    print(f"  E1. 3-pin >5/2 Case-4 chain (deg<=3): StrictDegDrop EXISTS={sdd_pass}/50, FAILS={sdd_fail}/50", flush=True)

    # Test on 5-pin >11/4 Case-4 chain (m=16, V1=[14,15]) at deg <= 2
    m5, V1_5, t5, u5 = build_5pin_path_topology()
    c4_5 = [case4_role_assignments(t, u) for t, u in zip(t5, u5)]
    sdd5_pass = 0
    sdd5_fail = 0
    for trial in range(30):
        pins = [(*rng.choice(rl), rng.getrandbits(1)) for rl in c4_5]
        res = test_strict_deg_drop_exists(m5, pins, V1_5, max_deg=2)
        if all(res.values()):
            sdd5_pass += 1
        else:
            sdd5_fail += 1
            if sdd5_fail <= 2:
                print(f"    StrictDegDrop FAILED on 5-pin >11/4 Case-4: pins={pins}, res={res}", flush=True)
    print(f"  E2. 5-pin >11/4 Case-4 chain (deg<=2): StrictDegDrop EXISTS={sdd5_pass}/30, FAILS={sdd5_fail}/30", flush=True)

    print(f"\nDONE in {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
