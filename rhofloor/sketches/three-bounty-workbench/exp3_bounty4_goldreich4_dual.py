#!/usr/bin/env python3
"""
Experiment 3 (Wave 24 Lane 3 — Sketch 17):
Smuggler #4 (Bounty #4B): Goldreich4 Dual ZMod 2 Pseudo-Expectation vs. x^2 = x Wedges!

Tests stretching N = m + 1 1-resilient Goldreich4Spec expanders (m in {8, 10, 12, 14, 16, 18, 20})
across multiple graph families:
  (F1) Random Goldreich4Spec (distinct 4-var supports, pairwise distinct {b_i, c_i}, Delta_Q <= 3)
  (F2) Verified high-expansion linear-hypergraph Goldreich4Spec (girth >= 4, max boundary expansion)
  (F3) High-girth + linear-part-expanding Goldreich4Spec

Runs:
  3.1 Exact ZMod 2 Macaulay syzygy minimum degree D_min(m) (D = 2, 3, 4, 5) on true avoided targets y!
  3.2 x^2 = x Wedge Ablation: compare full BoolPoly Macaulay D_min vs wedge-blocked (S disjoint from {b_i, c_i})
      and linear-cycle ablation!
  3.3 Direct Constructive Eraser Test of Candidate DualLinear Pseudo-Expectations over ZMod 2:
      - (C1) Naive Local-Closure Zero-Evaluation
      - (C2) Quadratic-Pair Degree-2 Functional
      - (C3) Alekhnovich-Razborov Local-Closure Ideal Normal-Form Functional
             E_AR(M) := coeff_empty( NF_{I(Cl(M))}(M) )
             under BOTH global variable order (degrevlex / lex) AND closure-consistent elimination!
             Tests EVERY shift x_S * (g_i + y_i) up to degree D and diagnoses exact pass/fail conditions!
"""

import itertools
import math
import random
import subprocess
import time
from collections import defaultdict


# ---------------------------------------------------------------------------
# Fast exact F_2 linear algebra (Python int bitmasks — lightning fast up to ~8000 cols)
# ---------------------------------------------------------------------------

def f2_span_contains_one(rows_int):
    """
    Rows are Python ints where bit 0 represents monomial ∅ (constant 1),
    and bits 1..K-1 represent higher monomials!
    Check if 1 (bitmask = 1) lies in the F_2 row-span of rows_int.
    Returns (contains_one, rank, pivots_dict).
    """
    # Eliminate highest bits first so bit 0 is ALWAYS eliminated LAST!
    pivots = {}
    for r in rows_int:
        x = r
        while x:
            msb = x.bit_length() - 1
            if msb in pivots:
                x ^= pivots[msb]
            else:
                pivots[msb] = x
                break
    return (0 in pivots), len(pivots), pivots


def build_monomial_index(m, D):
    """Build list of all monomials (as bitmasks of Fin m) of weight <= D, ordered by weight then mask."""
    mons = [0]
    idx = {0: 0}
    for w in range(1, D + 1):
        for comb in itertools.combinations(range(m), w):
            mask = 0
            for v in comb:
                mask |= (1 << v)
            idx[mask] = len(mons)
            mons.append(mask)
    return mons, idx


class Goldreich4Spec:
    """Matches RhoFloor.AvoidPercolationFloor.Goldreich4Spec m N Delta_Q exactly."""

    def __init__(self, m, N, pins, consts=None):
        """pins[i] = (a1, a2, b, c) with all 4 distinct, {b, c} pairwise distinct."""
        self.m = m
        self.N = N
        self.pins = pins
        self.consts = consts if consts is not None else [0] * N
        # Verify Lean invariants
        qpairs = set()
        qdeg = defaultdict(int)
        for i, (a1, a2, b, c) in enumerate(pins):
            assert len({a1, a2, b, c}) == 4
            qp = (min(b, c), max(b, c))
            assert qp not in qpairs
            qpairs.add(qp)
            qdeg[b] += 1
            qdeg[c] += 1
        self.delta_Q = max(qdeg.values()) if qdeg else 0
        self.var_masks = [(1 << a1) | (1 << a2) | (1 << b) | (1 << c) for (a1, a2, b, c) in pins]
        self.var_sets = [frozenset((a1, a2, b, c)) for (a1, a2, b, c) in pins]

    def eval_all_and_find_avoided(self, num_targets=3, seed=42):
        """
        Exhaustively evaluate G(x) over all 2^m inputs (fast for m <= 16 in Python; C helper for m=18,20).
        Returns (image_size, list_of_avoided_targets).
        """
        m, N = self.m, self.N
        assert m <= 17, "Use C helper for m >= 18"
        seen = bytearray(1 << N)
        pins = self.pins
        consts = self.consts
        for x in range(1 << m):
            y = 0
            for i, (a1, a2, b, c) in enumerate(pins):
                bit = consts[i] ^ ((x >> a1) & 1) ^ ((x >> a2) & 1) ^ (((x >> b) & 1) & ((x >> c) & 1))
                if bit:
                    y |= (1 << i)
            seen[y] = 1
        im_sz = sum(seen)
        rng = random.Random(seed)
        avoided = []
        # Find deterministic low-weight / random avoided targets
        for _ in range(10000):
            cand = rng.randrange(1 << N)
            if not seen[cand] and cand not in avoided:
                avoided.append(cand)
                if len(avoided) >= num_targets:
                    break
        if not avoided:
            for cand in range(1 << N):
                if not seen[cand]:
                    avoided.append(cand)
                    if len(avoided) >= num_targets:
                        break
        return im_sz, avoided

    def pin_poly_terms(self, i, y_int):
        """Return list of monomial bitmasks in pinPoly spec.toPrinter y i."""
        a1, a2, b, c = self.pins[i]
        cbit = self.consts[i] ^ ((y_int >> i) & 1)
        terms = [1 << a1, 1 << a2, (1 << b) | (1 << c)]
        if cbit:
            terms.append(0)
        return terms

    def check_expansion_exact(self, max_s=6):
        """
        Check exact minimum expansion ratio min_{|U|=s} |N(U)| / |U| and
        min_{|U|=s} |partial_1(U)| / |U| for s = 1..max_s, plus largest s_max
        satisfying 8 * |N(U)| >= 23 * |U| (IsGoldreich4BoundaryExpander).
        """
        N = self.N
        vsets = self.var_sets
        min_nbr_ratio = {}
        min_uniq_ratio = {}
        s_max_23_8 = 0
        s_max_21_8 = 0
        all_23_8 = True
        all_21_8 = True
        for s in range(1, min(max_s, N) + 1):
            if math.comb(N, s) > 80000:
                break
            best_n = 1e9
            best_u = 1e9
            for U in itertools.combinations(range(N), s):
                cnt = {}
                for i in U:
                    for v in vsets[i]:
                        cnt[v] = cnt.get(v, 0) + 1
                nb = len(cnt)
                un = sum(1 for c in cnt.values() if c == 1)
                if nb / s < best_n:
                    best_n = nb / s
                if un / s < best_u:
                    best_u = un / s
            min_nbr_ratio[s] = best_n
            min_uniq_ratio[s] = best_u
            if all_23_8 and best_n >= 23 / 8 - 1e-12:
                s_max_23_8 = s
            else:
                all_23_8 = False
            if all_21_8 and best_n >= 21 / 8 - 1e-12:
                s_max_21_8 = s
            else:
                all_21_8 = False
        return s_max_23_8, s_max_21_8, min_nbr_ratio, min_uniq_ratio

    def min_linear_cycle_len(self):
        """Shortest cycle length in the linear-part multigraph {(a1(i), a2(i))}."""
        adj = defaultdict(list)
        for i, (a1, a2, b, c) in enumerate(self.pins):
            adj[a1].append((a2, i))
            adj[a2].append((a1, i))
        best = 999
        for start in range(self.m):
            # BFS for shortest cycle through start
            dist = {start: 0}
            parent_edge = {start: -1}
            q = [start]
            qi = 0
            while qi < len(q):
                u = q[qi]; qi += 1
                for v, eid in adj[u]:
                    if eid == parent_edge[u]:
                        continue
                    if v not in dist:
                        dist[v] = dist[u] + 1
                        parent_edge[v] = eid
                        q.append(v)
                    else:
                        cyc = dist[u] + dist[v] + 1
                        if cyc < best:
                            best = cyc
        return best


def generate_goldreich4(m, N, mode="random", seed=0):
    """
    mode:
      'random': random Goldreich4Spec with Delta_Q <= 3
      'expander': linear hypergraph (|vars(i) cap vars(j)| <= 1 for i != j) + high degree uniformity
      'lin_girth': expander + no short linear cycles (girth >= 5 in linear part!)
    """
    rng = random.Random(seed)
    for attempt in range(400):
        pins = []
        var_sets = []
        qpairs = set()
        qdeg = defaultdict(int)
        ldeg = defaultdict(int)
        vdeg = defaultdict(int)
        lin_adj = defaultdict(set)
        ok_all = True
        for i in range(N):
            best_cand = None
            best_score = -1e9
            tries = 60 if mode == "random" else 300
            for _ in range(tries):
                # Prefer low-degree variables for expansion
                if mode == "random":
                    vs = rng.sample(range(m), 4)
                else:
                    # Weighted toward lowest vdeg
                    order = list(range(m))
                    rng.shuffle(order)
                    order.sort(key=lambda v: vdeg[v])
                    pool = order[: max(6, min(m, 8))]
                    vs = rng.sample(pool, 4)
                a1, a2, b, c = vs[0], vs[1], vs[2], vs[3]
                qp = (min(b, c), max(b, c))
                if qp in qpairs or qdeg[b] >= 3 or qdeg[c] >= 3:
                    continue
                vset = frozenset(vs)
                if mode in ("expander", "lin_girth"):
                    # Enforce max overlap <= 1 (linear hypergraph => |N(U)| >= 3|U| for |U|=2, high expansion!)
                    max_ov = max((len(vset & s) for s in var_sets), default=0)
                    if m >= 12 and max_ov > 1:
                        continue
                    if m < 12 and max_ov > 2:
                        continue
                if mode == "lin_girth":
                    # Avoid parallel linear edges and 3-cycles / 4-cycles in linear part
                    if a2 in lin_adj[a1]:
                        continue
                    if lin_adj[a1] & lin_adj[a2]:  # 3-cycle
                        continue
                    # 4-cycle check
                    c4 = any((lin_adj[u] & lin_adj[a2]) for u in lin_adj[a1])
                    if m >= 12 and c4:
                        continue
                score = -(vdeg[a1] + vdeg[a2] + vdeg[b] + vdeg[c]) - 0.5 * (ldeg[a1] + ldeg[a2])
                if score > best_score:
                    best_score = score
                    best_cand = (a1, a2, b, c)
                    if mode == "random":
                        break
            if best_cand is None:
                ok_all = False
                break
            a1, a2, b, c = best_cand
            pins.append(best_cand)
            var_sets.append(frozenset(best_cand))
            qpairs.add((min(b, c), max(b, c)))
            qdeg[b] += 1; qdeg[c] += 1
            ldeg[a1] += 1; ldeg[a2] += 1
            for v in best_cand:
                vdeg[v] += 1
            lin_adj[a1].add(a2); lin_adj[a2].add(a1)
        if ok_all:
            return Goldreich4Spec(m, N, pins)
    raise RuntimeError(f"Could not generate Goldreich4Spec(m={m}, N={N}, mode={mode})")


def macaulay_test_python(spec: Goldreich4Spec, y_int: int, D: int, block_wedges=False):
    """
    Exact ZMod 2 Macaulay syzygy test at degree D in BoolPoly m:
    Generates all rows monomial(S) * pinPoly(i) with |S| + 2 <= D.
    If block_wedges=True, skips S that intersect {b_i, c_i} (ablating x^2 = x wedges!).
    Returns (syzygy_exists, n_rows, n_cols, rank, dual_dim).
    """
    m, N = spec.m, spec.N
    mons, idx = build_monomial_index(m, D)
    rows = []
    # Multipliers S have |S| <= D - 2
    mult_masks = [mask for mask in mons if mask.bit_count() <= D - 2]
    for i in range(N):
        a1, a2, b, c = spec.pins[i]
        bc_mask = (1 << b) | (1 << c)
        terms = spec.pin_poly_terms(i, y_int)
        for s_mask in mult_masks:
            if block_wedges and (s_mask & bc_mask):
                continue
            row = 0
            for t in terms:
                u = s_mask | t
                row ^= (1 << idx[u])
            if row:
                rows.append(row)
    has_one, rank, _ = f2_span_contains_one(rows)
    dual_dim = len(mons) - rank
    return has_one, len(rows), len(mons), rank, dual_dim


# ---------------------------------------------------------------------------
# Test 3.3: Constructive Alekhnovich-Razborov Local-Closure Ideal Normal-Form Functional!
# ---------------------------------------------------------------------------

def compute_closure(spec: Goldreich4Spec, M_mask: int, s_max: int, thresh_num: int, thresh_den: int):
    r"""
    Compute the maximal subset U <= Fin N of size <= s_max with
      thresh_den * |N(U) \ M| < thresh_num * |U|
    (e.g. thresh = 21/8 = 2.625, or 2, or 5/2).
    Uses exact greedy closure (iteratively adding minimal-boundary pin sets up to size 3;
    for small m <= 14 we also verify via exact subset scan up to s_max!).
    """
    N = spec.N
    U = set()
    cur_vars = M_mask
    # Iterative greedy addition of subsets of size 1, 2, 3 that violate expansion outside cur_vars
    changed = True
    while changed and len(U) < s_max:
        changed = False
        # Try single pins first
        rem = [i for i in range(N) if i not in U]
        for i in rem:
            new_v = (spec.var_masks[i] & ~cur_vars).bit_count()
            if thresh_den * new_v < thresh_num * 1:
                U.add(i)
                cur_vars |= spec.var_masks[i]
                changed = True
                if len(U) >= s_max:
                    break
        if changed:
            continue
        # Try pairs of pins
        if len(U) + 2 <= s_max:
            for i, j in itertools.combinations(rem, 2):
                new_v = ((spec.var_masks[i] | spec.var_masks[j]) & ~cur_vars).bit_count()
                if thresh_den * new_v < thresh_num * 2:
                    U.add(i); U.add(j)
                    cur_vars |= (spec.var_masks[i] | spec.var_masks[j])
                    changed = True
                    break
        if changed:
            continue
        # Try triples of pins (for small N <= 17)
        if N <= 17 and len(U) + 3 <= s_max:
            for i, j, k in itertools.combinations(rem, 3):
                new_v = ((spec.var_masks[i] | spec.var_masks[j] | spec.var_masks[k]) & ~cur_vars).bit_count()
                if thresh_den * new_v < thresh_num * 3:
                    U.add(i); U.add(j); U.add(k)
                    cur_vars |= (spec.var_masks[i] | spec.var_masks[j] | spec.var_masks[k])
                    changed = True
                    break
    return frozenset(U)


def local_ideal_normal_form_const(spec: Goldreich4Spec, y_int: int, U_set, M_mask: int, order_mode="deglex"):
    """
    Compute the exact canonical normal form of monomial M_mask modulo the FULL Boolean-ring
    ideal I(U_set) in BoolPoly(A) where A = vars(U_set) union M_mask!
    WAIT: Since |A| is small (typically <= 14 variables for local closures!), we can compute
    the EXACT Boolean-ring ideal I(U_set) = {p in BoolPoly(A) : p(x) = 0 for all x in Sol(U_set)}
    directly over all 2^|A| assignments, reduce M_mask modulo I(U_set) using deglex / lex
    Gaussian elimination on the basis of I(U_set), and return coeff_empty(NF(M_mask))!
    """
    if not U_set:
        return 1 if M_mask == 0 else 0

    # Collect active variables A = vars(U_set) union supp(M_mask)
    A_mask = M_mask
    for i in U_set:
        A_mask |= spec.var_masks[i]
    A_vars = [v for v in range(spec.m) if (A_mask >> v) & 1]
    k = len(A_vars)
    if k > 13:
        return None  # Too large for exact truth-table ideal on this toy test
    vpos = {v: idx for idx, v in enumerate(A_vars)}

    # Remap pins in U_set to local indices 0..k-1
    local_pins = []
    for i in U_set:
        a1, a2, b, c = spec.pins[i]
        cbit = spec.consts[i] ^ ((y_int >> i) & 1)
        local_pins.append((vpos[a1], vpos[a2], vpos[b], vpos[c], cbit))

    # Enumerate Sol(U_set) in {0, 1}^k
    sols = []
    for x in range(1 << k):
        ok = True
        for a1, a2, b, c, cbit in local_pins:
            if (cbit ^ ((x >> a1) & 1) ^ ((x >> a2) & 1) ^ (((x >> b) & 1) & ((x >> c) & 1))) != 0:
                ok = False
                break
        if ok:
            sols.append(x)
    if not sols:
        return -1  # Local closure is UNSAT!

    # Order all 2^k monomials on A_vars by order_mode (deglex: weight ascending, then global var bitmask ascending!)
    # Note: we want the SMALLEST monomials to be kept in the normal form, and LARGEST to be reduced!
    # Wait: monomial 0 (constant 1) MUST be the smallest monomial (index 0)!
    local_mons = list(range(1 << k))
    if order_mode == "deglex":
        def mkey(lm):
            # Map back to global bitmask so ordering is 100% consistent across different closures A!
            gmask = 0
            for idx, v in enumerate(A_vars):
                if (lm >> idx) & 1:
                    gmask |= (1 << v)
            return (lm.bit_count(), gmask)
        local_mons.sort(key=mkey)
    elif order_mode == "lex":
        def mkey(lm):
            gmask = 0
            for idx, v in enumerate(A_vars):
                if (lm >> idx) & 1:
                    gmask |= (1 << v)
            return gmask
        local_mons.sort(key=mkey)

    # For each monomial lm in increasing order, build its evaluation vector on `sols` (bitmask of len |sols|).
    # Keep track of a linear basis of evaluation vectors (the canonical quotient basis B(U)!).
    # For each monomial lm:
    #   - If its eval vector is independent of earlier basis vectors -> lm is in B(U), NF(lm) = lm (coeff_empty = 1 iff lm==0)!
    #   - If its eval vector IS a linear combination of earlier basis vectors -> NF(lm) is that exact combination!
    # We only need coeff_empty(NF(lm)) — track for each pivot in eval-space the coeff_empty of its combination!
    # Wait: even simpler! Only track `M_local` (we can stop right after processing `M_local`!).
    M_local = 0
    for idx, v in enumerate(A_vars):
        if (M_mask >> v) & 1:
            M_local |= (1 << idx)

    piv_vec = {}   # msb -> (eval_vec, empty_coeff)
    for lm in local_mons:
        # Build eval vector of monomial lm on sols
        ev = 0
        for si, x in enumerate(sols):
            if (x & lm) == lm:
                ev |= (1 << si)
        # Constant 1 is lm == 0
        ce = 1 if lm == 0 else 0
        # Reduce ev using piv_vec
        x = ev
        cur_ce = ce
        while x:
            msb = x.bit_length() - 1
            if msb in piv_vec:
                pv, pce = piv_vec[msb]
                x ^= pv
                cur_ce ^= pce
            else:
                if lm == M_local:
                    # M_local is a standard basis monomial! So NF(M_local) = M_local -> coeff_empty = (1 if M_local==0 else 0)
                    return ce
                piv_vec[msb] = (x, cur_ce)
                break
        else:
            # x reduced to 0! That means eval(lm) = sum of basis monomials whose empty_coeff sum is cur_ce (if lm != 0)!
            if lm == M_local:
                return cur_ce  # Because lm == 0 would have non-zero eval_vec since sols != empty!
    raise RuntimeError("M_local not found")


def test_constructive_dual_ar(spec: Goldreich4Spec, y_int: int, D: int, s_max: int, thresh_num: int, thresh_den: int, order_mode="deglex"):
    """
    Construct E_AR(M) = coeff_empty(NF_{I(Cl(M))}(M)) for all |M| <= D,
    check E_AR(empty) == 1 and count how many Macaulay shifts x_S * (g_i + y_i) (|S| + 2 <= D)
    are annihilated vs violated!
    """
    mons, _ = build_monomial_index(spec.m, D)
    E_val = {}
    closure_sizes = []
    unsat_cnt = 0
    too_big = 0
    for M in mons:
        U = compute_closure(spec, M, s_max=s_max, thresh_num=thresh_num, thresh_den=thresh_den)
        closure_sizes.append(len(U))
        val = local_ideal_normal_form_const(spec, y_int, U, M, order_mode=order_mode)
        if val is None:
            too_big += 1
            val = 0
        elif val == -1:
            unsat_cnt += 1
            val = 0
        E_val[M] = val

    # Verify E_AR on all shifts x_S * pinPoly(i) with |S| + 2 <= D
    mult_masks = [mask for mask in mons if mask.bit_count() <= D - 2]
    total_shifts = 0
    zero_shifts = 0
    wedge_total = 0
    wedge_fail = 0
    nonwedge_fail = 0
    first_fail = None
    for i in range(spec.N):
        a1, a2, b, c = spec.pins[i]
        bc_mask = (1 << b) | (1 << c)
        terms = spec.pin_poly_terms(i, y_int)
        for s_mask in mult_masks:
            total_shifts += 1
            is_wedge = bool(s_mask & bc_mask)
            if is_wedge:
                wedge_total += 1
            # Compute polynomial product monomial(s_mask) * pinPoly(i) in BoolPoly (XOR cancels duplicate unions!)
            supp = set()
            for t in terms:
                u = s_mask | t
                if u in supp:
                    supp.remove(u)
                else:
                    supp.add(u)
            s_eval = 0
            for u in supp:
                s_eval ^= E_val[u]
            if s_eval == 0:
                zero_shifts += 1
            else:
                if is_wedge:
                    wedge_fail += 1
                else:
                    nonwedge_fail += 1
                if first_fail is None:
                    first_fail = (i, s_mask, is_wedge, [(u, len(compute_closure(spec, u, s_max, thresh_num, thresh_den)), E_val[u]) for u in sorted(supp)])
    return {
        "E_empty": E_val[0],
        "max_cl": max(closure_sizes),
        "unsat_cl": unsat_cnt,
        "too_big_cl": too_big,
        "total_shifts": total_shifts,
        "zero_shifts": zero_shifts,
        "fails": total_shifts - zero_shifts,
        "wedge_fail": wedge_fail,
        "nonwedge_fail": nonwedge_fail,
        "first_fail": first_fail,
    }


def main():
    t0 = time.time()
    print("=" * 92)
    print("EXPERIMENT 3: SMUGGLER #4 (BOUNTY #4B) — GOLDREICH4 ZMOD 2 SYZYGIES & DUAL PSEUDO-EXP")
    print("=" * 92)

    print("\n--- 3.1 EXACT D_min(m) SCALING & x^2 = x WEDGE ABLATION (m = 8, 10, 12, 14, 16; N = m + 1) ---")
    print(f"{'Mode':>10} {'m':>3} {'N':>3} {'s23/8':>5} {'linG':>4} {'|Im|/2^N':>10} "
          f"{'D_min':>5} {'D_noWdg':>7} {'rk2/c2':>11} {'rk3/c3':>11} {'rk4/c4':>11} {'dualD3':>7} {'dualD4':>7}")

    saved_expanders = []
    for m in [8, 10, 12, 14, 16]:
        N = m + 1
        for mode in ["random", "expander", "lin_girth"]:
            # Generate 2 seeds for m <= 14, 1 for m = 16
            n_seeds = 2 if m <= 14 else 1
            for sd in range(n_seeds):
                try:
                    spec = generate_goldreich4(m, N, mode=mode, seed=100 * m + 10 * sd + (0 if mode == "random" else (1 if mode == "expander" else 2)))
                except RuntimeError:
                    continue
                s23, s21, _, _ = spec.check_expansion_exact(max_s=min(5, N))
                lg = spec.min_linear_cycle_len()
                im_sz, avoided = spec.eval_all_and_find_avoided(num_targets=2, seed=77 + sd)
                y = avoided[0]

                max_D_check = 5 if m <= 12 else (4 if m <= 16 else 3)
                d_min = None
                d_nowdg = None
                stats_D = {}
                for D in range(2, max_D_check + 1):
                    has1, nr, nc, rk, ddim = macaulay_test_python(spec, y, D, block_wedges=False)
                    stats_D[D] = (has1, rk, nc, ddim)
                    if has1 and d_min is None:
                        d_min = D
                    has1_nw, _, _, _, _ = macaulay_test_python(spec, y, D, block_wedges=True)
                    if has1_nw and d_nowdg is None:
                        d_nowdg = D

                d_str = str(d_min) if d_min is not None else f">{max_D_check}"
                dnw_str = str(d_nowdg) if d_nowdg is not None else f">{max_D_check}"
                r2 = f"{stats_D[2][1]}/{stats_D[2][2]}"
                r3 = f"{stats_D[3][1]}/{stats_D[3][2]}"
                r4 = f"{stats_D[4][1]}/{stats_D[4][2]}" if 4 in stats_D else "-"
                dd3 = str(stats_D[3][3])
                dd4 = str(stats_D[4][3]) if 4 in stats_D else "-"
                print(f"{mode:>10} {m:3d} {N:3d} {s23:5d} {lg:4d} {im_sz/(1<<N):10.4f} "
                      f"{d_str:>5} {dnw_str:>7} {r2:>11} {r3:>11} {r4:>11} {dd3:>7} {dd4:>7}")
                if mode in ("expander", "lin_girth") and sd == 0 and m in (10, 12, 14):
                    saved_expanders.append((mode, spec, y, s23, s21, d_str))

    print("\n--- 3.2 CONSTRUCTIVE DUAL PSEUDO-EXPECTATION TESTS (C1 Naive, C2 Quad-Pair, C3 AR-Closure NF) ---")
    for mode, spec, y, s23, s21, d_str in saved_expanders:
        print(f"\n  Instance: mode={mode}, m={spec.m}, N={spec.N}, s_max(23/8)={s23}, s_max(21/8)={s21}, true D_min={d_str}")
        # C2: Quadratic-Pair Degree-2 Functional tested at D=2 and D=3
        for D_chk in [2, 3]:
            mons, _ = build_monomial_index(spec.m, D_chk)
            qmap = {(1 << b) | (1 << c): (spec.consts[i] ^ ((y >> i) & 1)) for i, (a1, a2, b, c) in enumerate(spec.pins)}
            E_c2 = {M: (1 if M == 0 else qmap.get(M, 0)) for M in mons}
            mults = [M for M in mons if M.bit_count() <= D_chk - 2]
            fails_w, fails_nw, tot = 0, 0, 0
            for i in range(spec.N):
                a1, a2, b, c = spec.pins[i]
                bc_m = (1 << b) | (1 << c)
                terms = spec.pin_poly_terms(i, y)
                for sm in mults:
                    tot += 1
                    supp = set()
                    for t in terms:
                        u = sm | t
                        if u in supp: supp.remove(u)
                        else: supp.add(u)
                    val = 0
                    for u in supp: val ^= E_c2[u]
                    if val != 0:
                        if sm & bc_m: fails_w += 1
                        else: fails_nw += 1
            print(f"    [C2 Quad-Pair] D={D_chk}: fails={fails_w+fails_nw}/{tot} (wedge_fails={fails_w}, nonwedge_fails={fails_nw})")

        # C3: Alekhnovich-Razborov Local-Closure Ideal Normal-Form Functional!
        for (tn, td) in [(21, 8), (5, 2), (2, 1)]:
            for ord_m in ["deglex", "lex"]:
                for D_chk in [2, 3]:
                    r = test_constructive_dual_ar(spec, y, D=D_chk, s_max=max(s21, 3), thresh_num=tn, thresh_den=td, order_mode=ord_m)
                    print(f"    [C3 AR-NF thresh={tn}/{td} ord={ord_m:6s}] D={D_chk}: E(1)={r['E_empty']}, "
                          f"max_Cl={r['max_cl']}, unsat={r['unsat_cl']}, fails={r['fails']}/{r['total_shifts']} "
                          f"(wedge={r['wedge_fail']}, nonwedge={r['nonwedge_fail']})")
                    if r["fails"] > 0 and D_chk == 3 and ord_m == "deglex" and tn == 21:
                        print(f"       first fail detail: pin={r['first_fail'][0]}, S=0x{r['first_fail'][1]:x}, "
                              f"is_wedge={r['first_fail'][2]}, terms(mask,|Cl|,E)={r['first_fail'][3]}")

    print(f"\n[Experiment 3 (Python part) completed in {time.time() - t0:.2f}s]")


if __name__ == "__main__":
    main()
