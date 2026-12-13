#!/usr/bin/env python3
r"""
Track 5 — Eraser Test A: Watching 4D Ghosts (x_i^2 = x_i) in Action in Proof Complexity
=======================================================================================
Compares easy (`Tseitin(K_4)`) vs hard (`Count_3^4`, `PHP_2^3`, `LinPHP_2^3`,
`Goldreich4(m=5,6)`, `Tseitin(K_3) o AND_2`) unsatisfiable formulas over F_2 across
three lenses:

  Part A1: Formal Ideal F_2[x] (NO x_i^2 = x_i ghosts) vs Boolean Ideal F_2[x]/<x_i^2 + x_i>
           — exact minimal Nullstellensatz (NS) degree, plus detection of 4D "ghost roots"
           in F_4^n proving formal refutation is IMPOSSIBLE without x_i^2 = x_i!

  Part A2: Exact 4D Ghost Anatomy + Paul's "1mm Floor-Lift" Dual-Number Probe
           — expands sum_j q_j(x) f_j(x) FORMALLY in F_2[x] to measure the exact ghost
           polynomial G_proof(x) = sum_j q_j(x) f_j(x) - 1 in <x_i^2 + x_i>, AND lifts
           1mm off the Boolean floor into F_2[eps]/(eps^2) (x_i = b_i + eps_i) so every
           invisible ghost x_i^2 + x_i lights up as eps_i!

  Part A3: Strictly Syntactic 5-Rule General-DAG Res(⊕) vs Variable-Only DAG vs PC Monomials
           — prunes to exact reachable DAG, verifies every step strictly syntactically
           (ZERO semantic weakening!), compares syntactic width compression against the
           exact AffineRankAdversary floor (k - 1 <= max_affine_rank) & parity cross-cut,
           and demonstrates the exact 2^w PC monomial-explosion escape!

Lightweight, single-threaded, pure Python stdlib (< 15 seconds).
"""

from __future__ import annotations
import itertools
import json
import os
import time
from typing import Dict, List, Optional, Sequence, Set, Tuple


# ============================================================================
# 1. Exact Multivariate Polynomial Arithmetic over F_2 (Formal & Boolean)
# ============================================================================
FormalMon = Tuple[Tuple[int, int], ...]
FormalPoly = Set[FormalMon]
BoolPoly = Set[int]


def fpoly_add(a: FormalPoly, b: FormalPoly) -> FormalPoly:
    return a ^ b


def fmon_mul(m1: FormalMon, m2: FormalMon) -> FormalMon:
    d: Dict[int, int] = dict(m1)
    for v, e in m2:
        d[v] = d.get(v, 0) + e
    return tuple(sorted(d.items()))


def fmon_deg(m: FormalMon) -> int:
    return sum(e for _, e in m)


def fmon_max_ind_deg(m: FormalMon) -> int:
    return max((e for _, e in m), default=0)


def fpoly_mul(a: FormalPoly, b: FormalPoly) -> FormalPoly:
    res: FormalPoly = set()
    for m1 in a:
        for m2 in b:
            m = fmon_mul(m1, m2)
            if m in res:
                res.remove(m)
            else:
                res.add(m)
    return res


def bpoly_to_fpoly(bp: BoolPoly) -> FormalPoly:
    out: FormalPoly = set()
    for mask in bp:
        terms = []
        v = 0
        m = mask
        while m:
            if m & 1:
                terms.append((v, 1))
            m >>= 1
            v += 1
        out.add(tuple(terms))
    return out


def fpoly_reduce_bool(fp: FormalPoly) -> BoolPoly:
    out: BoolPoly = set()
    for m in fp:
        mask = 0
        for v, _ in m:
            mask |= (1 << v)
        if mask in out:
            out.remove(mask)
        else:
            out.add(mask)
    return out


def fpoly_partial_deriv(fp: FormalPoly, var: int) -> FormalPoly:
    """Exact formal partial derivative d/dx_var over F_2[x] (kills even exponents)."""
    out: FormalPoly = set()
    for m in fp:
        for idx, (v, e) in enumerate(m):
            if v == var:
                if e % 2 == 1:
                    if e == 1:
                        nm = m[:idx] + m[idx + 1 :]
                    else:
                        nm = m[:idx] + ((v, e - 1),) + m[idx + 1 :]
                    if nm in out:
                        out.remove(nm)
                    else:
                        out.add(nm)
                break
    return out


def bpoly_mul(a: BoolPoly, b: BoolPoly) -> BoolPoly:
    res: BoolPoly = set()
    for m1 in a:
        for m2 in b:
            m = m1 | m2
            if m in res:
                res.remove(m)
            else:
                res.add(m)
    return res


def bpoly_deg(bp: BoolPoly) -> int:
    return max((m.bit_count() for m in bp), default=-1)


def bpoly_eval_f2(bp: BoolPoly, assign: int) -> int:
    val = 0
    for m in bp:
        if (assign & m) == m:
            val ^= 1
    return val


# ============================================================================
# 2. Finite Field F_4 for Detecting 4D "Ghost Roots"
# ============================================================================
F4_MUL = [
    [0, 0, 0, 0],
    [0, 1, 2, 3],
    [0, 2, 3, 1],
    [0, 3, 1, 2],
]


def eval_bpoly_f4(bp: BoolPoly, vec: Tuple[int, ...]) -> int:
    acc = 0
    for mask in bp:
        term = 1
        m = mask
        v = 0
        while m:
            if m & 1:
                term = F4_MUL[term][vec[v]]
                if term == 0:
                    break
            m >>= 1
            v += 1
        acc ^= term
    return acc


def find_f4_ghost_root(n: int, axioms: List[BoolPoly]) -> Optional[Tuple[int, ...]]:
    if n > 8:
        return None
    for vec in itertools.product((0, 1, 2, 3), repeat=n):
        if all(x in (0, 1) for x in vec):
            continue
        ok = True
        for ax in axioms:
            if eval_bpoly_f4(ax, vec) != 0:
                ok = False
                break
        if ok:
            return vec
    return None


# ============================================================================
# 3. Exact F_2 Linear Solver (Formal & Boolean Nullstellensatz)
# ============================================================================

def solve_f2_linear(rows_masks: List[int], target_mask: int) -> Optional[int]:
    basis: Dict[int, Tuple[int, int]] = {}
    for idx, row in enumerate(rows_masks):
        cur = row
        combo = 1 << idx
        while cur:
            piv = cur.bit_length() - 1
            if piv in basis:
                brow, bcombo = basis[piv]
                cur ^= brow
                combo ^= bcombo
            else:
                basis[piv] = (cur, combo)
                break

    cur = target_mask
    sol = 0
    while cur:
        piv = cur.bit_length() - 1
        if piv in basis:
            brow, bcombo = basis[piv]
            cur ^= brow
            sol ^= bcombo
        else:
            return None
    return sol


def enum_bool_monomials_up_to(n: int, deg: int) -> List[int]:
    mons = [0]
    for d in range(1, min(n, deg) + 1):
        for comb in itertools.combinations(range(n), d):
            m = 0
            for v in comb:
                m |= (1 << v)
            mons.append(m)
    return mons


def enum_formal_monomials_up_to(n: int, deg: int) -> List[FormalMon]:
    mons: List[FormalMon] = [()]
    def rec(start: int, rem: int, cur: List[Tuple[int, int]]):
        if rem == 0:
            return
        for v in range(start, n):
            for e in range(1, rem + 1):
                cur.append((v, e))
                mons.append(tuple(cur))
                rec(v + 1, rem - e, cur)
                cur.pop()
    rec(0, deg, [])
    return mons


def find_min_bool_ns(n: int, axioms: List[BoolPoly], max_deg: int) -> Tuple[Optional[int], Optional[List[BoolPoly]]]:
    ax_degs = [bpoly_deg(f) for f in axioms]
    for D in range(1, max_deg + 1):
        all_mons = enum_bool_monomials_up_to(n, D)
        mon_to_bit = {m: i for i, m in enumerate(all_mons)}
        rows: List[int] = []
        meta: List[Tuple[int, int]] = []
        for j, f in enumerate(axioms):
            rem = D - ax_degs[j]
            if rem < 0:
                continue
            for mult in enum_bool_monomials_up_to(n, rem):
                prod = bpoly_mul({mult}, f)
                rmask = 0
                for m in prod:
                    rmask |= (1 << mon_to_bit[m])
                rows.append(rmask)
                meta.append((j, mult))
        target = 1 << mon_to_bit[0]
        sol = solve_f2_linear(rows, target)
        if sol is not None:
            cofactors: List[BoolPoly] = [set() for _ in axioms]
            s = sol
            idx = 0
            while s:
                if s & 1:
                    j, mult = meta[idx]
                    if mult in cofactors[j]:
                        cofactors[j].remove(mult)
                    else:
                        cofactors[j].add(mult)
                s >>= 1
                idx += 1
            return D, cofactors
    return None, None


def find_min_formal_ns(n: int, axioms: List[BoolPoly], max_deg: int) -> Optional[int]:
    faxioms = [bpoly_to_fpoly(f) for f in axioms]
    ax_degs = [max((fmon_deg(m) for m in f), default=0) for f in faxioms]
    for D in range(1, max_deg + 1):
        all_mons = enum_formal_monomials_up_to(n, D)
        if len(all_mons) > 3500:
            return None
        mon_to_bit = {m: i for i, m in enumerate(all_mons)}
        rows: List[int] = []
        for j, f in enumerate(faxioms):
            rem = D - ax_degs[j]
            if rem < 0:
                continue
            for mult in enum_formal_monomials_up_to(n, rem):
                prod = fpoly_mul({mult}, f)
                rmask = 0
                for m in prod:
                    rmask |= (1 << mon_to_bit[m])
                rows.append(rmask)
        target = 1 << mon_to_bit[()]
        sol = solve_f2_linear(rows, target)
        if sol is not None:
            return D
    return None


def analyze_proof_ghost(n: int, axioms: List[BoolPoly], cofactors: List[BoolPoly]) -> Dict[str, object]:
    formal_sum: FormalPoly = set()
    active_axioms = 0
    total_cofactor_terms = 0
    for f, q in zip(axioms, cofactors):
        if q:
            active_axioms += 1
            total_cofactor_terms += len(q)
            formal_sum = fpoly_add(formal_sum, fpoly_mul(bpoly_to_fpoly(q), bpoly_to_fpoly(f)))
    assert fpoly_reduce_bool(formal_sum) == {0}, "Boolean NS verification failed!"
    ghost = fpoly_add(formal_sum, {()})
    assert fpoly_reduce_bool(ghost) == set(), "Ghost did not vanish mod <x^2 + x>!"
    max_total_deg = max((fmon_deg(m) for m in ghost), default=0)
    max_ind_deg = max((fmon_max_ind_deg(m) for m in ghost), default=0)
    non_ml_terms = sum(1 for m in ghost if fmon_max_ind_deg(m) >= 2)

    tangent_weights = []
    active_tangent_pts = set()
    for v in range(n):
        dv_bool = fpoly_reduce_bool(fpoly_partial_deriv(ghost, v))
        wt = 0
        for b in range(1 << n):
            if bpoly_eval_f2(dv_bool, b):
                wt += 1
                active_tangent_pts.add(b)
        tangent_weights.append(wt)

    return {
        "active_axioms": active_axioms,
        "cofactor_terms": total_cofactor_terms,
        "ghost_monomials": len(ghost),
        "ghost_non_ml_terms": non_ml_terms,
        "ghost_max_total_deg": max_total_deg,
        "ghost_max_ind_deg": max_ind_deg,
        "floor_lift_tangent_l1_weight": sum(tangent_weights),
        "floor_lift_lit_points": len(active_tangent_pts),
        "floor_lift_total_points": 1 << n,
        "floor_lift_per_var": tangent_weights,
    }


# ============================================================================
# 4. Benchmark Unsatisfiable Formulas
# ============================================================================
LinLit = Tuple[int, int]
LinClause = Tuple[LinLit, ...]


def make_tseitin_k4() -> Tuple[int, List[BoolPoly], List[LinClause]]:
    inc = [[0, 1, 2], [0, 3, 4], [1, 3, 5], [2, 4, 5]]
    charges = [1, 0, 0, 0]
    axioms: List[BoolPoly] = []
    clauses: List[LinClause] = []
    for edges, c in zip(inc, charges):
        poly: BoolPoly = set(1 << e for e in edges)
        if c == 1:
            poly.add(0)
        axioms.append(poly)
        mask = sum(1 << e for e in edges)
        clauses.append(((mask, c),))
    return 6, axioms, clauses


def make_php_3_2() -> Tuple[int, List[BoolPoly], List[LinClause]]:
    axioms: List[BoolPoly] = []
    clauses: List[LinClause] = []
    for i in range(3):
        a, b = 2 * i, 2 * i + 1
        axioms.append(bpoly_mul({0, 1 << a}, {0, 1 << b}))
        clauses.append((((1 << a), 1), ((1 << b), 1)))
    for j in range(2):
        for i1, i2 in itertools.combinations(range(3), 2):
            a, b = 2 * i1 + j, 2 * i2 + j
            axioms.append({(1 << a) | (1 << b)})
            clauses.append((((1 << a), 0), ((1 << b), 0)))
    return 6, axioms, clauses


def make_lin_php_3_2() -> Tuple[int, List[BoolPoly], List[LinClause]]:
    """
    Functional / Linear PHP_2^3: each pigeon in EXACTLY one hole (p_{i,0} + p_{i,1} = 1),
    no two pigeons in the same hole (p_{i,j} * p_{i',j} = 0).
    Notice: over F_4, setting p_{i,0} = w, p_{i,1} = w+1? Wait: w*w = w+1 != 0,
    so let's see if formal NS degree strictly exceeds Boolean NS degree!
    """
    axioms: List[BoolPoly] = []
    clauses: List[LinClause] = []
    for i in range(3):
        a, b = 2 * i, 2 * i + 1
        axioms.append({0, 1 << a, 1 << b})
        clauses.append((((1 << a) | (1 << b), 1),))
    for j in range(2):
        for i1, i2 in itertools.combinations(range(3), 2):
            a, b = 2 * i1 + j, 2 * i2 + j
            axioms.append({(1 << a) | (1 << b)})
            clauses.append((((1 << a), 0), ((1 << b), 0)))
    return 6, axioms, clauses


def make_count3_4() -> Tuple[int, List[BoolPoly], List[LinClause]]:
    axioms: List[BoolPoly] = []
    clauses: List[LinClause] = []
    for v in range(4):
        inc = [e for e in range(4) if e != v]
        poly: BoolPoly = {0} | {1 << e for e in inc}
        axioms.append(poly)
        mask = sum(1 << e for e in inc)
        clauses.append(((mask, 1),))
    for e1, e2 in itertools.combinations(range(4), 2):
        axioms.append({(1 << e1) | (1 << e2)})
        clauses.append((((1 << e1), 0), ((1 << e2), 0)))
    return 4, axioms, clauses


def make_tseitin_k3_and2() -> Tuple[int, List[BoolPoly], List[LinClause]]:
    """
    Tseitin on K_3 lifted by AND_2 gadget (6 vars: edge e has u_e, v_e; g_e = u_e * v_e).
    Vertex equations (charges 1, 0, 0):
      v0 (edges 0,1): u0*v0 + u1*v1 = 1
      v1 (edges 0,2): u0*v0 + u2*v2 = 0
      v2 (edges 1,2): u1*v1 + u2*v2 = 0
    In polynomial form, summing the 3 quadratic equations gives 1 in formal deg 2!
    In linear-CNF form (Res(⊕)), each quadratic equation must be expanded into linear clauses!
    """
    # Variables: edge e in {0,1,2} -> u_e = 2*e, v_e = 2*e+1
    # Linear-CNF clauses for (u_a*v_a XOR u_b*v_b == c):
    # Enumerate all 16 falsifying assignments of (u_a, v_a, u_b, v_b) as 4-literal clauses (or minimal prime clauses!)
    def edge_pair_clauses(e1: int, e2: int, c: int) -> List[LinClause]:
        u1, v1, u2, v2 = 2 * e1, 2 * e1 + 1, 2 * e2, 2 * e2 + 1
        out = []
        if c == 1:
            # u1*v1 + u2*v2 = 1 fails iff (u1*v1 == 0 and u2*v2 == 0) OR (u1*v1 == 1 and u2*v2 == 1)
            # Clauses forbidding (0,0):
            # (u1=1 v u2=1), (u1=1 v v2=1), (v1=1 v u2=1), (v1=1 v v2=1)
            out.append((((1 << u1), 1), ((1 << u2), 1)))
            out.append((((1 << u1), 1), ((1 << v2), 1)))
            out.append((((1 << v1), 1), ((1 << u2), 1)))
            out.append((((1 << v1), 1), ((1 << v2), 1)))
            # Clause forbidding (1,1): (u1=0 v v1=0 v u2=0 v v2=0)
            out.append((((1 << u1), 0), ((1 << v1), 0), ((1 << u2), 0), ((1 << v2), 0)))
        else:
            # u1*v1 == u2*v2 fails iff (u1*v1 == 1 and u2*v2 == 0) or (u1*v1 == 0 and u2*v2 == 1)
            out.append((((1 << u1), 0), ((1 << v1), 0), ((1 << u2), 1)))
            out.append((((1 << u1), 0), ((1 << v1), 0), ((1 << v2), 1)))
            out.append((((1 << u2), 0), ((1 << v2), 0), ((1 << u1), 1)))
            out.append((((1 << u2), 0), ((1 << v2), 0), ((1 << v1), 1)))
        return out

    clauses = edge_pair_clauses(0, 1, 1) + edge_pair_clauses(0, 2, 0) + edge_pair_clauses(1, 2, 0)
    # Build the exact falsifier polynomial of each clause as the CNF polynomial system!
    axioms: List[BoolPoly] = []
    for cl in clauses:
        p: BoolPoly = {0}
        for mask, rhs in cl:
            # literal (mask == rhs) is falsified when mask + rhs + 1 == 1? Wait:
            # literal (x_v == 1) is falsified when (1 + x_v) == 1; (x_v == 0) falsified when x_v == 1.
            # So falsifier factor is (x_v + rhs)!
            lin: BoolPoly = set()
            for v in range(6):
                if (mask >> v) & 1:
                    lin.add(1 << v)
            if rhs == 1:
                lin.add(0)
            p = bpoly_mul(p, lin)
        axioms.append(p)
    return 6, axioms, clauses


def make_goldreich4_unsat(m: int = 5) -> Tuple[int, List[BoolPoly], List[LinClause]]:
    if m == 5:
        tuples = [
            (0, 1, 2, 3),
            (1, 2, 3, 4),
            (2, 3, 4, 0),
            (3, 4, 0, 1),
            (4, 0, 1, 2),
            (0, 2, 1, 4),
        ]
    elif m == 6:
        tuples = [
            (0, 1, 2, 3),
            (1, 2, 3, 4),
            (2, 3, 4, 5),
            (3, 4, 5, 0),
            (4, 5, 0, 1),
            (5, 0, 1, 2),
            (0, 3, 1, 4),
        ]
    else:
        raise ValueError("m must be 5 or 6")

    image = set()
    for x in range(1 << m):
        y = 0
        for idx, (a, b, c, d) in enumerate(tuples):
            bit = ((x >> a) & 1) ^ ((x >> b) & 1) ^ (((x >> c) & 1) & ((x >> d) & 1))
            y |= (bit << idx)
        image.add(y)

    chosen_y = None
    fallback_y = None
    for y in range(1 << len(tuples)):
        if y in image:
            continue
        if fallback_y is None:
            fallback_y = y
        axs = []
        for idx, (a, b, c, d) in enumerate(tuples):
            yi = (y >> idx) & 1
            poly: BoolPoly = {1 << a, 1 << b, (1 << c) | (1 << d)}
            if yi == 1:
                poly.add(0)
            axs.append(poly)
        if find_f4_ghost_root(m, axs) is not None:
            chosen_y = y
            break
    if chosen_y is None:
        chosen_y = fallback_y
    assert chosen_y is not None

    axioms: List[BoolPoly] = []
    clauses: List[LinClause] = []
    for idx, (a, b, c, d) in enumerate(tuples):
        yi = (chosen_y >> idx) & 1
        poly: BoolPoly = {1 << a, 1 << b, (1 << c) | (1 << d)}
        if yi == 1:
            poly.add(0)
        axioms.append(poly)
        lin_mask = (1 << a) ^ (1 << b)
        clauses.append((((1 << c), 1), (lin_mask, yi)))
        clauses.append((((1 << d), 1), (lin_mask, yi)))
        clauses.append((((1 << c), 0), ((1 << d), 0), (lin_mask, yi ^ 1)))
    return m, axioms, clauses


# ============================================================================
# 5. Strictly Syntactic 5-Rule Res(⊕) Prover, Pruning, Verifier & Adversary
# ============================================================================

def clause_affine_rank(clause: LinClause) -> int:
    basis: List[int] = []
    for mask, _ in clause:
        v = mask
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
            basis.sort(reverse=True)
    return len(basis)


def clause_falsifier_eval(clause: LinClause, x: int) -> bool:
    for mask, rhs in clause:
        if ((x & mask).bit_count() & 1) == rhs:
            return False
    return True


def clause_canonical(lits: Sequence[LinLit]) -> LinClause:
    return tuple(sorted(set(lits)))


def prune_dag(steps: List[Tuple[str, Tuple, LinClause]]) -> List[Tuple[str, Tuple, LinClause]]:
    """Keep only steps reachable from the final empty clause, remapping parent indices."""
    needed: Set[int] = set()
    stack = [len(steps) - 1]
    while stack:
        u = stack.pop()
        if u in needed:
            continue
        needed.add(u)
        rule, args, _ = steps[u]
        if rule == "drop_false":
            stack.append(args[0])
        elif rule in ("res", "lin"):
            stack.append(args[0])
            stack.append(args[1])
    ordered = sorted(needed)
    remap = {old: new for new, old in enumerate(ordered)}
    pruned: List[Tuple[str, Tuple, LinClause]] = []
    for old in ordered:
        rule, args, out_c = steps[old]
        if rule in ("axiom", "em"):
            pruned.append((rule, args, out_c))
        elif rule == "drop_false":
            pruned.append((rule, (remap[args[0]],), out_c))
        elif rule == "res":
            pruned.append((rule, (remap[args[0]], remap[args[1]], args[2]), out_c))
        elif rule == "lin":
            pruned.append((rule, (remap[args[0]], remap[args[1]], args[2], args[3]), out_c))
    return pruned


def verify_resxor_dag(n: int, axioms: List[LinClause], raw_steps: List[Tuple[str, Tuple, LinClause]]) -> Dict[str, object]:
    steps = prune_dag(raw_steps)
    ax_set = {clause_canonical(c) for c in axioms}
    derived: List[LinClause] = []
    for step_idx, (rule, args, out_c) in enumerate(steps):
        out_c = clause_canonical(out_c)
        if rule == "axiom":
            assert out_c in ax_set, f"Step {step_idx}: invalid axiom"
        elif rule == "em":
            (mask,) = args
            assert out_c == clause_canonical([(mask, 0), (mask, 1)])
        elif rule == "res":
            i, j, mask = args
            A, B = set(derived[i]), set(derived[j])
            assert (mask, 0) in A and (mask, 1) in B
            assert out_c == clause_canonical(list((A - {(mask, 0)}) | (B - {(mask, 1)})))
        elif rule == "lin":
            i, j, lit1, lit2 = args
            A, B = set(derived[i]), set(derived[j])
            assert lit1 in A and lit2 in B
            new_lit = (lit1[0] ^ lit2[0], lit1[1] ^ lit2[1])
            assert out_c == clause_canonical(list((A - {lit1}) | (B - {lit2}) | {new_lit}))
        elif rule == "drop_false":
            (i,) = args
            A = set(derived[i])
            assert (0, 1) in A
            assert out_c == clause_canonical(list(A - {(0, 1)}))
        else:
            raise ValueError(f"Unknown rule {rule}")
        derived.append(out_c)
    assert derived[-1] == (), "Proof does not derive empty clause!"

    tree_sizes: List[int] = []
    for rule, args, _ in steps:
        if rule in ("axiom", "em"):
            tree_sizes.append(1)
        elif rule == "drop_false":
            tree_sizes.append(1 + tree_sizes[args[0]])
        else:
            tree_sizes.append(1 + tree_sizes[args[0]] + tree_sizes[args[1]])

    max_lits = max(len(c) for c in derived)
    max_rank = max(clause_affine_rank(c) for c in derived)
    pc_monomial_counts = []
    max_cross_comm = 0
    left_mask = (1 << (n // 2)) - 1
    right_mask = ((1 << n) - 1) ^ left_mask

    for c in derived:
        fp: BoolPoly = {0}
        for mask, rhs in c:
            lin: BoolPoly = set()
            for v in range(n):
                if (mask >> v) & 1:
                    lin.add(1 << v)
            if rhs == 1:
                lin.add(0)
            fp = bpoly_mul(fp, lin)
        pc_monomial_counts.append(len(fp))
        rk_all = clause_affine_rank(c)
        rk_l = clause_affine_rank(tuple((m & left_mask, r) for m, r in c))
        rk_r = clause_affine_rank(tuple((m & right_mask, r) for m, r in c))
        max_cross_comm = max(max_cross_comm, rk_l + rk_r - rk_all)

    return {
        "dag_size": len(steps),
        "tree_size": tree_sizes[-1],
        "reuse_ratio": round(tree_sizes[-1] / len(steps), 2),
        "max_lits": max_lits,
        "max_affine_rank": max_rank,
        "max_cross_cut_parity": max_cross_comm,
        "sum_pc_monomials": sum(pc_monomial_counts),
        "max_clause_pc_monomials": max(pc_monomial_counts),
    }


def build_resxor_proof_tseitin_k4(axioms: List[LinClause]) -> List[Tuple[str, Tuple, LinClause]]:
    steps: List[Tuple[str, Tuple, LinClause]] = []
    for idx, ax in enumerate(axioms):
        steps.append(("axiom", (idx,), ax))
    c0, c1, c2, c3 = axioms
    c01 = ((c0[0][0] ^ c1[0][0], c0[0][1] ^ c1[0][1]),)
    steps.append(("lin", (0, 1, c0[0], c1[0]), c01))
    c012 = ((c01[0][0] ^ c2[0][0], c01[0][1] ^ c2[0][1]),)
    steps.append(("lin", (4, 2, c01[0], c2[0]), c012))
    c0123 = ((c012[0][0] ^ c3[0][0], c012[0][1] ^ c3[0][1]),)
    steps.append(("lin", (5, 3, c012[0], c3[0]), c0123))
    steps.append(("drop_false", (6,), ()))
    return steps


def build_resxor_proof_dpll_or_lin(
    n: int,
    axioms: List[LinClause],
    allow_lin_dense: bool = True,
) -> List[Tuple[str, Tuple, LinClause]]:
    steps: List[Tuple[str, Tuple, LinClause]] = []
    clause_to_idx: Dict[LinClause, int] = {}

    def emit(rule: str, args: Tuple, c: LinClause) -> int:
        cc = clause_canonical(c)
        if cc in clause_to_idx:
            return clause_to_idx[cc]
        idx = len(steps)
        steps.append((rule, args, cc))
        clause_to_idx[cc] = idx
        return idx

    ax_indices = [emit("axiom", (i,), c) for i, c in enumerate(axioms)]
    memo: Dict[Tuple[LinLit, ...], int] = {}

    def reduce_lit_via_eqs(lit: LinLit, eqs: Tuple[LinLit, ...]) -> Optional[List[int]]:
        target_m, target_r = lit[0], lit[1] ^ 1
        rows = [(m << 1) | r for m, r in eqs]
        sol = solve_f2_linear(rows, (target_m << 1) | target_r)
        if sol is None:
            return None
        chosen = []
        idx = 0
        s = sol
        while s:
            if s & 1:
                chosen.append(idx)
            s >>= 1
            idx += 1
        return chosen

    def eliminate_lit_with_eqs(c_idx: int, lit: LinLit, eqs: Tuple[LinLit, ...], chosen: List[int]) -> int:
        cur_idx = c_idx
        cur_lit = lit
        for k in chosen:
            em_mask, em_val = eqs[k]
            em_idx = emit("em", (em_mask,), ((em_mask, 0), (em_mask, 1)))
            A = set(steps[cur_idx][2])
            B = set(steps[em_idx][2])
            new_lit = (cur_lit[0] ^ em_mask, cur_lit[1] ^ em_val)
            out_c = clause_canonical(list((A - {cur_lit}) | (B - {(em_mask, em_val)}) | {new_lit}))
            cur_idx = emit("lin", (cur_idx, em_idx, cur_lit, (em_mask, em_val)), out_c)
            cur_lit = new_lit
        assert cur_lit == (0, 1)
        if (0, 1) in steps[cur_idx][2]:
            out_c = clause_canonical(list(set(steps[cur_idx][2]) - {(0, 1)}))
            cur_idx = emit("drop_false", (cur_idx,), out_c)
        return cur_idx

    def solve(eqs: Tuple[LinLit, ...]) -> int:
        key = tuple(sorted(eqs))
        if key in memo:
            return memo[key]

        for ax_idx in ax_indices:
            ax = steps[ax_idx][2]
            plans = []
            ok = True
            for lit in ax:
                ch = reduce_lit_via_eqs(lit, eqs)
                if ch is None:
                    ok = False
                    break
                plans.append((lit, ch))
            if ok:
                cur_idx = ax_idx
                for lit, ch in plans:
                    if lit in steps[cur_idx][2]:
                        cur_idx = eliminate_lit_with_eqs(cur_idx, lit, eqs, ch)
                memo[key] = cur_idx
                return cur_idx

        branch_mask = None
        for ax_idx in ax_indices:
            ax = steps[ax_idx][2]
            open_lits = []
            satisfied = False
            for lit in ax:
                if reduce_lit_via_eqs((lit[0], lit[1] ^ 1), eqs) is not None:
                    satisfied = True
                    break
                if reduce_lit_via_eqs(lit, eqs) is None:
                    open_lits.append(lit)
            if not satisfied and len(open_lits) == 1:
                branch_mask = open_lits[0][0]
                break

        if branch_mask is None:
            best = None
            for ax_idx in ax_indices:
                ax = steps[ax_idx][2]
                open_lits = []
                satisfied = False
                for lit in ax:
                    if reduce_lit_via_eqs((lit[0], lit[1] ^ 1), eqs) is not None:
                        satisfied = True
                        break
                    if reduce_lit_via_eqs(lit, eqs) is None:
                        open_lits.append(lit)
                if not satisfied and open_lits:
                    cand_lit = None
                    if allow_lin_dense:
                        for l in open_lits:
                            if l[0].bit_count() >= 2:
                                cand_lit = l
                                break
                    if cand_lit is None:
                        cand_lit = open_lits[0]
                    score = (len(open_lits), -cand_lit[0].bit_count() if allow_lin_dense else cand_lit[0].bit_count())
                    if best is None or score < best[0]:
                        best = (score, cand_lit[0])
            assert best is not None
            branch_mask = best[1]
            if not allow_lin_dense and branch_mask.bit_count() > 1:
                for v in range(n):
                    if (branch_mask >> v) & 1:
                        if reduce_lit_via_eqs((1 << v, 0), eqs) is None and reduce_lit_via_eqs((1 << v, 1), eqs) is None:
                            branch_mask = 1 << v
                            break

        idx0 = solve(eqs + ((branch_mask, 0),))
        c0 = steps[idx0][2]
        if (branch_mask, 1) not in c0:
            memo[key] = idx0
            return idx0

        idx1 = solve(eqs + ((branch_mask, 1),))
        c1 = steps[idx1][2]
        if (branch_mask, 0) not in c1:
            memo[key] = idx1
            return idx1

        out_c = clause_canonical(list((set(c1) - {(branch_mask, 0)}) | (set(c0) - {(branch_mask, 1)})))
        res_idx = emit("res", (idx1, idx0, branch_mask), out_c)
        memo[key] = res_idx
        return res_idx

    final_idx = solve(())
    assert steps[final_idx][2] == ()
    return steps[: final_idx + 1]


def compute_affine_adversary_k(n: int, axioms: List[LinClause]) -> int:
    """
    Exact largest depth k of the AffineRankAdversary game (guarantees max_affine_rank >= k - 1
    in ANY General-DAG 5-rule Res(⊕) refutation, because `res`/`lin` adds at most 1 query!).
    """
    def rref(eqs: Tuple[Tuple[int, int], ...]) -> Optional[Tuple[Tuple[int, int], ...]]:
        rows: List[Tuple[int, int]] = []
        for m, r in eqs:
            for bm, br in rows:
                p = bm.bit_length() - 1
                if (m >> p) & 1:
                    m ^= bm
                    r ^= br
            if m == 0:
                if r == 1:
                    return None
                continue
            p = m.bit_length() - 1
            new_rows = []
            for bm, br in rows:
                if (bm >> p) & 1:
                    bm ^= m
                    br ^= r
                new_rows.append((bm, br))
            new_rows.append((m, r))
            new_rows.sort(key=lambda t: t[0], reverse=True)
            rows = new_rows
        return tuple(rows)

    def subspace_points(basis_eqs: Tuple[Tuple[int, int], ...]) -> List[int]:
        pts = []
        for x in range(1 << n):
            ok = True
            for m, r in basis_eqs:
                if ((x & m).bit_count() & 1) != r:
                    ok = False
                    break
            if ok:
                pts.append(x)
        return pts

    def falsifies_any_axiom(basis_eqs: Tuple[Tuple[int, int], ...]) -> bool:
        pts = subspace_points(basis_eqs)
        for ax in axioms:
            if all(clause_falsifier_eval(ax, x) for x in pts):
                return True
        return False

    all_masks = list(range(1, 1 << n))

    def delayer_survives(k: int) -> bool:
        memo_d: Dict[Tuple[Tuple[int, int], ...], bool] = {}

        def can_survive(state: Tuple[Tuple[int, int], ...]) -> bool:
            if state in memo_d:
                return memo_d[state]
            if falsifies_any_axiom(state):
                memo_d[state] = False
                return False
            if len(state) >= k:
                memo_d[state] = True
                return True
            seen_red = set()
            for mask in all_masks:
                m = mask
                for bm, _ in state:
                    p = bm.bit_length() - 1
                    if (m >> p) & 1:
                        m ^= bm
                if m == 0 or m in seen_red:
                    continue
                seen_red.add(m)
                s0 = rref(state + ((m, 0),))
                s1 = rref(state + ((m, 1),))
                if not ((s0 is not None and can_survive(s0)) or (s1 is not None and can_survive(s1))):
                    memo_d[state] = False
                    return False
            memo_d[state] = True
            return True

        return can_survive(())

    best_k = 0
    for k in range(1, n + 1):
        if delayer_survives(k):
            best_k = k
        else:
            break
    return best_k


def main() -> None:
    t0 = time.time()
    benchmarks = [
        ("Tseitin_K4", *make_tseitin_k4(), 4),
        ("Count3_4", *make_count3_4(), 5),
        ("PHP_2_3", *make_php_3_2(), 5),
        ("LinPHP_2_3", *make_lin_php_3_2(), 5),
        ("Tseitin_K3_o_AND2", *make_tseitin_k3_and2(), 4),
        ("Goldreich4_m5", *make_goldreich4_unsat(5), 5),
        ("Goldreich4_m6", *make_goldreich4_unsat(6), 4),
    ]

    results = {}
    print("=" * 96)
    print("TRACK 5 — ERASER TEST A: WATCHING 4D GHOSTS (x_i^2 = x_i) IN PROOF COMPLEXITY & Res(⊕)")
    print("=" * 96)

    for name, n, axioms, clauses, max_ns_d in benchmarks:
        for x in range(1 << n):
            assert any(bpoly_eval_f2(ax, x) != 0 for ax in axioms), f"{name} poly SAT at {x}"
            assert any(clause_falsifier_eval(c, x) for c in clauses), f"{name} CNF SAT at {x}"

        f4_root = find_f4_ghost_root(n, axioms)
        bool_deg, cofactors = find_min_bool_ns(n, axioms, max_ns_d)
        if f4_root is not None:
            formal_deg_str = "INF (F_4 ghost root!)"
        else:
            cap = 4 if n >= 6 else 5
            fdeg = find_min_formal_ns(n, axioms, min(max_ns_d, cap))
            formal_deg_str = str(fdeg) if fdeg is not None else f">{min(max_ns_d, cap)}"

        ghost_info = analyze_proof_ghost(n, axioms, cofactors) if cofactors is not None else {}

        if name == "Tseitin_K4":
            steps_lin = build_resxor_proof_tseitin_k4(clauses)
            steps_var = build_resxor_proof_dpll_or_lin(n, clauses, allow_lin_dense=False)
        else:
            steps_lin = build_resxor_proof_dpll_or_lin(n, clauses, allow_lin_dense=True)
            steps_var = build_resxor_proof_dpll_or_lin(n, clauses, allow_lin_dense=False)

        m_lin = verify_resxor_dag(n, clauses, steps_lin)
        m_var = verify_resxor_dag(n, clauses, steps_var)
        adv_k = compute_affine_adversary_k(n, clauses)
        # Rigorous soundness check: every Res(⊕) refutation MUST have max_affine_rank >= adv_k - 1
        assert m_lin["max_affine_rank"] >= max(0, adv_k - 1), f"Adversary bound violated on {name}!"

        results[name] = {
            "n_vars": n,
            "n_poly_axioms": len(axioms),
            "n_lin_clauses": len(clauses),
            "f4_ghost_root": list(f4_root) if f4_root is not None else None,
            "formal_ns_deg": formal_deg_str,
            "bool_ns_deg": bool_deg,
            "ghost_anatomy": ghost_info,
            "resxor_parity_dag": m_lin,
            "resxor_var_dag": m_var,
            "exact_affine_adversary_depth_k": adv_k,
            "guaranteed_min_resxor_rank": max(0, adv_k - 1),
        }

        print(f"\n[{name}] (n={n} vars, {len(axioms)} poly axioms, {len(clauses)} linear clauses)")
        print(f"  Part A1 (Formal vs Boolean NS): Formal_deg = {formal_deg_str} | Bool_deg = {bool_deg}"
              + (f" | F4_ghost_root = {f4_root}" if f4_root else " | F4_ghost_root = None"))
        if ghost_info:
            print(f"  Part A2 (4D Ghost Anatomy)    : |G_proof| = {ghost_info['ghost_monomials']} mons "
                  f"(non-ML: {ghost_info['ghost_non_ml_terms']}), "
                  f"max_ind_deg = {ghost_info['ghost_max_ind_deg']}, "
                  f"max_tot_deg = {ghost_info['ghost_max_total_deg']} "
                  f"(axioms: {ghost_info['active_axioms']}, cofactor_terms: {ghost_info['cofactor_terms']})")
            print(f"          (1mm Floor-Lift Probe): tangent_L1_weight = {ghost_info['floor_lift_tangent_l1_weight']}, "
                  f"lit_cube_pts = {ghost_info['floor_lift_lit_points']}/{ghost_info['floor_lift_total_points']}, "
                  f"per_var = {ghost_info['floor_lift_per_var']}")
        print(f"  Part A3 (Strict Res(⊕) DAG)   : DAG={m_lin['dag_size']} (Tree={m_lin['tree_size']}, "
              f"reuse={m_lin['reuse_ratio']}x), max_lits={m_lin['max_lits']}, "
              f"max_aff_rk={m_lin['max_affine_rank']} (>= floor {max(0, adv_k - 1)}, adv_k={adv_k}), "
              f"cross_cut_parity={m_lin['max_cross_cut_parity']}")
        print(f"          (PC Monomial Blowup)  : sum_PC_mons={m_lin['sum_pc_monomials']} "
              f"(max clause={m_lin['max_clause_pc_monomials']} mons vs {m_lin['max_lits']} lits) | "
              f"var-only DAG={m_var['dag_size']} (rk={m_var['max_affine_rank']})")

    escape_table = []
    for w in range(1, 7):
        clause = tuple((((1 << (2 * j)) | (1 << (2 * j + 1))), 0) for j in range(w))
        fp: BoolPoly = {0}
        for mask, rhs in clause:
            lin: BoolPoly = set()
            for v in range(2 * w):
                if (mask >> v) & 1:
                    lin.add(1 << v)
            fp = bpoly_mul(fp, lin)
        escape_table.append({"width_w": w, "resxor_clause_lits": w, "pc_monomials": len(fp)})
        assert len(fp) == (1 << w)
    results["dense_clause_2pow_w_escape"] = escape_table
    print("\n[Bonus] Dense Parity Clause Res(⊕) Size vs PC Monomial Count (exact 2^w escape):")
    print("  " + ", ".join(f"w={e['width_w']}: {e['resxor_clause_lits']} lits -> {e['pc_monomials']} PC mons" for e in escape_table))

    elapsed = round(time.time() - t0, 3)
    results["elapsed_sec"] = elapsed
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "eraser_test_a_results.json")
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)
    print(f"\nCompleted Eraser Test A in {elapsed}s -> {out_path}")


if __name__ == "__main__":
    main()
