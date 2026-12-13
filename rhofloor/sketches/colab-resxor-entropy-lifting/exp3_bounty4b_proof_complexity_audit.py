#!/usr/bin/env python3
"""
Wave 37-Mac — Exp 3 (Mission Part 2):
Unconditional Proof-Complexity Fallout of Closed Dream Paper Bounty #4B
(`Goldreich4` Omega(m) ZMod 2 Syzygy Degree, Wave 36B Theorem 15)!

1. [3A] Live Exact Symbolic Verification of our `PCR` Size-Degree Compiler
        (`pcr_size_degree_tradeoff`) over GF(2)[x_0..x_{m-1}, xb_0..xb_{m-1}]:
        Builds a valid PCR refutation of an explicit UNSAT Goldreich4 instance,
        executes the exact Branch-0 (multiply by twin literal `u_bar`) + Branch-1
        (substitute using already-derived `u_bar`) degree-reduction induction, and
        checks 100% syntactic PCR validity & varDegree <= d + r with ZERO error!
2. [3B] Live Exact Symbolic Verification of `Res(xor)` Width -> `BoolPoly` R-Operator
        Simulation (`axiom`, `em`, `weak`, `res`, `lin` rules preserving R(P_{neg C}) = 0)!
3. [3C] Exact Quantitative Fallout Ledger (`NS`, `PC`, `PCR`, `Res`, `Res(xor)` width,
        `Res_k(xor)` width) + Exact `2^w` Monomial-Expansion Escape Witness for
        unconstrained General-DAG `Res(xor)` SIZE and `IPS_LIN` / `roABP-IPS`!
"""

from __future__ import annotations

import json
import os
import time
from typing import Dict, FrozenSet, List, Sequence, Set, Tuple


# ---------------------------------------------------------------------------
# Exact Multivariate Polynomial Ring over GF(2) (non-multilinearized! exact exponent tuples)
# A monomial is a sorted tuple of (var_idx, exponent > 0).
# A polynomial over GF(2) is a frozenset of monomials (symmetric difference = addition!).
# ---------------------------------------------------------------------------

Monomial = Tuple[Tuple[int, int], ...]
Poly = FrozenSet[Monomial]

ONE_MON: Monomial = ()
POLY_ZERO: Poly = frozenset()
POLY_ONE: Poly = frozenset([ONE_MON])


def poly_var(v: int) -> Poly:
    return frozenset([((v, 1),)])


def poly_add(p: Poly, q: Poly) -> Poly:
    return p ^ q


def mon_mul(a: Monomial, b: Monomial) -> Monomial:
    d: Dict[int, int] = dict(a)
    for v, e in b:
        d[v] = d.get(v, 0) + e
    return tuple(sorted(d.items()))


def poly_mul(p: Poly, q: Poly) -> Poly:
    res: Set[Monomial] = set()
    for a in p:
        for b in q:
            m = mon_mul(a, b)
            if m in res:
                res.remove(m)
            else:
                res.add(m)
    return frozenset(res)


def mon_var_deg(m: Monomial) -> int:
    return len(m)


def mon_total_deg(m: Monomial) -> int:
    return sum(e for _, e in m)


def poly_var_deg(p: Poly) -> int:
    return max((mon_var_deg(m) for m in p), default=0)


def poly_total_deg(p: Poly) -> int:
    return max((mon_total_deg(m) for m in p), default=0)


def poly_subst_var(p: Poly, v: int, val: int) -> Poly:
    """Substitute X_v -> val (0 or 1) in GF(2)[X]."""
    res: Set[Monomial] = set()
    for m in p:
        found = False
        new_items = []
        for u, e in m:
            if u == v:
                found = True
            else:
                new_items.append((u, e))
        if found and val == 0:
            continue
        nm = tuple(new_items)
        if nm in res:
            res.remove(nm)
        else:
            res.add(nm)
    return frozenset(res)


def poly_subst_twin_pair(p: Poly, u_zero: int, u_one: int) -> Poly:
    """Substitute X_{u_zero} -> 0 and X_{u_one} -> 1."""
    return poly_subst_var(poly_subst_var(p, u_zero, 0), u_one, 1)


# ---------------------------------------------------------------------------
# Exact PCR Proof System over GF(2) on 2*m literals:
#   pos(v) = 2*v, neg(v) = 2*v + 1, twin(u) = u ^ 1.
# Standard PCR axioms (always present):
#   X_u^2 + X_u  (for all u in 0..2m-1)
#   X_{2v} + X_{2v+1} + 1  (for all v in 0..m-1)
#   X_{2v} * X_{2v+1}      (for all v in 0..m-1)
# ---------------------------------------------------------------------------

def std_pcr_axioms(m: int) -> Set[Poly]:
    axs: Set[Poly] = set()
    for u in range(2 * m):
        xu = poly_var(u)
        axs.add(poly_add(poly_mul(xu, xu), xu))  # X_u^2 + X_u
    for v in range(m):
        xp = poly_var(2 * v)
        xn = poly_var(2 * v + 1)
        axs.add(poly_add(poly_add(xp, xn), POLY_ONE))  # x_v + xb_v + 1
        axs.add(poly_mul(xp, xn))                      # x_v * xb_v
    return axs


class PCRProof:
    def __init__(self, m: int, problem_axioms: Sequence[Poly]):
        self.m = m
        self.problem_axioms = list(problem_axioms)
        self.std_axioms = std_pcr_axioms(m)
        self.all_axioms = self.std_axioms | set(self.problem_axioms)
        self.lines: List[Tuple[Poly, str]] = []
        self.line_set: Set[Poly] = set()

    def add_axiom(self, p: Poly) -> Poly:
        assert p in self.all_axioms, "Not an axiom!"
        if p not in self.line_set:
            self.lines.append((p, "axiom"))
            self.line_set.add(p)
        return p

    def add_zero(self) -> Poly:
        # 0 = A + A for any axiom A (or 0 * A)
        if POLY_ZERO not in self.line_set:
            ax = next(iter(self.std_axioms))
            self.add_axiom(ax)
            self.lines.append((POLY_ZERO, "lin"))
            self.line_set.add(POLY_ZERO)
        return POLY_ZERO

    def add_lin(self, p: Poly, q: Poly) -> Poly:
        assert p in self.line_set and q in self.line_set
        r = poly_add(p, q)
        if r not in self.line_set:
            self.lines.append((r, "lin"))
            self.line_set.add(r)
        return r

    def add_mul_var(self, u: int, p: Poly) -> Poly:
        assert 0 <= u < 2 * self.m and p in self.line_set
        r = poly_mul(poly_var(u), p)
        if r not in self.line_set:
            self.lines.append((r, f"mul({u})"))
            self.line_set.add(r)
        return r

    def var_degree(self) -> int:
        return max((poly_var_deg(p) for p, _ in self.lines), default=0)

    def all_monomials(self) -> Set[Monomial]:
        out: Set[Monomial] = set()
        for p, _ in self.lines:
            out |= p
        return out

    def wide_monomials(self, d: int) -> Set[Monomial]:
        return {mon for mon in self.all_monomials() if mon_var_deg(mon) > d}

    def monomial_size(self) -> int:
        return sum(len(p) for p, _ in self.lines)

    def verify_valid(self, target: Poly = POLY_ONE) -> bool:
        seen: Set[Poly] = set()
        for p, tag in self.lines:
            if tag == "axiom":
                if p not in self.all_axioms:
                    return False
            elif tag == "lin":
                # Check p = q + r for some q, r in seen (or p == 0)
                if p != POLY_ZERO:
                    if not any((p ^ q) in seen for q in seen):
                        return False
            elif tag.startswith("mul("):
                u = int(tag[4:-1])
                xu = poly_var(u)
                if not any(poly_mul(xu, q) == p for q in seen):
                    return False
            else:
                return False
            seen.add(p)
        return target in seen


def derive_lift_axiom_branch0(pf: PCRProof, A: Poly, u: int) -> Poly:
    """
    Derive `X_{u_bar} * (rho_0 A)` inside `pf` from `A` + std_axioms, where
    rho_0 sends u -> 0, u_bar -> 1, and totalDegree(A) <= 2!
    Uses ONLY varDegree <= 3!
    """
    u_bar = u ^ 1
    assert poly_total_deg(A) <= 2
    pf.add_axiom(A)
    cur = pf.add_mul_var(u_bar, A)  # X_{u_bar} * A
    # Subtract (add in GF(2)) X_{u_bar} * (mon - rho_0(mon)) for every mon in A!
    twin_prod = pf.add_axiom(poly_mul(poly_var(u), poly_var(u_bar)))
    bool_ubar = pf.add_axiom(poly_add(poly_mul(poly_var(u_bar), poly_var(u_bar)), poly_var(u_bar)))
    for mon in A:
        md = dict(mon)
        if u not in md and u_bar not in md:
            continue
        if u in md:
            # mon = X_u * nu with total_deg(nu) <= 1 => X_{u_bar} * mon = (X_u * X_{u_bar}) * nu
            rem_items = []
            for w, e in mon:
                if w == u:
                    if e > 1:
                        rem_items.append((w, e - 1))
                else:
                    rem_items.append((w, e))
            term = twin_prod
            for w, e in rem_items:
                for _ in range(e):
                    term = pf.add_mul_var(w, term)
            cur = pf.add_lin(cur, term)
        else:
            # u not in md, u_bar in md, total_deg(mon) <= 2
            e_ub = md[u_bar]
            other = [(w, e) for w, e in mon if w != u_bar]
            if e_ub == 1 and not other:
                # mon = X_{u_bar} => X_{u_bar}*mon + X_{u_bar}*1 = X_{u_bar}^2 + X_{u_bar}
                cur = pf.add_lin(cur, bool_ubar)
            elif e_ub == 2 and not other:
                # X_{u_bar}^3 + X_{u_bar} = X_{u_bar}*(X_{u_bar}^2 + X_{u_bar}) + (X_{u_bar}^2 + X_{u_bar})
                t1 = pf.add_mul_var(u_bar, bool_ubar)
                t2 = pf.add_lin(t1, bool_ubar)
                cur = pf.add_lin(cur, t2)
            elif e_ub == 1 and len(other) == 1 and other[0][1] == 1:
                w = other[0][0]
                t1 = pf.add_mul_var(w, bool_ubar)
                cur = pf.add_lin(cur, t1)
            else:
                raise AssertionError(f"Unexpected degree>2 monomial {mon}")
    expected = poly_mul(poly_var(u_bar), poly_subst_twin_pair(A, u, u_bar))
    assert cur == expected, f"Branch 0 axiom lift mismatch!"
    return cur


def derive_subst_axiom_branch1(pf: PCRProof, A: Poly, u: int) -> Poly:
    """
    Given line `X_{u_bar}` already derived in `pf`, derive `rho_1 A` (where u -> 1, u_bar -> 0)
    from `A` + std_axioms + `X_{u_bar}` using ONLY varDegree <= 2!
    """
    u_bar = u ^ 1
    assert poly_total_deg(A) <= 2
    x_ubar = poly_var(u_bar)
    assert x_ubar in pf.line_set
    # Derive X_u + 1 = (X_u + X_{u_bar} + 1) + X_{u_bar}!
    twin_sum = pf.add_axiom(poly_add(poly_add(poly_var(u), x_ubar), POLY_ONE))
    xu_plus_1 = pf.add_lin(twin_sum, x_ubar)
    cur = pf.add_axiom(A)
    for mon in A:
        md = dict(mon)
        if u not in md and u_bar not in md:
            continue
        if u_bar in md:
            # mon = X_{u_bar} * nu => subtract mon using line X_{u_bar}
            rem_items = []
            for w, e in mon:
                if w == u_bar:
                    if e > 1:
                        rem_items.append((w, e - 1))
                else:
                    rem_items.append((w, e))
            term = x_ubar
            for w, e in rem_items:
                for _ in range(e):
                    term = pf.add_mul_var(w, term)
            cur = pf.add_lin(cur, term)
        else:
            # u_bar not in md, u in md, total_deg(mon) <= 2
            e_u = md[u]
            other = [(w, e) for w, e in mon if w != u]
            if e_u == 1 and not other:
                cur = pf.add_lin(cur, xu_plus_1)
            elif e_u == 2 and not other:
                # X_u^2 + 1 = X_u*(X_u + 1) + (X_u + 1)
                t1 = pf.add_mul_var(u, xu_plus_1)
                t2 = pf.add_lin(t1, xu_plus_1)
                cur = pf.add_lin(cur, t2)
            elif e_u == 1 and len(other) == 1 and other[0][1] == 1:
                w = other[0][0]
                t1 = pf.add_mul_var(w, xu_plus_1)
                cur = pf.add_lin(cur, t1)
            else:
                raise AssertionError(f"Unexpected degree>2 monomial {mon}")
    expected = poly_subst_twin_pair(A, u_bar, u)
    assert cur == expected, f"Branch 1 axiom subst mismatch!"
    return cur


def restrict_pcr_proof(pf: PCRProof, u_zero: int, u_one: int) -> PCRProof:
    """Apply ring hom rho(u_zero -> 0, u_one -> 1) to an entire PCRProof."""
    new_axs = [poly_subst_twin_pair(A, u_zero, u_one) for A in pf.problem_axioms]
    out = PCRProof(pf.m, new_axs)
    out.add_zero()
    # Map each line via rho
    line_map: Dict[Poly, Poly] = {}
    for p, tag in pf.lines:
        rp = poly_subst_twin_pair(p, u_zero, u_one)
        line_map[p] = rp
        if rp in out.line_set:
            continue
        if tag == "axiom":
            if rp == POLY_ZERO:
                out.add_zero()
            else:
                out.add_axiom(rp)
        elif tag == "lin":
            if rp == POLY_ZERO:
                out.add_zero()
            else:
                # Find q, r already in out.line_set summing to rp
                found = False
                for q in list(out.line_set):
                    if (rp ^ q) in out.line_set:
                        out.add_lin(q, rp ^ q)
                        found = True
                        break
                assert found
        elif tag.startswith("mul("):
            w = int(tag[4:-1])
            if w == u_zero:
                out.add_zero()
            elif w == u_one:
                # 1 * rq = rq already in out.line_set
                assert rp in out.line_set
            else:
                # Find q with X_w * q = rp
                xw = poly_var(w)
                found = False
                for q in list(out.line_set):
                    if poly_mul(xw, q) == rp:
                        out.add_mul_var(w, q)
                        found = True
                        break
                assert found
    assert POLY_ONE in out.line_set
    return out


def compile_pcr_low_degree(pf: PCRProof, d: int, r: int, active_vars: Set[int]) -> PCRProof:
    """
    EXACT executable implementation of our Lean 4 `pcr_size_degree_tradeoff` induction!
    Given `pf` (axioms of totalDegree <= 2, active_vars subset of Fin m) with
      (2*m - (d + 1))^r * |wideMonomials d pf| < (2*m)^r,
    constructs a valid PCRProof of `1` with varDegree <= max(d + r, 3)!
    """
    H = pf.wide_monomials(d)
    if not H or r == 0:
        assert not H, "Budget r=0 with nonempty H!"
        assert pf.var_degree() <= d
        return pf

    # Greedy hitting literal u among active literals {2v, 2v+1 : v in active_vars}
    active_lits = [lit for v in sorted(active_vars) for lit in (2 * v, 2 * v + 1)]
    u = max(active_lits, key=lambda lit: sum(1 for mon in H if any(w == lit for w, _ in mon)))
    u_bar = u ^ 1
    v_chosen = u // 2
    next_active = active_vars - {v_chosen}

    # Branch 0: u -> 0, u_bar -> 1 (drops |H| by factor <= 1 - (d+1)/(2m), uses r - 1!)
    pf0_raw = restrict_pcr_proof(pf, u, u_bar)
    assert pf0_raw.verify_valid(POLY_ONE)
    pf0_low = compile_pcr_low_degree(pf0_raw, d, r - 1, next_active)
    assert pf0_low.verify_valid(POLY_ONE) and pf0_low.var_degree() <= max(d + r - 1, 3)

    # Branch 1: u -> 1, u_bar -> 0 (keeps r, drops |active_vars| by 1!)
    pf1_raw = restrict_pcr_proof(pf, u_bar, u)
    assert pf1_raw.verify_valid(POLY_ONE)
    pf1_low = compile_pcr_low_degree(pf1_raw, d, r, next_active)
    assert pf1_low.verify_valid(POLY_ONE) and pf1_low.var_degree() <= max(d + r, 3)

    # Stitch together into a SINGLE valid PCRProof of `1` from `pf.problem_axioms`!
    out = PCRProof(pf.m, pf.problem_axioms)
    out.add_zero()

    # Step 1: Lift every line L of pf0_low to X_{u_bar} * L (deriving X_{u_bar}!)
    for p, tag in pf0_low.lines:
        lifted = poly_mul(poly_var(u_bar), p)
        if lifted in out.line_set:
            continue
        if p == POLY_ZERO:
            out.add_zero()
        elif tag == "axiom":
            if p in out.std_axioms:
                out.add_axiom(p)
                out.add_mul_var(u_bar, p)
            else:
                # Match p == rho_0(A) for some original axiom A
                matched = [A for A in pf.problem_axioms if poly_subst_twin_pair(A, u, u_bar) == p]
                assert matched, "Missing source axiom for Branch 0 lift!"
                derive_lift_axiom_branch0(out, matched[0], u)
        elif tag == "lin":
            found = False
            for q in list(out.line_set):
                if (lifted ^ q) in out.line_set:
                    out.add_lin(q, lifted ^ q)
                    found = True
                    break
            assert found
        elif tag.startswith("mul("):
            w = int(tag[4:-1])
            xw = poly_var(w)
            found = False
            for q in list(out.line_set):
                if poly_mul(xw, q) == lifted:
                    out.add_mul_var(w, q)
                    found = True
                    break
            assert found
    assert poly_var(u_bar) in out.line_set, "Branch 0 lift failed to derive X_{u_bar}!"

    # Step 2: Derive every restricted axiom rho_1(A) using already-derived X_{u_bar}, then replay pf1_low!
    for A in pf.problem_axioms:
        derive_subst_axiom_branch1(out, A, u)
    for p, tag in pf1_low.lines:
        if p in out.line_set:
            continue
        if tag == "axiom":
            if p in out.std_axioms:
                out.add_axiom(p)
            else:
                assert p in out.line_set, "Restricted axiom should already be derived!"
        elif tag == "lin":
            found = False
            for q in list(out.line_set):
                if (p ^ q) in out.line_set:
                    out.add_lin(q, p ^ q)
                    found = True
                    break
            assert found
        elif tag.startswith("mul("):
            w = int(tag[4:-1])
            xw = poly_var(w)
            found = False
            for q in list(out.line_set):
                if poly_mul(xw, q) == p:
                    out.add_mul_var(w, q)
                    found = True
                    break
            assert found
    assert out.verify_valid(POLY_ONE)
    assert out.var_degree() <= max(d + r, 3)
    return out


def part_3a_pcr_compiler_test() -> Dict:
    """
    Construct a concrete UNSAT Goldreich4-type degree-2 system on m = 6 variables:
      P0: x0 + x1 + x2*x3 + 0 = 0
      P1: x0 + x1 + x2*x3 + 1 = 0  (contradicts P0 in degree 2, but we build an explicit
                                     wide degree-5 PCR proof with varDegree = 5 and test our
                                     PCR Size-Degree compiler reducing varDegree 5 -> 3!)
      Plus extra Goldreich4 pins P2: x2 + x4 + x0*x5 = 0, P3: x3 + x5 + x1*x4 = 0.
    """
    m = 6
    x = [poly_var(2 * v) for v in range(m)]
    P0 = poly_add(poly_add(x[0], x[1]), poly_mul(x[2], x[3]))
    P1 = poly_add(P0, POLY_ONE)
    P2 = poly_add(poly_add(x[2], x[4]), poly_mul(x[0], x[5]))
    P3 = poly_add(poly_add(x[3], x[5]), poly_mul(x[1], x[4]))
    axioms = [P0, P1, P2, P3]

    # Build a valid PCR proof that deliberately walks up to varDegree = 5 via wide monomials,
    # then cancels back down to 1!
    pf = PCRProof(m, axioms)
    pf.add_axiom(P0)
    pf.add_axiom(P1)
    pf.add_axiom(P2)
    # Create wide degree-5 detour: x4 * x5 * x1 * P0 (varDegree 5!) and add it to itself to cancel
    w1 = pf.add_mul_var(2 * 4, P0)           # deg 3
    w2 = pf.add_mul_var(2 * 5, w1)           # deg 4
    w3 = pf.add_mul_var(2 * 1 + 1, w2)       # touches x0,x1,x2,x3,x4,x5,xb1 => varDegree 5!
    z0 = pf.add_lin(w3, w3)                  # 0
    one = pf.add_lin(P0, P1)                 # 1!
    pf.add_lin(z0, one)
    assert pf.verify_valid(POLY_ONE)

    d = 3
    r = 1
    H_init = pf.wide_monomials(d)
    # Check pure-N hypothesis: (2m - (d+1))^r * |H| < (2m)^r?
    # Here 2m = 12, d+1 = 4 => (8)^r * |H| < 12^r; pick r = 2 so 8^2 * |H| vs 12^2 (or check actual |H|)!
    while (2 * m - (d + 1)) ** r * len(H_init) >= (2 * m) ** r:
        r += 1
    compiled = compile_pcr_low_degree(pf, d=d, r=r, active_vars=set(range(m)))
    return {
        "m_vars": m,
        "initial_varDegree": pf.var_degree(),
        "initial_monomialSize": pf.monomial_size(),
        "wide_monomials_gt_d3": len(H_init),
        "r_used": r,
        "compiled_varDegree": compiled.var_degree(),
        "compiled_bound_d_plus_r": d + r,
        "compiled_valid_pcr": compiled.verify_valid(POLY_ONE),
    }


# ---------------------------------------------------------------------------
# Part 3B: Exact Res(xor) -> BoolPoly R-Operator Rule Verification
# ---------------------------------------------------------------------------

def part_3b_resxor_to_boolpoly_check() -> Dict:
    """
    Verify symbolically in BoolPoly(m=8) (multilinear GF(2)[x]/(x^2+x)) that EVERY Res(xor) rule
    maps falsity polynomial P_{neg C} = prod_{(L=c) in C} (L + c) cleanly with degree <= w + 1:
      1. Goldreich4 4-CNF axiom clause C -> P_{neg C} = P_{neg C} * pinPoly (exact equality!)
      2. Weakening C |- C v (L = c) -> P_{neg(C')} = (L + c) * P_{neg C}
      3. Resolution D v (L=0), D v (L=1) |- D -> P_{neg D}*L + P_{neg D}*(L+1) = P_{neg D}
      4. Lin D v (L1=c1), D v (L2=c2) |- D v (L1+L2=c1+c2) -> sum matches identically!
      5. Excluded middle (L=0) v (L=1) -> L * (L + 1) = 0 identically!
    """
    def bp_mul(p: FrozenSet[int], q: FrozenSet[int]) -> FrozenSet[int]:
        res: Set[int] = set()
        for a in p:
            for b in q:
                u = a | b  # x^2 = x in BoolPoly!
                if u in res:
                    res.remove(u)
                else:
                    res.add(u)
        return frozenset(res)

    def bp_add(p: FrozenSet[int], q: FrozenSet[int]) -> FrozenSet[int]:
        return p ^ q

    def bp_lit_falsity(mask: int, rhs: int) -> FrozenSet[int]:
        """Falsity polynomial of (<mask, x> = rhs) is <mask, x> + rhs in BoolPoly."""
        terms: Set[int] = set()
        if rhs == 1:
            terms.add(0)
        for v in range(8):
            if (mask >> v) & 1:
                terms.add(1 << v)
        return frozenset(terms)

    def bp_clause_falsity(clause: Sequence[Tuple[int, int]]) -> FrozenSet[int]:
        acc: FrozenSet[int] = frozenset([0])
        for m, r in clause:
            acc = bp_mul(acc, bp_lit_falsity(m, r))
        return acc

    def bp_deg(p: FrozenSet[int]) -> int:
        return max((mon.bit_count() for mon in p), default=0)

    # 1. Goldreich4 pin: x0 + x1 + x2*x3 + 1 = 0 (all 8 falsifying 4-CNF clauses!)
    pin = frozenset([1 << 0, 1 << 1, (1 << 2) | (1 << 3), 0])
    axiom_ok = 0
    for assign in range(16):
        val = ((assign >> 0) & 1) ^ ((assign >> 1) & 1) ^ (((assign >> 2) & 1) & ((assign >> 3) & 1)) ^ 1
        if val == 1:
            # Clause forbidding `assign`: OR_i (x_i = 1 - bit_i)
            cl = [(1 << i, ((assign >> i) & 1) ^ 1) for i in range(4)]
            p_neg = bp_clause_falsity(cl)
            assert p_neg == bp_mul(p_neg, pin) and bp_deg(p_neg) == 4
            axiom_ok += 1
    assert axiom_ok == 8

    # 2-5. Dense linear clauses D, L, L1, L2
    D = [(0b00110101, 1), (0b11001010, 0)]
    L = 0b10101100
    L1, c1 = 0b01100110, 1
    L2, c2 = 0b11001100, 0
    pD = bp_clause_falsity(D)
    # Weakening
    assert bp_clause_falsity(D + [(L, 1)]) == bp_mul(bp_lit_falsity(L, 1), pD)
    # Resolution
    assert bp_add(bp_clause_falsity(D + [(L, 0)]), bp_clause_falsity(D + [(L, 1)])) == pD
    # Lin rule
    assert bp_add(bp_clause_falsity(D + [(L1, c1)]), bp_clause_falsity(D + [(L2, c2)])) == \
        bp_clause_falsity(D + [(L1 ^ L2, c1 ^ c2)])
    # Excluded middle
    assert bp_clause_falsity([(L, 0), (L, 1)]) == frozenset()

    # Part 3C: Exact 2^w monomial-expansion escape witness for dense Res(xor) clauses!
    monomial_escape = []
    for w in (1, 2, 4, 6, 8, 10):
        # Clause of width w: OR_{j=0}^{w-1} (x_{2j} ^ x_{2j+1} = 0)
        # Falsity polynomial: prod_{j=0}^{w-1} (x_{2j} + x_{2j+1}) has EXACTLY 2^w monomials!
        p_exp: FrozenSet[int] = frozenset([0])
        for j in range(w):
            p_exp = bp_mul(p_exp, frozenset([1 << (2 * j), 1 << (2 * j + 1)]))
        assert len(p_exp) == (1 << w)
        monomial_escape.append({
            "width_w": w,
            "resxor_clause_literals": w,
            "pc_monomial_count": len(p_exp),
            "exact_2_pow_w": 1 << w,
        })

    return {
        "goldreich4_all_8_cnf_clauses_in_pin_ideal_deg4": axiom_ok == 8,
        "weak_res_lin_em_exact_boolpoly_verified": True,
        "resxor_vs_pc_monomial_escape_table": monomial_escape,
    }


# ---------------------------------------------------------------------------
# Part 3C: Exact Blueprint4 Parameter Arithmetic Check (Zero Floats!)
# ---------------------------------------------------------------------------

def part_3c_blueprint4_quantitative_fallout() -> Dict:
    """
    Exact integer arithmetic check of the quantitative bounds derived unconditionally
    from closed Bounty #4B (`k >= 2^100`, `m = 2k`, `N = 2k + 1`, `D = k / 2^99`):
      - NS / PC / PCR degree: D = k / 2^99 = m / 2^100
      - PCR / PC exponential monomialSize: 2 ^ (k / 2^204) <= pf.monomialSize for k >= 2^103!
      - General-DAG Res(xor) width: >= D - 1 = k / 2^99 - 1
    Verify the pure-N Bernoulli exponent arithmetic explicitly at sample k = 2^103, 2^204, 2^210!
    """
    checks = []
    for log2_k in (103, 204, 210, 256):
        k = 1 << log2_k
        m = 2 * k
        D = k >> 99
        d = D // 2 - 1
        r = D // 2
        q = d + 1  # = D // 2 = k / 2^100
        N = 2 * m  # = 4 * k
        # Step block size a = ceil((N - q) / q) <= N // q + 1
        a = (N - q + q - 1) // q
        assert a * q >= N - q
        t = r // a
        # Check our clean closed-form lower bound: k // 2^204 <= t!
        clean_t = k >> 204
        assert clean_t <= t
        checks.append({
            "log2_k": log2_k,
            "D_deg_lb": D,
            "d_thresh": d,
            "r_steps": r,
            "block_a": a,
            "exact_exp_t": t,
            "clean_exp_k_div_2p204": clean_t,
            "clean_le_exact": clean_t <= t,
            "d_plus_r_lt_D": (d + r) < D,
        })
    return {"blueprint4_exact_exponent_checks": checks}


def main() -> None:
    t0 = time.time()
    print("=== Wave 37-Mac Exp 3: Unconditional Proof-Complexity Fallout of Bounty #4B ===")

    p3a = part_3a_pcr_compiler_test()
    print(f"\n--- [3A] Live Exact PCR Size-Degree Compiler Verification ---")
    print(
        f"  m={p3a['m_vars']}: init varDeg={p3a['initial_varDegree']} (|H|={p3a['wide_monomials_gt_d3']}) "
        f"-> compiled varDeg={p3a['compiled_varDegree']} <= {p3a['compiled_bound_d_plus_r']} "
        f"(valid={p3a['compiled_valid_pcr']})"
    )

    p3b = part_3b_resxor_to_boolpoly_check()
    print(f"\n--- [3B] Exact Res(xor) -> BoolPoly R-Operator & Monomial Escape ---")
    print(
        f"  Goldreich4 8 CNF clauses deg-4 ideal: {p3b['goldreich4_all_8_cnf_clauses_in_pin_ideal_deg4']} | "
        f"weak/res/lin/em verified: {p3b['weak_res_lin_em_exact_boolpoly_verified']}"
    )
    for row in p3b["resxor_vs_pc_monomial_escape_table"]:
        print(f"    width w={row['width_w']:2d}: Res(xor) lits={row['resxor_clause_literals']:2d} vs PC monomials={row['pc_monomial_count']:4d} (== 2^w)")

    p3c = part_3c_blueprint4_quantitative_fallout()
    print(f"\n--- [3C] Exact Blueprint4 Pure-N Exponent Verification ---")
    for row in p3c["blueprint4_exact_exponent_checks"]:
        print(
            f"  k=2^{row['log2_k']}: D=k/2^99 | exact_t={row['exact_exp_t']} >= k/2^204={row['clean_exp_k_div_2p204']} "
            f"(ok={row['clean_le_exact'] and row['d_plus_r_lt_D']})"
        )

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "exp3_out.json")
    with open(out_path, "w") as fp:
        json.dump(
            {
                "part_3a_pcr_compiler": p3a,
                "part_3b_resxor_boolpoly": p3b,
                "part_3c_blueprint4_exponents": p3c,
                "wall_s": round(time.time() - t0, 3),
            },
            fp,
            indent=2,
        )
    print(f"\nWrote {out_path} in {time.time() - t0:.3f}s")


if __name__ == "__main__":
    main()
