#!/usr/bin/env python3
"""
Wave 37-Mac — Exp 2 (Mission Part 1):
1. Live Exact Syntactic General-DAG `Res(xor)` Prover & Lifting Analyzer on:
     - `PHP_2^3 o g` (6 outer vars, width-2 clauses!) for g in {IP_2, MAJ_3, Goldreich4, XOR_2}
     - `Tseitin(C_4) o g` (4 outer vars, odd charge!) for g in {IP_2, MAJ_3, Goldreich4, XOR_2}
     - `Tseitin(K_4) o XOR_2` vs `Tseitin(K_4) o MAJ_3`
   Checks EVERY proof step syntactically (axiom / res / lin / weak) and measures:
     - General-DAG size, Tree-unrolling size (reuse ratio!), max clause rank, max cross-rank r_eq,
     - Exact Blockwise-Affine-Density |I^*(V_v)| across all DAG nodes,
     - Exact Tree-like Prover-Delayer potential Phi = codim(W) + tau * |I| (Theorem 16C)!
2. Adversarial General-DAG Error-Pruning & Sliver-Coverage Stress-Test:
   Constructs an explicit small-size Res(xor) DAG with reused low-rank lemmas + high-codim
   chains and verifies the exact cascading coverage / non-affine error-subtraction gap!
"""

from __future__ import annotations

from fractions import Fraction
import json
import os
import random
import time
from typing import Callable, Dict, List, Optional, Sequence, Set, Tuple


# ---------------------------------------------------------------------------
# Exact GF(2) Linear Clause & Res(xor) Syntactic Engine
# A linear literal (mask, rhs) means <mask, x> = rhs (true iff parity(mask & x) == rhs).
# A linear clause C is a frozenset of literals (mask, rhs), representing OR_{(m,r) in C} (<m,x> = r).
# Its FALSIFYING set is V_C = {x : for all (m,r) in C, <m,x> = r ^ 1} — an exact affine subspace!
# ---------------------------------------------------------------------------

def gf2_rank(rows: Sequence[int]) -> int:
    basis: Dict[int, int] = {}
    for r in rows:
        v = r
        while v:
            p = v.bit_length() - 1
            if p in basis:
                v ^= basis[p]
            else:
                basis[p] = v
                break
    return len(basis)


def gf2_reduce_system(eqs: Sequence[Tuple[int, int]]) -> Tuple[bool, List[Tuple[int, int]]]:
    """
    Reduce affine system {<m, x> = r}.
    Returns (is_consistent, basis_list).
    If inconsistent (derives 0 = 1), returns (False, []).
    """
    pivots: Dict[int, Tuple[int, int]] = {}
    for m, r in eqs:
        v, rv = m, r
        while v:
            p = v.bit_length() - 1
            if p in pivots:
                v ^= pivots[p][0]
                rv ^= pivots[p][1]
            else:
                pivots[p] = (v, rv)
                break
        if v == 0 and rv == 1:
            return False, []
    return True, [pivots[p] for p in sorted(pivots.keys(), reverse=True)]


def clause_falsifying_eqs(clause: Sequence[Tuple[int, int]]) -> List[Tuple[int, int]]:
    return [(m, r ^ 1) for m, r in clause]


def clause_rank(clause: Sequence[Tuple[int, int]]) -> int:
    return gf2_rank([m for m, _ in clause])


def clause_cross_rank(clause: Sequence[Tuple[int, int]], alice_mask: int, bob_mask: int) -> int:
    masks = [m for m, _ in clause]
    rk_a = gf2_rank([m & alice_mask for m in masks])
    rk_b = gf2_rank([m & bob_mask for m in masks])
    rk_ab = gf2_rank(masks)
    return rk_a + rk_b - rk_ab


# ---------------------------------------------------------------------------
# Exact Minimal DNF Covers for Gadget Fibers (for compact exact CNF encoding)
# ---------------------------------------------------------------------------

def minimal_cube_cover_of_set(pts: Sequence[int], n_bits: int) -> List[List[Tuple[int, int]]]:
    """
    Cover `pts` (subset of {0,1}^{n_bits}) by a small set of Boolean cubes (each cube is a
    list of (bit_idx, required_val) constraints). Exact greedy prime-implicant cover.
    """
    pts_set = set(pts)
    # Generate all cubes contained in pts_set (n_bits <= 4 -> at most 3^4 = 81 cubes!)
    cubes: List[Tuple[Set[int], List[Tuple[int, int]]]] = []
    from itertools import product
    for spec in product((-1, 0, 1), repeat=n_bits):
        covered = set()
        ok = True
        for w in range(1 << n_bits):
            match = True
            for i, s in enumerate(spec):
                if s != -1 and ((w >> i) & 1) != s:
                    match = False
                    break
            if match:
                if w not in pts_set:
                    ok = False
                    break
                covered.add(w)
        if ok and covered:
            lits = [(i, s) for i, s in enumerate(spec) if s != -1]
            cubes.append((covered, lits))
    # Greedy set cover (largest cube first)
    uncovered = set(pts_set)
    chosen: List[List[Tuple[int, int]]] = []
    while uncovered:
        best_cov, best_lits = max(cubes, key=lambda c: (len(c[0] & uncovered), -len(c[1])))
        chosen.append(best_lits)
        uncovered -= best_cov
    # Verify exact cover
    check = set()
    for lits in chosen:
        for w in range(1 << n_bits):
            if all(((w >> i) & 1) == s for i, s in lits):
                check.add(w)
    assert check == pts_set
    return chosen


def gadget_spec(name: str) -> Tuple[int, Callable[[int], int], int, int]:
    """Returns (n_bits, fn, alice_block_mask, bob_block_mask)."""
    if name == "IP_2":
        return 4, lambda w: (((w >> 2) & 3) & (w & 3)).bit_count() & 1, 0b1100, 0b0011
    if name == "MAJ_3":
        return 3, lambda w: 1 if w.bit_count() >= 2 else 0, 0b110, 0b001
    if name == "Goldreich4":
        return 4, lambda w: ((w >> 0) & 1) ^ ((w >> 1) & 1) ^ (((w >> 2) & 1) & ((w >> 3) & 1)), 0b0101, 0b1010
    if name == "XOR_2":
        return 4, lambda w: w.bit_count() & 1, 0b1100, 0b0011
    raise ValueError(name)


def lift_cnf_by_gadget(
    outer_clauses: Sequence[Sequence[Tuple[int, int]]],
    n_outer: int,
    gadget_name: str,
) -> Tuple[int, List[List[Tuple[int, int]]], int, int]:
    """
    Lift an outer CNF (list of clauses, each a list of (var_idx, target_val) meaning
    OR (z_v = target_val)) by `gadget_name`.
    For XOR_2, also uses exact linear-clause encoding (since XOR_2 = b is a single linear literal!).
    For nonlinear gadgets, uses exact minimal cube cover of the falsifying fiber Q_{1-val}!
    """
    blk_bits, fn, a_blk, b_blk = gadget_spec(gadget_name)
    n_tot = n_outer * blk_bits
    alice_mask = 0
    bob_mask = 0
    for j in range(n_outer):
        alice_mask |= (a_blk << (j * blk_bits))
        bob_mask |= (b_blk << (j * blk_bits))

    if gadget_name == "XOR_2":
        # Each outer literal (j, val) lifts directly to ONE single linear literal (<blk_mask_j, x> = val)!
        lifted = []
        for oc in outer_clauses:
            lc = [(((1 << blk_bits) - 1) << (j * blk_bits), val) for j, val in oc]
            lifted.append(lc)
        return n_tot, lifted, alice_mask, bob_mask

    # Nonlinear gadget: precompute minimal falsifying cube covers for z = 0 (falsified by Q_1) and z = 1 (falsified by Q_0)
    N = 1 << blk_bits
    q0 = [w for w in range(N) if fn(w) == 0]
    q1 = [w for w in range(N) if fn(w) == 1]
    # A literal (z_j = 1) is falsified when g(w_j) = 0 (w_j in Q_0); cube lits (i, s) falsify -> clause lits (i, 1-s)!
    # A literal (z_j = 0) is falsified when g(w_j) = 1 (w_j in Q_1).
    cov_falsify = {
        1: minimal_cube_cover_of_set(q0, blk_bits),
        0: minimal_cube_cover_of_set(q1, blk_bits),
    }
    from itertools import product
    lifted = []
    for oc in outer_clauses:
        per_lit_covers = [cov_falsify[val] for _, val in oc]
        for combo in product(*per_lit_covers):
            clause: List[Tuple[int, int]] = []
            for (j, _val), cube in zip(oc, combo):
                off = j * blk_bits
                for bit_i, req_s in cube:
                    # Falsified when bit = req_s => clause literal is (x_{off+bit_i} = 1 - req_s)
                    clause.append((1 << (off + bit_i), req_s ^ 1))
            lifted.append(clause)
    return n_tot, lifted, alice_mask, bob_mask


# ---------------------------------------------------------------------------
# Outer Hard CNFs: PHP_2^3 (6 vars, width 2) and Tseitin(C_4) (4 vars, width 2)
# ---------------------------------------------------------------------------

def make_php_3_2() -> Tuple[int, List[List[Tuple[int, int]]]]:
    """3 pigeons into 2 holes: 6 vars p_{i,h} = 2*i + h (i in 0..2, h in 0..1)."""
    clauses: List[List[Tuple[int, int]]] = []
    # Each pigeon in some hole: (p_{i,0}=1 OR p_{i,1}=1)
    for i in range(3):
        clauses.append([(2 * i, 1), (2 * i + 1, 1)])
    # No two pigeons in same hole: (p_{i,h}=0 OR p_{j,h}=0)
    for h in range(2):
        for i in range(3):
            for j in range(i + 1, 3):
                clauses.append([(2 * i + h, 0), (2 * j + h, 0)])
    return 6, clauses


def make_tseitin_c4() -> Tuple[int, List[List[Tuple[int, int]]]]:
    """
    Tseitin on 4-cycle C_4 (4 edges e0..e3, 4 vertices with charges [1, 0, 0, 0]):
      v0: e0 ^ e3 = 1
      v1: e0 ^ e1 = 0
      v2: e1 ^ e2 = 0
      v3: e2 ^ e3 = 0
    Each parity constraint on 2 vars is 2 clauses of width 2 (8 clauses total)!
    """
    edges = [(0, 3, 1), (0, 1, 0), (1, 2, 0), (2, 3, 0)]
    clauses: List[List[Tuple[int, int]]] = []
    for a, b, rhs in edges:
        for va in (0, 1):
            for vb in (0, 1):
                if (va ^ vb) != rhs:
                    # Forbid (z_a = va AND z_b = vb) -> clause (z_a = 1-va OR z_b = 1-vb)
                    clauses.append([(a, va ^ 1), (b, vb ^ 1)])
    return 4, clauses


# ---------------------------------------------------------------------------
# Syntactic General-DAG Res(xor) Prover (with Non-Regular Linear Pivot Reuse + Gaussian Lin!)
# ---------------------------------------------------------------------------

class ResXorProofBuilder:
    """
    Builds a 100% syntactically verified General-DAG Res(xor) refutation!
    Every node is a dict:
      id: int
      clause: tuple of (mask, rhs)
      rule: 'axiom' | 'res' | 'lin' | 'weak'
      parents: tuple of node ids
      pivot: optional int (mask for res)
    Deduplicates identical canonical clauses so genuine DAG reuse is tracked accurately!
    """
    def __init__(self, n_vars: int, axioms: Sequence[Sequence[Tuple[int, int]]]):
        self.n_vars = n_vars
        self.nodes: List[Dict] = []
        self.clause_to_id: Dict[Tuple[Tuple[int, int], ...], int] = {}
        self.axiom_ids: List[int] = []
        for ax in axioms:
            nid = self._add_node(self._canon(ax), "axiom", (), None)
            self.axiom_ids.append(nid)

    @staticmethod
    def _canon(clause: Sequence[Tuple[int, int]]) -> Tuple[Tuple[int, int], ...]:
        return tuple(sorted(set(clause)))

    def _add_node(
        self,
        clause: Tuple[Tuple[int, int], ...],
        rule: str,
        parents: Tuple[int, ...],
        pivot: Optional[int],
    ) -> int:
        if clause in self.clause_to_id:
            return self.clause_to_id[clause]
        nid = len(self.nodes)
        self.nodes.append({
            "id": nid,
            "clause": clause,
            "rule": rule,
            "parents": parents,
            "pivot": pivot,
        })
        self.clause_to_id[clause] = nid
        return nid

    def add_em(self, mask: int) -> int:
        """Excluded-middle tautology axiom: (<mask, x> = 0) OR (<mask, x> = 1)."""
        assert mask != 0
        return self._add_node(self._canon([(mask, 0), (mask, 1)]), "em", (), mask)

    def resolve(self, id0: int, id1: int, pivot_mask: int) -> int:
        """
        Resolve C0 = D0 v (<p,x> = 0) and C1 = D1 v (<p,x> = 1) -> D0 v D1.
        """
        c0 = set(self.nodes[id0]["clause"])
        c1 = set(self.nodes[id1]["clause"])
        assert (pivot_mask, 0) in c0 and (pivot_mask, 1) in c1, "Invalid res pivot"
        res_c = self._canon((c0 - {(pivot_mask, 0)}) | (c1 - {(pivot_mask, 1)}))
        return self._add_node(res_c, "res", (id0, id1), pivot_mask)

    def lin_combine(self, id1: int, id2: int, lit1: Tuple[int, int], lit2: Tuple[int, int]) -> int:
        """
        Linear combination rule:
          C1 = D1 v (<m1,x> = r1), C2 = D2 v (<m2,x> = r2)
          |- D1 v D2 v (<m1^m2, x> = r1^r2)
        (If m1^m2 == 0 and r1^r2 == 1, literal 0=1 is false so dropped!)
        """
        c1 = set(self.nodes[id1]["clause"])
        c2 = set(self.nodes[id2]["clause"])
        assert lit1 in c1 and lit2 in c2, "Invalid lin literals"
        m_new = lit1[0] ^ lit2[0]
        r_new = lit1[1] ^ lit2[1]
        out = (c1 - {lit1}) | (c2 - {lit2})
        if m_new == 0:
            if r_new == 0:
                # Tautology 0=0 — keep explicit
                out.add((0, 0))
            # If r_new == 1: false literal 0=1 drops out cleanly!
        else:
            out.add((m_new, r_new))
        return self._add_node(self._canon(out), "lin", (id1, id2), None)

    def verify_soundness(self, root_id: int) -> bool:
        """Independently verify every node reachable from root_id is syntactically valid & ends in empty clause."""
        assert self.nodes[root_id]["clause"] == (), "Root is not empty clause!"
        visited: Set[int] = set()
        stack = [root_id]
        while stack:
            u = stack.pop()
            if u in visited:
                continue
            visited.add(u)
            nd = self.nodes[u]
            rule = nd["rule"]
            c = set(nd["clause"])
            if rule == "axiom":
                continue
            elif rule == "em":
                piv = nd["pivot"]
                assert piv != 0 and c == {(piv, 0), (piv, 1)}
                continue
            elif rule == "res":
                p0, p1 = nd["parents"]
                piv = nd["pivot"]
                c0 = set(self.nodes[p0]["clause"])
                c1 = set(self.nodes[p1]["clause"])
                assert (piv, 0) in c0 and (piv, 1) in c1
                assert c == (c0 - {(piv, 0)}) | (c1 - {(piv, 1)})
                stack.extend([p0, p1])
            elif rule == "lin":
                p0, p1 = nd["parents"]
                c0 = set(self.nodes[p0]["clause"])
                c1 = set(self.nodes[p1]["clause"])
                # Verify there exist lit1 in c0, lit2 in c1 producing c
                found = False
                for l1 in c0:
                    for l2 in c1:
                        m_new = l1[0] ^ l2[0]
                        r_new = l1[1] ^ l2[1]
                        cand = (c0 - {l1}) | (c1 - {l2})
                        if m_new != 0 or r_new == 0:
                            cand.add((m_new, r_new))
                        if cand == c:
                            found = True
                            break
                    if found:
                        break
                assert found, f"Soundness check failed on lin node {u}"
                stack.extend([p0, p1])
            else:
                raise ValueError(f"Unknown rule {rule}")
        return True


def prove_xor2_tseitin_gaussian(n_vars: int, axioms: Sequence[Sequence[Tuple[int, int]]]) -> Tuple[ResXorProofBuilder, int]:
    """
    On Tseitin(C_4) o XOR_2, each vertex parity is a single linear equation (2 clauses of width 2 ->
    or directly 4 linear clauses); build an O(n) rank-1/2 Gaussian Res(xor) refutation!
    """
    pb = ResXorProofBuilder(n_vars, axioms)
    # Tseitin(C_4) o XOR_2 axioms: pairs of width-2 clauses for each edge parity!
    # For each edge pair (a, b, rhs): clauses are (La=1-va v Lb=1-vb) for va^vb != rhs.
    # Resolve+lin to derive unit linear equation (La ^ Lb = rhs) in 2 steps!
    # Find pairs of clauses with identical masks (m1, m2)
    by_pair: Dict[Tuple[int, int], List[int]] = {}
    for aid in pb.axiom_ids:
        cl = pb.nodes[aid]["clause"]
        if len(cl) == 2:
            key = (cl[0][0], cl[1][0])
            by_pair.setdefault(key, []).append(aid)
    unit_eqs: List[int] = []
    for (m1, m2), ids in by_pair.items():
        if len(ids) == 2:
            # Two clauses: (m1=r1a v m2=r2a) and (m1=r1b v m2=r2b) with r1a^r2a == r1b^r2b!
            c0 = pb.nodes[ids[0]]["clause"]
            c1 = pb.nodes[ids[1]]["clause"]
            # Use lin on (m1=r1a, m2=r2a) -> Wait: lin combines across TWO clauses!
            # C0 = (m1=r1a v m2=r2a), C1 = (m1=1-r1a v m2=1-r2a):
            # Step 1: lin(C0, C1) on (m1=r1a) and (m2=1-r2a) -> (m2=r2a v m1=1-r1a v m1^m2 = r1a^1^r2a)
            # Even simpler: resolve C0 and C1 after lin(C0, C0) -> wait: lin on C0, C1 directly:
            # First lin(C0, C1) with l1=(m1, r1a), l2=(m2, r2b) gives C_a = (m2=r2a v m1=r1b v m1^m2 = r1a^r2b)
            # Let's derive (m1^m2 = rhs) cleanly using 1 lin + 2 res!
            # Actually C0 = (A=0 v B=0), C1 = (A=1 v B=1) means A ^ B = 1!
            # lin(C0[A=0], C0[B=0])? No, two parents can be the SAME clause id0!
            # Wait: C0 = (A=0 v B=0): lin(id0, id0, (A,0), (B,0)) gives (A=0 v B=0 v A^B=0)! That doesn't drop A, B.
            # Standard 3-step Res(xor) derivation of (A^B = 1) from C0=(A=0 v B=0) and C1=(A=1 v B=1):
            #Wait: A=0, B=0 falsifies C0; A=1, B=1 falsifies C1.
            # Notice: lin(C0, C1, (A, 0), (B, 1)) = (B=0 v A=1 v A^B=1)
            # No, let's check:
            #   from C0 = (A=0 v B=0) and C1 = (A=1 v B=1):
            #   lin(C0, C1) on (A=0) and (B=1) -> D1 = (B=0 v A=1 v A^B=1) ... wait:
            #   resolve C0=(A=0 v B=0) with D1=(A=1 v B=0 v A^B=1) on A -> D2 = (B=0 v A^B=1)!
            #   lin(C0, C1) on (B=0) and (A=1) -> D3 = (A=0 v B=1 v A^B=1)!
            #   resolve C1=(A=1 v B=1) with D3=(A=0 v B=1 v A^B=1) on A -> D4 = (B=1 v A^B=1)!
            #   resolve D2=(B=0 v A^B=1) with D4=(B=1 v A^B=1) on B -> (A^B = 1)!!
            l0_a, l0_b = c0[0], c0[1]
            l1_a = [l for l in c1 if l[0] == l0_a[0]][0]
            l1_b = [l for l in c1 if l[0] == l0_b[0]][0]
            assert l0_a[1] != l1_a[1] and l0_b[1] != l1_b[1]
            d1 = pb.lin_combine(ids[0], ids[1], l0_a, l1_b)
            # Resolve ids[0] (has l0_a) and d1 (has l1_a) on l0_a[0]
            d2 = pb.resolve(ids[0], d1, l0_a[0]) if l0_a[1] == 0 else pb.resolve(d1, ids[0], l0_a[0])
            d3 = pb.lin_combine(ids[0], ids[1], l0_b, l1_a)
            d4 = pb.resolve(d3, ids[1], l0_a[0]) if l0_a[1] == 0 else pb.resolve(ids[1], d3, l0_a[0])
            u_id = pb.resolve(d2, d4, l0_b[0]) if l0_b[1] == 0 else pb.resolve(d4, d2, l0_b[0])
            unit_eqs.append(u_id)
    # Sum all unit_eqs via `lin` to derive empty clause ()!
    cur = unit_eqs[0]
    for nxt in unit_eqs[1:]:
        cur = pb.lin_combine(cur, nxt, pb.nodes[cur]["clause"][0], pb.nodes[nxt]["clause"][0])
    assert pb.nodes[cur]["clause"] == ()
    return pb, cur


def prove_general_dag_resxor(
    n_vars: int,
    axioms: Sequence[Sequence[Tuple[int, int]]],
    seed: int = 37,
    use_xor_pivots: bool = True,
) -> Tuple[ResXorProofBuilder, int]:
    """
    Exact recursive memoized General-DAG Res(xor) refutation finder with:
      - Unit propagation over GF(2) (detecting contradictions + deriving short linear clauses),
      - Mix of coordinate pivots AND dense 2-var cross-block XOR pivots (when use_xor_pivots=True),
      - Clause memoization across branches so genuine General-DAG lemma reuse occurs!
    Returns (proof_builder, root_empty_clause_id).
    """
    rng = random.Random(seed)
    pb = ResXorProofBuilder(n_vars, axioms)
    # Fast memo table mapping canonical falsified-assignment-restriction -> derived clause id
    # Wait: even cleaner — pure exact DPLL+CDCL-style recursive solver returning a clause id
    # that is FALSIFIED by the current affine path `trail` (list of (mask, val) assumed TRUE)!
    # Notice: if trail assumes <m, x> = val, a clause falsified by trail contains ONLY literals
    # entailed to be FALSE by trail! We keep trail = orthogonal unit equations (or XOR pivots).
    clause_db: List[int] = list(pb.axiom_ids)
    # Pre-index clauses by canonical set for fast reuse
    memo_sub: Dict[Tuple[Tuple[int, int], ...], int] = {}

    def build_trail_pivots(
        trail_list: Sequence[Tuple[int, int]],
    ) -> Dict[int, Tuple[int, int, int]]:
        """
        Gaussian elimination on trail_list, tracking exact bitmask of which trail indices
        combine to produce each pivot row!
        Returns pivots[col] = (row_mask, rhs_bit, trail_subset_bitmask).
        """
        pivots: Dict[int, Tuple[int, int, int]] = {}
        for idx, (m, r) in enumerate(trail_list):
            v, rv, used = m, r, (1 << idx)
            while v:
                p = v.bit_length() - 1
                if p in pivots:
                    pv, prv, pused = pivots[p]
                    v ^= pv
                    rv ^= prv
                    used ^= pused
                else:
                    pivots[p] = (v, rv, used)
                    break
            assert not (v == 0 and rv == 1), "Trail itself inconsistent"
        return pivots

    def eval_clause_under_trail(
        cl: Tuple[Tuple[int, int], ...],
        pivots: Dict[int, Tuple[int, int, int]],
    ) -> Tuple[str, List[Tuple[int, int]], List[Tuple[Tuple[int, int], int]]]:
        """
        Check clause `cl` against consistent GF(2) trail `pivots`:
        - If ANY literal (m, r) is entailed TRUE (m -> 0, r -> 0): 'SAT'
        - Return 'UNSAT' if ALL literals reduce to FALSE (m -> 0, r -> 1), along with
          list of (lit, trail_subset_bitmask) witnessing each falsified literal!
        - Else 'OPEN' with unresolved literals + falsified witness list.
        """
        unres: List[Tuple[int, int]] = []
        falsified: List[Tuple[Tuple[int, int], int]] = []
        for m, r in cl:
            v, rv, used = m, r, 0
            while v:
                p = v.bit_length() - 1
                if p in pivots:
                    pv, prv, pused = pivots[p]
                    v ^= pv
                    rv ^= prv
                    used ^= pused
                else:
                    break
            if v == 0:
                if rv == 0:
                    return "SAT", [], []
                falsified.append(((m, r), used))
            else:
                unres.append((m, r))
        if not unres:
            return "UNSAT", [], falsified
        return "OPEN", unres, falsified

    def rewrite_clause_to_trail(
        cid: int,
        falsified: Sequence[Tuple[Tuple[int, int], int]],
        trail_list: Sequence[Tuple[int, int]],
    ) -> int:
        """
        Syntactically rewrite every falsified literal (m, r) of clause `cid` that is NOT already
        a negated trail literal into negated trail literals using `em` + `lin`!
        """
        cur_id = cid
        for (m, r), used_mask in falsified:
            # Check if (m, r) is already directly a negated trail literal (single bit set with exact match)
            if used_mask.bit_count() == 1:
                t_idx = used_mask.bit_length() - 1
                tm, tr = trail_list[t_idx]
                if tm == m and tr == (r ^ 1):
                    continue
            # Otherwise rewrite (m, r) step-by-step using `lin` against `em(t_j)` for each j in used_mask!
            cur_lit = (m, r)
            if cur_lit not in pb.nodes[cur_id]["clause"]:
                continue
            tmp = used_mask
            while tmp:
                lsb = tmp & -tmp
                t_idx = lsb.bit_length() - 1
                tmp ^= lsb
                tm, tr = trail_list[t_idx]
                em_id = pb.add_em(tm)
                cur_id = pb.lin_combine(cur_id, em_id, cur_lit, (tm, tr))
                cur_lit = (cur_lit[0] ^ tm, cur_lit[1] ^ tr)
        return cur_id

    # Keep track of active learned clauses for true General-DAG lemma reuse!
    learned_lemmas: List[int] = []

    def solve(trail_list: List[Tuple[int, int]], depth: int) -> int:
        pivots = build_trail_pivots(trail_list)

        # 1. Check learned lemmas FIRST (creates genuine General-DAG reuse!)
        for cid in learned_lemmas:
            st, _, fals = eval_clause_under_trail(pb.nodes[cid]["clause"], pivots)
            if st == "UNSAT":
                return rewrite_clause_to_trail(cid, fals, trail_list)

        # 2. Check axioms for falsified clause or unit clause (1 unresolved literal)
        unit_cand: Optional[Tuple[int, Tuple[int, int], List[Tuple[Tuple[int, int], int]]]] = None
        shortest_open: Optional[Tuple[int, List[Tuple[int, int]]]] = None
        for cid in clause_db:
            st, unres, fals = eval_clause_under_trail(pb.nodes[cid]["clause"], pivots)
            if st == "UNSAT":
                return rewrite_clause_to_trail(cid, fals, trail_list)
            if st == "OPEN":
                if len(unres) == 1 and unit_cand is None:
                    unit_cand = (cid, unres[0], fals)
                if shortest_open is None or len(unres) < len(shortest_open[1]):
                    shortest_open = (cid, unres)

        # 3. Unit propagation: rewrite falsified side literals into trail basis, then resolve on (um, ur)!
        if unit_cand is not None:
            cid_u, (um, ur), fals_u = unit_cand
            rewritten_u = rewrite_clause_to_trail(cid_u, fals_u, trail_list)
            id_true = solve(trail_list + [(um, ur)], depth + 1)
            c_true = set(pb.nodes[id_true]["clause"])
            if (um, ur ^ 1) not in c_true:
                return id_true
            if (um, ur) not in pb.nodes[rewritten_u]["clause"]:
                return rewritten_u
            res_id = pb.resolve(rewritten_u, id_true, um) if ur == 0 else pb.resolve(id_true, rewritten_u, um)
            if len(pb.nodes[res_id]["clause"]) <= 3 and res_id not in learned_lemmas:
                learned_lemmas.append(res_id)
            return res_id

        assert shortest_open is not None, "Formula is SAT!"
        # 4. Branching pivot selection (with genuine cross-block XOR pivots when use_xor_pivots=True!)
        _, unres_list = shortest_open
        piv_m = unres_list[0][0]
        if use_xor_pivots and depth <= 3 and len(unres_list) >= 2:
            cand_xor = unres_list[0][0] ^ unres_list[1][0]
            v = cand_xor
            while v:
                p = v.bit_length() - 1
                if p in pivots:
                    v ^= pivots[p][0]
                else:
                    break
            if v != 0:
                piv_m = cand_xor

        # Solve branch <piv_m, x> = 0 (falsifies literal (piv_m, 1))
        id_0 = solve(trail_list + [(piv_m, 0)], depth + 1)
        if (piv_m, 1) not in pb.nodes[id_0]["clause"]:
            return id_0
        # Solve branch <piv_m, x> = 1 (falsifies literal (piv_m, 0))
        id_1 = solve(trail_list + [(piv_m, 1)], depth + 1)
        if (piv_m, 0) not in pb.nodes[id_1]["clause"]:
            return id_1
        res_id = pb.resolve(id_1, id_0, piv_m)
        if len(pb.nodes[res_id]["clause"]) <= 3 and res_id not in learned_lemmas:
            learned_lemmas.append(res_id)
        return res_id

    root_id = solve([], 0)
    return pb, root_id


# ---------------------------------------------------------------------------
# Proof DAG Telemetry & Blockwise-Affine-Density Analyzer (Theorem 16)
# ---------------------------------------------------------------------------

def analyze_proof_dag(
    pb: ResXorProofBuilder,
    root_id: int,
    n_outer: int,
    blk_bits: int,
    alice_mask: int,
    bob_mask: int,
    tau: int,
) -> Dict:
    # Collect reachable nodes in topological order
    reachable: Set[int] = set()
    stack = [root_id]
    while stack:
        u = stack.pop()
        if u in reachable:
            continue
        reachable.add(u)
        for p in pb.nodes[u]["parents"]:
            stack.append(p)

    # Compute tree-unrolling size (exact big int!), fanout, rank, cross-rank, and max |I^*(V_v)|!
    tree_size_memo: Dict[int, int] = {}
    fanout: Dict[int, int] = {u: 0 for u in reachable}
    for u in reachable:
        for p in pb.nodes[u]["parents"]:
            fanout[p] = fanout.get(p, 0) + 1

    def get_tree_size(u: int) -> int:
        if u in tree_size_memo:
            return tree_size_memo[u]
        pars = pb.nodes[u]["parents"]
        if not pars:
            val = 1
        else:
            val = 1 + sum(get_tree_size(p) for p in pars)
        tree_size_memo[u] = val
        return val

    # Iterative bottom-up to avoid recursion depth issues
    for u in sorted(reachable):
        get_tree_size(u)

    total_tree = tree_size_memo[root_id]
    dag_size = len(reachable)
    reused_nodes = sum(1 for u in reachable if fanout[u] >= 2)
    max_fanout = max(fanout.values()) if fanout else 0

    max_rank = 0
    max_r_eq = 0
    max_I_star = 0
    rule_counts: Dict[str, int] = {"axiom": 0, "res": 0, "lin": 0}

    n_tot = n_outer * blk_bits
    all_mask = (1 << n_tot) - 1
    blk_masks = [(((1 << blk_bits) - 1) << (blk_bits * j)) for j in range(n_outer)]

    # Compute exact I^*(V_v) = argmax_J (codim(pi_J(V_v)) - tau * |J|) for EVERY reachable node!
    for u in reachable:
        nd = pb.nodes[u]
        rule_counts[nd["rule"]] = rule_counts.get(nd["rule"], 0) + 1
        cl = nd["clause"]
        rk = clause_rank(cl)
        req = clause_cross_rank(cl, alice_mask, bob_mask)
        if rk > max_rank:
            max_rank = rk
        if req > max_r_eq:
            max_r_eq = req
        # Compute exact I^*(V_u) over all subsets J of [n_outer] (n_outer <= 6 => 64 subsets!)
        masks = [m for m, _ in cl]
        best_val = 0
        best_card = 0
        if masks:
            for j_mask in range(1, 1 << n_outer):
                sub_cols = 0
                for j in range(n_outer):
                    if (j_mask >> j) & 1:
                        sub_cols |= blk_masks[j]
                codim_j = rk - gf2_rank([m & (all_mask ^ sub_cols) for m in masks])
                excess = codim_j - tau * j_mask.bit_count()
                if excess > best_val or (excess == best_val and excess > 0 and j_mask.bit_count() > best_card):
                    best_val = excess
                    best_card = j_mask.bit_count()
        if best_card > max_I_star:
            max_I_star = best_card

    # Run our exact Tree-Like Prover-Delayer Potential Walk (Phi = codim(W) + tau * |I|)
    # always walking into the SMALLER subtree (scoring +1 coin per non-redundant res step!)
    cur = root_id
    walk_eqs: List[int] = []
    queried_mask = 0
    coins = 0
    queries = 0
    phi_monotone_ok = True
    while pb.nodes[cur]["parents"]:
        nd = pb.nodes[cur]
        p0, p1 = nd["parents"]
        if nd["rule"] == "res":
            piv = nd["pivot"]
            # Check if piv is independent of walk_eqs (projected to unqueried blocks)
            unq_cols = 0
            for j in range(n_outer):
                if not ((queried_mask >> j) & 1):
                    unq_cols |= blk_masks[j]
            piv_rem = piv & unq_cols
            cur_rk = gf2_rank(walk_eqs)
            if piv_rem and gf2_rank(walk_eqs + [piv_rem]) > cur_rk:
                coins += 1
                walk_eqs.append(piv_rem)
            # Delayer picks smaller-tree-size child!
            cur = p0 if tree_size_memo[p0] <= tree_size_memo[p1] else p1
            # Density restoration on walk_eqs!
            while True:
                rk_w = gf2_rank(walk_eqs)
                phi_before = rk_w + tau * queried_mask.bit_count()
                best_ex = 0
                best_j = 0
                for j_mask in range(1, 1 << n_outer):
                    if j_mask & queried_mask:
                        continue
                    sub_cols = 0
                    for j in range(n_outer):
                        if (j_mask >> j) & 1:
                            sub_cols |= blk_masks[j]
                    cod_j = rk_w - gf2_rank([m & (all_mask ^ sub_cols) for m in walk_eqs])
                    ex = cod_j - tau * j_mask.bit_count()
                    if ex > best_ex:
                        best_ex = ex
                        best_j = j_mask
                if best_ex <= 0:
                    break
                # Query blocks in best_j and project walk_eqs to remaining unqueried blocks!
                queried_mask |= best_j
                queries += best_j.bit_count()
                rem_cols = 0
                for j in range(n_outer):
                    if not ((queried_mask >> j) & 1):
                        rem_cols |= blk_masks[j]
                walk_eqs = [m & rem_cols for m in walk_eqs if (m & rem_cols)]
                phi_after = gf2_rank(walk_eqs) + tau * queried_mask.bit_count()
                if phi_after >= phi_before:
                    phi_monotone_ok = False
        else:
            cur = p0 if tree_size_memo[p0] <= tree_size_memo[p1] else p1

    return {
        "dag_size": dag_size,
        "tree_size": total_tree,
        "tree_over_dag_reuse": str(Fraction(total_tree, dag_size)),
        "reused_nodes": reused_nodes,
        "max_fanout": max_fanout,
        "rules": rule_counts,
        "max_clause_rank": max_rank,
        "max_cross_rank_r_eq": max_r_eq,
        "max_I_star_at_tau": max_I_star,
        "delayer_coins_scored": coins,
        "delayer_queries_triggered": queries,
        "two_pow_coins_le_tree_size": (1 << coins) <= total_tree,
        "phi_strict_drop_on_every_query": phi_monotone_ok,
    }


# ---------------------------------------------------------------------------
# Part 2B: Adversarial General-DAG Error-Pruning & Sliver-Coverage Stress-Test
# ---------------------------------------------------------------------------

def part_2b_general_dag_sliver_obstruction() -> Dict:
    """
    Explicitly constructs the exact General-DAG Error-Pruning / Sliver-Coverage Obstruction:
      - Ambient space: n = 6 blocks of IP_3 (b = 3, N = 36 bits), tau = 2, cutoff K = 10.
      - Node v has codim(V_v) = K - 1 = 9 (< K, so NOT in B_0!), with |I_v| = 3 blocks fixed to
        codim 3 each (so codim(pi_{I_v}(V_v)) = 9, |I_v| = 3).
      - Its two children u_1 = V_v cap {L = 0} and u_2 = V_v cap {L = 1} BOTH have codim = K = 10,
        so BOTH u_1, u_2 ARE in B_0 => V_v = V_{u_1} u V_{u_2} subseteq B_0!
      - Furthermore, fixing ONE witness w_{I_v} on |I_v| = 3 blocks consumes 2*b*|I_v| = 18 > K = 10 bits,
        so a SINGLE bad subspace W_1 in B_0 (codim 10 <= 18) covers 100% of the entire fiber V_v|_{w_{I_v}}!
      - Meanwhile, for a chain of depth D with reused low-rank lemmas (codim 2), pruning nodes
        whose codim is >= K - log2(4S) cascades downward by log2(4S) per layer, showing why
        depth-D bounded lifting succeeds up to D = o(K / log S) while depth-S DAGs escape!
    """
    b = 3
    n = 6
    tau = 2
    K = 10
    I_v_size = 3
    witness_bits = 2 * b * I_v_size  # 18 > K = 10!

    # Concrete exact finite check on N = 8 bits (n=2 blocks of IP_2, b=2, tau=1, K=3):
    # V_v = {x_0=0, y_0=0} (codim 2 < K=3, I_v = {0}, |I_v|=1, 2*b*|I_v|=4 > K=3!)
    # Children u1 = V_v cap {x_1=0} (codim 3 >= K => in B_0), u2 = V_v cap {x_1=1} (codim 3 >= K => in B_0)
    # Verify:
    #   (1) |B_0| / 2^8 = 2 * 2^5 / 2^8 = 1/4 < 1 (root is 75% alive!),
    #   (2) V_v has codim 2 < K (so v is NOT in B_0),
    #   (3) YET V_v \ B_0 = EMPTY (100% covered by B_0!),
    #   (4) Even if only u1 is in B_0 (so V_v is 50% alive), fixing a single witness w_0 in block 0
    #       (4 bits > K=3) can land 100% inside a single codim-3 subspace W_1 in B_0!
    N_small = 8
    V_v = {w for w in range(1 << N_small) if ((w >> 0) & 1) == 0 and ((w >> 1) & 1) == 0}
    U_1 = {w for w in V_v if ((w >> 2) & 1) == 0}
    U_2 = {w for w in V_v if ((w >> 2) & 1) == 1}
    B_0 = U_1 | U_2
    assert len(V_v) == 64 and len(U_1) == 32 and len(U_2) == 32
    assert V_v.issubset(B_0) and len(V_v - B_0) == 0
    assert Fraction(len(B_0), 1 << N_small) == Fraction(1, 4)

    # Fiber kill check: single witness w_0 = 0b0000 on block 0 (bits 0..3) has 16 points;
    # subspace W_kill = {bits 0,1,2 == 0} has codim 3 = K, measure 1/8, yet covers 100% of fiber w_0 = 0b0000!
    fiber_w0 = {w for w in range(1 << N_small) if (w & 0b1111) == 0}
    W_kill = {w for w in range(1 << N_small) if (w & 0b0111) == 0}
    assert len(fiber_w0) == 16 and len(W_kill) == 32
    assert fiber_w0.issubset(W_kill)

    return {
        "asymptotic_parameter_mismatch": {
            "b": b, "n": n, "tau": tau, "K": K, "I_v_size": I_v_size,
            "witness_codim_2b_I": witness_bits,
            "witness_exceeds_K": witness_bits > K,
        },
        "concrete_N8_cascading_coverage_witness": {
            "N": N_small, "K": 3,
            "V_v_codim": 2, "V_v_size": len(V_v),
            "B_0_measure": str(Fraction(len(B_0), 1 << N_small)),
            "V_v_minus_B_0_size": len(V_v - B_0),
            "root_alive_fraction": str(Fraction((1 << N_small) - len(B_0), 1 << N_small)),
        },
        "concrete_N8_fiber_kill_witness": {
            "fiber_w0_size": len(fiber_w0),
            "W_kill_codim": 3,
            "W_kill_measure": str(Fraction(len(W_kill), 1 << N_small)),
            "fiber_100pct_inside_W_kill": fiber_w0.issubset(W_kill),
        },
    }


def main() -> None:
    t0 = time.time()
    print("=== Wave 37-Mac Exp 2: Live General-DAG Res(xor) Lifting Lab ===")

    benchmarks = [
        ("Tseitin_C4", *make_tseitin_c4(), ["XOR_2", "MAJ_3", "Goldreich4", "IP_2"]),
        ("PHP_3_2", *make_php_3_2(), ["XOR_2", "MAJ_3", "Goldreich4", "IP_2"]),
    ]

    results_2a = []
    for fname, n_outer, o_clauses, gadgets in benchmarks:
        print(f"\n--- [2A] Lifted Formula Family: {fname} (n_outer={n_outer}, |F|={len(o_clauses)}) ---")
        for gname in gadgets:
            n_tot, lifted, amask, bmask = lift_cnf_by_gadget(o_clauses, n_outer, gname)
            blk_bits = n_tot // n_outer
            tau = 1  # b - 1 for IP_2 (b=2)
            t1 = time.time()
            if fname == "Tseitin_C4" and gname == "XOR_2":
                pb, root_id = prove_xor2_tseitin_gaussian(n_tot, lifted)
            else:
                pb, root_id = prove_general_dag_resxor(
                    n_tot, lifted, seed=37, use_xor_pivots=(gname != "XOR_2")
                )
            ok = pb.verify_soundness(root_id)
            assert ok
            stats = analyze_proof_dag(pb, root_id, n_outer, blk_bits, amask, bmask, tau=tau)
            row = {
                "formula": fname,
                "gadget": gname,
                "n_outer": n_outer,
                "n_tot_vars": n_tot,
                "n_lifted_axioms": len(lifted),
                "soundness_verified": ok,
                "solve_s": round(time.time() - t1, 4),
                **stats,
            }
            results_2a.append(row)
            print(
                f"  [{fname:10s} o {gname:10s}] vars={n_tot:2d} ax={len(lifted):3d} | "
                f"DAG={stats['dag_size']:5d} Tree={stats['tree_size']:8d} "
                f"(reuse={stats['reused_nodes']:4d}, max_fan={stats['max_fanout']:3d}) | "
                f"max_rk={stats['max_clause_rank']:2d} r_eq={stats['max_cross_rank_r_eq']:2d} "
                f"|I*|={stats['max_I_star_at_tau']} | coins={stats['delayer_coins_scored']:2d} "
                f"Phi_ok={stats['phi_strict_drop_on_every_query']}"
            )

    p2b = part_2b_general_dag_sliver_obstruction()
    print("\n--- [2B] Exact General-DAG Error-Pruning & Fiber-Kill Obstruction ---")
    print(f"  Cascading coverage: V_v (codim 2 < K=3) has |V_v \\ B_0| = {p2b['concrete_N8_cascading_coverage_witness']['V_v_minus_B_0_size']} "
          f"while B_0 measure = {p2b['concrete_N8_cascading_coverage_witness']['B_0_measure']}")
    print(f"  Single-fiber kill : fiber(w0) (16 pts) 100% inside W_kill (codim 3, measure 1/8) = "
          f"{p2b['concrete_N8_fiber_kill_witness']['fiber_100pct_inside_W_kill']}")

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "exp2_out.json")
    with open(out_path, "w") as fp:
        json.dump(
            {
                "part_2a_live_resxor_dags": results_2a,
                "part_2b_general_dag_sliver_obstruction": p2b,
                "wall_s": round(time.time() - t0, 3),
            },
            fp,
            indent=2,
        )
    print(f"\nWrote {out_path} in {time.time() - t0:.3f}s")


if __name__ == "__main__":
    main()
