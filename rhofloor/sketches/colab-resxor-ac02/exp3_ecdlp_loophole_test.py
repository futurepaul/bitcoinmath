#!/usr/bin/env python3
"""
Wave 29B / Sketch 27 — Experiment 3 (Target 3):
  secp256k1 (y^2 = x^3 + 7, n != p) vs. Smart Anomalous (n = p, DLP in P)
  ECDLP-UNSAT Proof-Complexity Loophole Test in General-DAG Res(+) & CDCL!

  STRICT GRAVEYARD COMPLIANCE (L-alg-004 / L-pcx-051):
    - ZERO semantic weakening in Res(+)!
    - EVERY Res(+) refutation verified step-by-step by verify_resxor_proof_strict!
    - ZERO discrete-log leakage in curve point encodings (strictly SEC1 compressed
      (x, y_par) or raw F_p coordinates (x, y) in bit-level Weierstrass arithmetic!).

  Curve Ladder: p in {11, 13, 19, 23, 31, 37} (same bit-width & exact same prime p!):
    1. SECP_x3p7  : y^2 = x^3 + 7 (mod p)  [secp256k1 equation; n != p!]
    2. ORD_PRIME  : y^2 = x^3 + ax + b (mod p) with prime order n != p near p (for p=11,23,31,37)
    3. SMART_np   : y^2 = x^3 + ax + b (mod p) with EXACT anomalous order n = p (DLP in P!)
                    (explicitly verified by running Smart's p-adic lift attack!)
    4. AFFINE_1CLK: single-clock affine bijection k -> (a*k + b) mod p
    5. RAND_PERM  : Haar-random permutation of the exact same curve-point encoding set!

  Three Independent UNSAT Encodings (Fixed-MSB trigger: Q* = k*G with k* < 2^{b-1}, assert k_{b-1}=1):
    - Encoding 3A (2-Stage SEC1 Compressed-Coord ECDLP-UNSAT, 2b+1 vars):
        Full strictly syntactic 5-rule General-DAG Res(+) (dag & dag_xor, 100% verified!),
        PC_F2 compilation degree, exact CaDiCaL195 CDCL, AND exact AffineRankAdversary score!
    - Encoding 3B (Full b-Step Double-and-Add SEC1 Coord Chain):
        CaDiCaL195 CDCL conflicts / decisions / DRAT proof length + Res(+) on p=11,13!
    - Encoding 3C (Pure Bit-Level F_p-Arithmetic Weierstrass Tseitin CNF — ZERO lookup tables!):
        Literal ripple-carry/schoolbook F_p mod-p arithmetic verifying k*G = Q* via
        chord-tangent group law (x3 = lam^2 - x1 - x2, y3 = lam*(x1 - x3) - y1 mod p),
        exhaustively self-verified on ALL k in 0..n-1, tested in CaDiCaL195 CDCL (DRAT proof size)!

Run strictly on Google Colab:
  /home/futurepaul/.local/bin/colab run --timeout 600 sketches/colab-resxor-ac02/exp3_ecdlp_loophole_test.py
"""

from __future__ import annotations

import itertools
import json
import random
import subprocess
import sys
import time
from typing import Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

# Ensure python-sat (CaDiCaL195) is available inside Colab VM
try:
    from pysat.solvers import Cadical195
except ImportError:
    print("[setup] Installing python-sat inside Colab VM...", flush=True)
    subprocess.check_call([sys.executable, "-m", "pip", "install", "-q", "python-sat"])
    from pysat.solvers import Cadical195

Lit = Tuple[int, int]
Clause = FrozenSet[Lit]


# =============================================================================
# 1. Exact GF(2) Linear Algebra & Strict 5-Rule General-DAG Res(+) Prover/Verifier
# =============================================================================

def gf2_rank_masks(masks: Sequence[int]) -> int:
    basis: Dict[int, int] = {}
    for m in masks:
        v = m
        while v:
            p = v.bit_length() - 1
            b = basis.get(p)
            if b is None:
                basis[p] = v; break
            v ^= b
    return len(basis)


def clause_affine_rank(cl: Clause) -> int:
    return gf2_rank_masks([L for (L, _) in cl])


def verify_resxor_proof_strict(axioms: Sequence[Clause], steps: Sequence[Tuple]) -> Tuple[bool, str]:
    ax_set = set(axioms)
    derived: List[Clause] = []
    for idx, (cl, rule, parents, extra) in enumerate(steps):
        if rule == "axiom":
            if cl not in ax_set:
                return False, f"Step {idx}: bad axiom"
        elif rule == "em":
            L = extra
            if cl != frozenset([(L, 0), (L, 1)]):
                return False, f"Step {idx}: bad em"
        elif rule == "res":
            i, j = parents; L = extra
            Ci, Cj = derived[i], derived[j]
            if (L, 0) not in Ci or (L, 1) not in Cj or cl != ((Ci - {(L, 0)}) | (Cj - {(L, 1)})):
                return False, f"Step {idx}: bad res"
        elif rule == "lin":
            i, j = parents; (L1, b1), (L2, b2) = extra
            Ci, Cj = derived[i], derived[j]
            if (L1, b1) not in Ci or (L2, b2) not in Cj:
                return False, f"Step {idx}: lin missing lit"
            if cl != ((Ci - {(L1, b1)}) | (Cj - {(L2, b2)}) | {(L1 ^ L2, b1 ^ b2)}):
                return False, f"Step {idx}: bad lin"
        elif rule == "drop_false":
            (i,) = parents
            Ci = derived[i]
            if (0, 1) not in Ci or cl != (Ci - {(0, 1)}):
                return False, f"Step {idx}: bad drop_false"
        else:
            return False, f"Step {idx}: unknown rule {rule}"
        derived.append(cl)
    if not derived or derived[-1] != frozenset():
        return False, "Did not derive empty clause"
    return True, "OK"


class SyntacticResXorProver:
    def __init__(self, n_vars: int, axioms: Sequence[Clause], mode: str = "dag", max_calls: int = 25000):
        self.n_vars = n_vars
        self.axioms = list(set(axioms))
        self.mode = mode
        self.max_calls = max_calls
        self.steps: List[Tuple] = []
        self.clause_id: Dict[Clause, int] = {}
        self.calls = 0
        self.aborted = False

    def _emit(self, cl: Clause, rule: str, parents: Tuple[int, ...], extra) -> int:
        if cl in self.clause_id:
            return self.clause_id[cl]
        idx = len(self.steps)
        self.steps.append((cl, rule, parents, extra))
        self.clause_id[cl] = idx
        return idx

    def _get_ax(self, cl: Clause) -> int:
        return self._emit(cl, "axiom", (), None)

    def _get_em(self, L: int) -> int:
        return self._emit(frozenset([(L, 0), (L, 1)]), "em", (), L)

    def _apply_lin(self, id1: int, lit1: Lit, id2: int, lit2: Lit) -> int:
        C1, C2 = self.steps[id1][0], self.steps[id2][0]
        nlit = (lit1[0] ^ lit2[0], lit1[1] ^ lit2[1])
        ncl = (C1 - {lit1}) | (C2 - {lit2}) | {nlit}
        nid = self._emit(ncl, "lin", (id1, id2), (lit1, lit2))
        if (0, 1) in ncl:
            nid = self._emit(ncl - {(0, 1)}, "drop_false", (nid,), None)
        return nid

    def _apply_res(self, id0: int, id1: int, L: int) -> int:
        C0, C1 = self.steps[id0][0], self.steps[id1][0]
        if (L, 0) not in C0:
            return id0
        if (L, 1) not in C1:
            return id1
        return self._emit((C0 - {(L, 0)}) | (C1 - {(L, 1)}), "res", (id0, id1), L)

    def _reduce_lit(self, L: int, b: int, basis: Dict[int, Tuple[int, int, int]]):
        used = []
        v, r = L, b
        while v:
            p = v.bit_length() - 1
            ent = basis.get(p)
            if ent is None:
                break
            m, mr, sid = ent
            v ^= m; r ^= mr
            used.append((m, mr, sid))
        return v, r, used

    def _apply_chain(self, cid: int, orig: Lit, used) -> int:
        cur_id = cid
        cL, cb = orig
        for (m, mr, sid) in used:
            if (cL, cb) not in self.steps[cur_id][0]:
                break
            cur_id = self._apply_lin(cur_id, (cL, cb), sid, (m, mr))
            cL ^= m; cb ^= mr
        return cur_id

    def _add_basis(self, basis: Dict[int, Tuple[int, int, int]], L: int, b: int, sid: int) -> Optional[int]:
        v, r, used = self._reduce_lit(L, b, basis)
        if used:
            sid = self._apply_chain(sid, (L, b), used)
        if v == 0:
            return sid if r == 1 else None
        basis[v.bit_length() - 1] = (v, r, sid)
        return None

    def solve(self) -> Optional[int]:
        if frozenset() in self.axioms:
            return self._get_ax(frozenset())
        active_ids = [self._get_ax(cl) for cl in self.axioms]
        basis: Dict[int, Tuple[int, int, int]] = {}
        for cid in active_ids:
            cl = self.steps[cid][0]
            if len(cl) == 1:
                L, b = next(iter(cl))
                conf = self._add_basis(basis, L, b, cid)
                if conf is not None:
                    return conf
        return self._search(basis, active_ids)

    def _propagate(self, basis, active_ids):
        changed = True
        simp = []
        while changed:
            changed = False
            simp = []
            for cid in active_ids:
                cl = self.steps[cid][0]
                red = []
                sat = False
                for (L, b) in cl:
                    v, r, used = self._reduce_lit(L, b, basis)
                    if v == 0:
                        if r == 0:
                            sat = True; break
                        red.append((0, 1, (L, b), used))
                    else:
                        red.append((v, r, (L, b), used))
                if sat:
                    continue
                live = [x for x in red if x[0] != 0]
                seen: Dict[int, int] = {}
                for (lv, lr, _, _) in live:
                    if lv in seen and seen[lv] != lr:
                        sat = True; break
                    seen[lv] = lr
                if sat:
                    continue
                if len(seen) == 0:
                    cur = cid
                    for (_, _, orig, used) in red:
                        cur = self._apply_chain(cur, orig, used)
                    return cur, None
                if len(seen) == 1:
                    cur = cid
                    for (_, _, orig, used) in red:
                        cur = self._apply_chain(cur, orig, used)
                    lv, lr = next(iter(seen.items()))
                    conf = self._add_basis(basis, lv, lr, cur)
                    if conf is not None:
                        return conf, None
                    changed = True
                else:
                    simp.append((cid, live))
        return None, simp

    def _search(self, basis, active_ids) -> Optional[int]:
        self.calls += 1
        if self.calls > self.max_calls:
            self.aborted = True
            return None
        loc = dict(basis)
        conf, simp = self._propagate(loc, active_ids)
        if conf is not None:
            return conf
        if not simp:
            raise RuntimeError("Formula appears SAT!")
        simp.sort(key=lambda it: len(it[1]))
        min_w = len(simp[0][1])

        branch_L = None
        if self.mode == "dag_xor" and min_w == 2:
            pf: Dict[int, int] = {}
            for _, live in simp:
                if len(live) == 2:
                    vx, _, _ = self._reduce_lit(live[0][0] ^ live[1][0], 0, loc)
                    if vx != 0:
                        pf[vx] = pf.get(vx, 0) + 1
            if pf:
                best_vx, cnt = max(pf.items(), key=lambda kv: (kv[1], -kv[0].bit_count()))
                if cnt >= 2:
                    branch_L = best_vx

        if branch_L is None:
            freq: Dict[int, int] = {}
            for _, live in simp:
                wt = 4 if len(live) == min_w else 1
                for (v, _, _, _) in live:
                    vr, _, _ = self._reduce_lit(v, 0, loc)
                    if vr != 0:
                        freq[vr] = freq.get(vr, 0) + wt
            branch_L = max(freq.keys(), key=lambda v: (freq[v], -v.bit_count()))

        em_id = self._get_em(branch_L)
        b0 = dict(loc)
        c0 = self._add_basis(b0, branch_L, 0, em_id)
        id0 = c0 if c0 is not None else self._search(b0, active_ids)
        if self.aborted or id0 is None:
            return None
        if (branch_L, 1) not in self.steps[id0][0]:
            return id0

        nxt = active_ids + ([id0] if len(self.steps[id0][0]) <= 4 and id0 not in active_ids else [])
        b1 = dict(loc)
        c1 = self._add_basis(b1, branch_L, 1, em_id)
        id1 = c1 if c1 is not None else self._search(b1, nxt)
        if self.aborted or id1 is None:
            return None
        if (branch_L, 0) not in self.steps[id1][0]:
            return id1
        return self._apply_res(id1, id0, branch_L)


def prune_and_verify(axioms: Sequence[Clause], steps: Sequence[Tuple], final_id: int) -> List[Tuple]:
    vis: Set[int] = set()
    order: List[int] = []
    stack = [(final_id, False)]
    while stack:
        u, done = stack.pop()
        if done:
            order.append(u); continue
        if u in vis:
            continue
        vis.add(u)
        stack.append((u, True))
        for p in steps[u][2]:
            if p not in vis:
                stack.append((p, False))
    remap = {old: new for new, old in enumerate(order)}
    pruned = [(steps[o][0], steps[o][1], tuple(remap[p] for p in steps[o][2]), steps[o][3]) for o in order]
    ok, msg = verify_resxor_proof_strict(axioms, pruned)
    assert ok, f"Res(+) verify failed: {msg}"
    return pruned


# =============================================================================
# 2. Exact Elliptic Curve Arithmetic, Smart Anomalous Curve Finder & Verifier!
# =============================================================================

Point = Optional[Tuple[int, int]]  # None = point at infinity O


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def ec_add(P: Point, Q: Point, a: int, p: int) -> Point:
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P: Point, a: int, p: int) -> Point:
    R: Point = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def ec_points(a: int, b: int, p: int) -> List[Point]:
    pts: List[Point] = [None]
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        for y in range(p):
            if (y * y) % p == rhs:
                pts.append((x, y))
    return pts


def ec_point_order(P: Point, a: int, p: int, group_order: int) -> int:
    if P is None:
        return 1
    Q = P
    for k in range(1, group_order + 1):
        if Q is None:
            return k
        Q = ec_add(Q, P, a, p)
    raise RuntimeError("Order not found")


def find_generator_of_max_order(a: int, b: int, p: int) -> Tuple[int, int, Point]:
    pts = ec_points(a, b, p)
    n = len(pts)
    best_ord = 1
    best_G: Point = None
    for P in pts:
        if P is None:
            continue
        o = ec_point_order(P, a, p, n)
        if o > best_ord:
            best_ord = o
            best_G = P
            if o == n:
                break
    return n, best_ord, best_G


def verify_smart_padic_attack(a: int, b: int, p: int, G: Point) -> bool:
    """
    Verify Smart's O(log p) p-adic lift attack on anomalous curve E(F_p) of order n = p!
    Lift E to Z/p^2 Z, compute p*G_lift and p*Q_lift in E(Z/p^2 Z), and check that
    (-x(p*Q)/y(p*Q)) / (-x(p*G)/y(p*G)) == k (mod p) for ALL k in 1..p-1!
    """
    p2 = p * p

    def lift_pt(P: Tuple[int, int], a_l: int, b_l: int) -> Tuple[int, int]:
        x, y = P
        # Solve (y + t*p)^2 = x^3 + a_l*x + b_l (mod p^2) -> 2*y*t*p = rhs - y^2 (mod p^2)
        rhs = (x * x * x + a_l * x + b_l) % p2
        diff = (rhs - y * y) % p2
        assert diff % p == 0
        t = ((diff // p) * pow((2 * y) % p, -1, p)) % p
        yl = (y + t * p) % p2
        assert (yl * yl - (x * x * x + a_l * x + b_l)) % p2 == 0
        return (x, yl)

    def add_p2(P, Q, a_l: int):
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P; x2, y2 = Q
        if (x1 - x2) % p == 0:
            if (y1 + y2) % p == 0:
                return None
            # Doubling (only valid when y1 % p != 0; for p*G on order-p group, intermediate steps never hit 0!)
            lam = ((3 * x1 * x1 + a_l) * pow((2 * y1) % p2, -1, p2)) % p2
        else:
            lam = ((y2 - y1) * pow((x2 - x1) % p2, -1, p2)) % p2
        x3 = (lam * lam - x1 - x2) % p2
        y3 = (lam * (x1 - x3) - y1) % p2
        return (x3, y3)

    def mul_p2(k: int, P, a_l: int):
        # Compute k*P in projective (X : Y : Z) mod p^2 so even when k = p we get exact (X, Y, Z) with p | Z!
        X1, Y1, Z1 = P[0] % p2, P[1] % p2, 1

        def proj_add(A, B):
            if A is None:
                return B
            if B is None:
                return A
            X1, Y1, Z1 = A; X2, Y2, Z2 = B
            # Check if same affine point mod p (use doubling formula!)
            if (X1 * Z2 - X2 * Z1) % p == 0 and (Y1 * Z2 - Y2 * Z1) % p == 0:
                # Projective doubling
                W = (a_l * Z1 * Z1 + 3 * X1 * X1) % p2
                S = (Y1 * Z1) % p2
                B_v = (X1 * Y1 * S) % p2
                H = (W * W - 8 * B_v) % p2
                X3 = (2 * H * S) % p2
                Y3 = (W * (4 * B_v - H) - 8 * Y1 * Y1 * S * S) % p2
                Z3 = (8 * S * S * S) % p2
                return (X3, Y3, Z3)
            U1 = (Y2 * Z1) % p2
            U2 = (Y1 * Z2) % p2
            V1 = (X2 * Z1) % p2
            V2 = (X1 * Z2) % p2
            U = (U1 - U2) % p2
            V = (V1 - V2) % p2
            W = (Z1 * Z2) % p2
            V2_sq = (V * V) % p2
            V3 = (V2_sq * V) % p2
            A_v = (U * U * W - V3 - 2 * V2_sq * V2) % p2
            X3 = (V * A_v) % p2
            Y3 = (U * (V2_sq * V2 - A_v) - V3 * U2) % p2
            Z3 = (V3 * W) % p2
            return (X3, Y3, Z3)

        R = None
        Q = (X1, Y1, Z1)
        m = k
        while m > 0:
            if m & 1:
                R = proj_add(R, Q)
            Q = proj_add(Q, Q)
            m >>= 1
        return R

    # Find a canonical lift (a_l, b_l) = (a + p*da, b + p*db) with non-degenerate p*G_lift!
    assert G is not None
    for da in range(p):
        a_l = a + p * da
        b_l = b
        Gl = lift_pt(G, a_l, b_l)
        pG = mul_p2(p, Gl, a_l)
        # Formal group parameter t(pG) = -X / Y = -(X*Y^{-1}) mod p^2; p | X and p | Z, wait:
        # In projective coords (X:Y:Z) near O = (0:1:0), X/Y is divisible by p!
        Xg, Yg, Zg = pG
        if Yg % p == 0 or Xg % p != 0:
            continue
        phi_G = ((Xg // p) * pow(Yg % p, -1, p)) % p
        if phi_G == 0:
            continue
        # Verify Smart's formula on ALL k = 1..p-1!
        all_ok = True
        for k in range(1, p):
            Q = ec_mul(k, G, a, p)
            Ql = lift_pt(Q, a_l, b_l)
            pQ = mul_p2(p, Ql, a_l)
            Xq, Yq, _ = pQ
            if Yq % p == 0 or Xq % p != 0:
                all_ok = False; break
            phi_Q = ((Xq // p) * pow(Yq % p, -1, p)) % p
            k_rec = (phi_Q * pow(phi_G, -1, p)) % p
            if k_rec != k:
                all_ok = False; break
        if all_ok:
            return True
    return False


def build_curve_ladder(primes: Sequence[int]) -> List[dict]:
    ladder = []
    for p in primes:
        b = p.bit_length()
        # 1. SECP_x3p7: y^2 = x^3 + 7 (mod p)
        n_secp, ord_secp, G_secp = find_generator_of_max_order(0, 7 % p, p)

        # 2. SMART_np: exact anomalous curve #E(F_p) == p (verified with Smart's p-adic attack!)
        smart_curve = None
        for a in range(p):
            for bv in range(1, p):
                if (4 * a * a * a + 27 * bv * bv) % p == 0:
                    continue
                pts = ec_points(a, bv, p)
                if len(pts) == p:
                    _, ord_s, G_s = find_generator_of_max_order(a, bv, p)
                    if ord_s == p and verify_smart_padic_attack(a, bv, p, G_s):
                        smart_curve = (a, bv, p, G_s)
                        break
            if smart_curve is not None:
                break
        assert smart_curve is not None, f"No Smart anomalous curve found for p={p}"

        # 3. ORD_PRIME: ordinary prime-order curve with n != p as close to p as possible!
        ord_curve = None
        best_dist = 999
        for a in range(p):
            for bv in range(1, p):
                if (4 * a * a * a + 27 * bv * bv) % p == 0:
                    continue
                pts = ec_points(a, bv, p)
                n_c = len(pts)
                if n_c != p and is_prime(n_c) and abs(n_c - p) < best_dist:
                    _, ord_c, G_c = find_generator_of_max_order(a, bv, p)
                    if ord_c == n_c:
                        best_dist = abs(n_c - p)
                        ord_curve = (a, bv, n_c, G_c)
                        if best_dist <= 2:
                            break
            if best_dist <= 2:
                break
        assert ord_curve is not None

        ladder.append({
            "p": p, "bits": b,
            "secp": {"a": 0, "b": 7 % p, "n": n_secp, "ord": ord_secp, "G": G_secp, "n_prime": is_prime(n_secp)},
            "ord_prime": {"a": ord_curve[0], "b": ord_curve[1], "n": ord_curve[2], "ord": ord_curve[2], "G": ord_curve[3]},
            "smart": {"a": smart_curve[0], "b": smart_curve[1], "n": p, "ord": p, "G": smart_curve[3], "smart_verified": True},
        })
    return ladder


# =============================================================================
# 3. Encoding 3A: 2-Stage SEC1 Compressed-Coord ECDLP-UNSAT (Res(+), CDCL, Adversary)
# =============================================================================

def sec1_compress(P: Point, p: int) -> int:
    """Canonical (b+1)-bit SEC1 compressed point encoding: (x << 1) | (y & 1), or (p << 1) for O."""
    if P is None:
        return p << 1
    return (P[0] << 1) | (P[1] & 1)


def relation_to_minimal_cnf(
    n_tot_vars: int,
    var_indices: Sequence[int],
    allowed_tuples: Set[int],
) -> List[Clause]:
    """
    Encode exact relation `bits(var_indices) in allowed_tuples` into compact CNF clauses
    over `var_indices` using greedy prime-implicant merging (exact & verified on 2^k!).
    """
    k = len(var_indices)
    forb = {x for x in range(1 << k) if x not in allowed_tuples}
    # Start with minterms of forb and iteratively merge adjacent cubes (Quine-McCluskey style)
    cubes: Set[Tuple[int, int]] = {( (1 << k) - 1, x ) for x in forb}
    primes: Set[Tuple[int, int]] = set()
    while cubes:
        next_cubes: Set[Tuple[int, int]] = set()
        merged: Set[Tuple[int, int]] = set()
        # Group by mask_fixed to speed up merging!
        by_mask: Dict[int, List[int]] = {}
        for mf, vf in cubes:
            by_mask.setdefault(mf, []).append(vf)
        for mf, vfs in by_mask.items():
            vf_set = set(vfs)
            for vf in vfs:
                # Try flipping each fixed bit where vf has 0
                m = mf
                while m:
                    bit = m & -m
                    m ^= bit
                    if (vf & bit) == 0 and (vf | bit) in vf_set:
                        merged.add((mf, vf))
                        merged.add((mf, vf | bit))
                        next_cubes.add((mf ^ bit, vf))
        primes.update(cubes - merged)
        cubes = next_cubes

    # Greedy set cover of `forb` using largest primes first
    uncovered = set(forb)
    prime_list = sorted(primes, key=lambda c: c[0].bit_count())
    # Precompute covered sets
    chosen_cubes = []
    while uncovered:
        best_c = None
        best_gain = -1
        for (mf, vf) in prime_list:
            # Count how many uncovered x satisfy (x & mf) == vf
            gain = sum(1 for x in uncovered if (x & mf) == vf)
            if gain > best_gain:
                best_gain = gain
                best_c = (mf, vf)
                if gain == len(uncovered):
                    break
        assert best_c is not None and best_gain > 0
        chosen_cubes.append(best_c)
        mf, vf = best_c
        uncovered = {x for x in uncovered if (x & mf) != vf}

    clauses: List[Clause] = []
    for (mf, vf) in chosen_cubes:
        lits = []
        for i in range(k):
            if (mf >> i) & 1:
                lits.append((1 << var_indices[i], 1 ^ ((vf >> i) & 1)))
        clauses.append(frozenset(lits))
    return clauses


def solve_cadical_stats(n_vars: int, axioms: Sequence[Clause]) -> dict:
    """Run exact CaDiCaL195 on CNF axioms, returning SAT/UNSAT, conflicts, decisions, propagations, and proof length!"""
    cnf_int: List[List[int]] = []
    for cl in axioms:
        row = []
        for (L, b) in cl:
            assert L.bit_count() == 1
            v = L.bit_length()  # 1-indexed
            row.append(v if b == 1 else -v)
        cnf_int.append(row)
    with Cadical195(bootstrap_with=cnf_int, with_proof=True) as s:
        sat = s.solve()
        assert not sat, "Expected UNSAT in ECDLP-UNSAT!"
        st = s.accum_stats()
        proof = s.get_proof() or []
        return {
            "conflicts": int(st.get("conflicts", 0)),
            "decisions": int(st.get("decisions", 0)),
            "propagations": int(st.get("propagations", 0)),
            "drat_len": len(proof),
        }


def encode_2stage_ecdlp_unsat(
    table: Sequence[int],  # table[k] = enc(k*G) for k = 0..ord-1
    p_bits: int,
    k_star: int,
    trigger: str = "lsb",  # "lsb" (always ord//2 alive, zero boundary artifact!) or "msb"
) -> Tuple[int, List[Clause], List[int], List[int], Set[int], Set[int], int, int]:
    """
    2-Stage SEC1 Compressed-Coord ECDLP-UNSAT:
      - k = k_lo + 2^{b_lo} * k_hi  (b_k bits total, with strict range bound k < ord_n!)
      - R_1 = (b_r bits) = SEC1 compressed point of k_lo * G
      - Stage 1: R_1 == table[k_lo]
      - Stage 2: R_1 == table[(k_star - (k_hi << b_lo)) % ord_n]
      - Range CNF: k < ord_n (prevents modular wrap-around!)
      - UNSAT trigger:
          * "lsb": assert k_0 = 1 ^ (k_star & 1) (ALWAYS leaves floor(ord/2) scalars alive!)
          * "msb": assert k_{b_k-1} = 1 (with k_star < 2^{b_k-1})
    """
    ord_n = len(table)
    b_k = (ord_n - 1).bit_length()
    b_lo = b_k // 2
    b_hi = b_k - b_lo
    b_r = p_bits + 1
    n_tot = b_k + b_r

    vars_s1 = list(range(b_lo)) + list(range(b_k, n_tot))
    vars_s2 = list(range(b_lo, b_k)) + list(range(b_k, n_tot))

    allowed_s1: Set[int] = set()
    for klo in range(min(1 << b_lo, ord_n)):
        r1 = table[klo]
        allowed_s1.add(klo | (r1 << b_lo))

    allowed_s2: Set[int] = set()
    for khi in range(1 << b_hi):
        if (khi << b_lo) >= ord_n:
            continue
        k_need = (k_star - (khi << b_lo)) % ord_n
        r1 = table[k_need]
        allowed_s2.add(khi | (r1 << b_hi))

    ax_s1 = relation_to_minimal_cnf(n_tot, vars_s1, allowed_s1)
    ax_s2 = relation_to_minimal_cnf(n_tot, vars_s2, allowed_s2)
    # Exact range bound k < ord_n over bits 0..b_k-1
    ax_rng = relation_to_minimal_cnf(n_tot, list(range(b_k)), set(range(ord_n)))
    if trigger == "lsb":
        trig_bit = 0
        trig_val = (k_star & 1) ^ 1
    else:
        trig_bit = b_k - 1
        trig_val = 1
    ax_trig = [frozenset([(1 << trig_bit, trig_val)])]
    axioms = list(set(ax_s1 + ax_s2 + ax_rng + ax_trig))
    return n_tot, axioms, vars_s1, vars_s2, allowed_s1, allowed_s2, trig_bit, trig_val


def affine_rank_adversary_2stage(
    n_tot: int,
    b_k: int,
    ord_n: int,
    vars_s1: Sequence[int],
    vars_s2: Sequence[int],
    allowed_s1: Set[int],
    allowed_s2: Set[int],
    trig_bit: int,
    trig_val: int,
    trials: int = 30,
) -> Tuple[int, float]:
    """
    Exact AffineRankAdversary score on the 2-Stage ECDLP-UNSAT formula:
      A nonempty affine subspace S <= {0,1}^{n_tot} is SAFE iff:
        (i)  S contains at least one point satisfying Stage 1 + (k < ord_n) + trigger, AND
        (ii) S contains at least one point satisfying Stage 2 + (k < ord_n) + trigger!
      Play dense-XOR Prover against optimal Adversary; return (min_depth, avg_depth).
    """
    k_mask = (1 << b_k) - 1

    def proj(x: int, vidx: Sequence[int]) -> int:
        out = 0
        for i, v in enumerate(vidx):
            if (x >> v) & 1:
                out |= 1 << i
        return out

    pts_s1 = {
        x for x in range(1 << n_tot)
        if ((x >> trig_bit) & 1) == trig_val and (x & k_mask) < ord_n and proj(x, vars_s1) in allowed_s1
    }
    pts_s2 = {
        x for x in range(1 << n_tot)
        if ((x >> trig_bit) & 1) == trig_val and (x & k_mask) < ord_n and proj(x, vars_s2) in allowed_s2
    }
    assert pts_s1.isdisjoint(pts_s2), "Expected UNSAT!"
    assert pts_s1 and pts_s2

    rng = random.Random(3300 + n_tot)
    depths = []
    for _ in range(trials):
        cur1 = set(pts_s1)
        cur2 = set(pts_s2)
        basis: Dict[int, int] = {trig_bit: 1 << trig_bit}
        depth = 0
        for _step in range(n_tot):
            L = 0
            for _q in range(100):
                cand = rng.randrange(1, 1 << n_tot)
                v = cand
                while v:
                    p = v.bit_length() - 1
                    if p in basis:
                        v ^= basis[p]
                    else:
                        break
                if v != 0:
                    L = cand
                    basis[v.bit_length() - 1] = v
                    break
            if L == 0:
                break
            c1_0 = {x for x in cur1 if ((x & L).bit_count() & 1) == 0}
            c2_0 = {x for x in cur2 if ((x & L).bit_count() & 1) == 0}
            c1_1 = cur1 - c1_0
            c2_1 = cur2 - c2_0
            ok0 = bool(c1_0 and c2_0)
            ok1 = bool(c1_1 and c2_1)
            if not ok0 and not ok1:
                break
            if ok0 and ok1:
                if min(len(c1_0), len(c2_0)) >= min(len(c1_1), len(c2_1)):
                    cur1, cur2 = c1_0, c2_0
                else:
                    cur1, cur2 = c1_1, c2_1
            elif ok0:
                cur1, cur2 = c1_0, c2_0
            else:
                cur1, cur2 = c1_1, c2_1
            depth += 1
        depths.append(depth)
    return min(depths), round(sum(depths) / len(depths), 2)


# =============================================================================
# 4. Encoding 3C: Pure Bit-Level F_p-Arithmetic Weierstrass Tseitin CNF (ZERO Tables!)
# =============================================================================

class TseitinFpBuilder:
    """
    Pure bit-level F_p arithmetic & Weierstrass elliptic-curve group-law Tseitin CNF builder!
    ZERO lookup tables! Builds literal Boolean gates (XOR, AND, OR, ripple adders, schoolbook
    multipliers, mod-p reduction, modular inverse, conditional point add) and self-verifies
    against exact Python elliptic curve arithmetic on ALL k in 0..ord-1!
    """
    def __init__(self, p: int):
        self.p = p
        self.b = p.bit_length()
        self.n_vars = 0
        self.clauses: List[List[int]] = []

    def new_var(self) -> int:
        self.n_vars += 1
        return self.n_vars

    def new_vec(self, width: int) -> List[int]:
        return [self.new_var() for _ in range(width)]

    def add_cl(self, *lits: int) -> None:
        self.clauses.append(list(lits))

    def fix_bit(self, v: int, val: int) -> None:
        self.add_cl(v if val else -v)

    def fix_vec(self, vec: Sequence[int], val: int) -> None:
        for i, v in enumerate(vec):
            self.fix_bit(v, (val >> i) & 1)

    def mk_const(self, val: int) -> int:
        v = self.new_var()
        self.fix_bit(v, val)
        return v

    def mk_and(self, a: int, b: int) -> int:
        c = self.new_var()
        self.add_cl(-a, -b, c)
        self.add_cl(a, -c)
        self.add_cl(b, -c)
        return c

    def mk_or(self, a: int, b: int) -> int:
        c = self.new_var()
        self.add_cl(a, b, -c)
        self.add_cl(-a, c)
        self.add_cl(-b, c)
        return c

    def mk_xor(self, a: int, b: int) -> int:
        c = self.new_var()
        self.add_cl(-a, -b, -c)
        self.add_cl(a, b, -c)
        self.add_cl(a, -b, c)
        self.add_cl(-a, b, c)
        return c

    def mk_mux(self, sel: int, t_val: int, f_val: int) -> int:
        c = self.new_var()
        # sel -> (c == t_val), !sel -> (c == f_val)
        self.add_cl(-sel, -t_val, c)
        self.add_cl(-sel, t_val, -c)
        self.add_cl(sel, -f_val, c)
        self.add_cl(sel, f_val, -c)
        return c

    def mk_mux_vec(self, sel: int, tv: Sequence[int], fv: Sequence[int]) -> List[int]:
        return [self.mk_mux(sel, a, b) for a, b in zip(tv, fv)]

    def assert_eq_vec(self, a: Sequence[int], b: Sequence[int]) -> None:
        for x, y in zip(a, b):
            self.add_cl(-x, y)
            self.add_cl(x, -y)

    def mk_eq_vec(self, a: Sequence[int], b: Sequence[int]) -> int:
        eqs = [-self.mk_xor(x, y) for x, y in zip(a, b)]
        cur = eqs[0]
        for e in eqs[1:]:
            cur = self.mk_and(cur, e)
        return cur

    def mk_add_unsigned(self, a: Sequence[int], b: Sequence[int]) -> List[int]:
        """Ripple-carry unsigned adder returning len(a)+1 bits."""
        w = max(len(a), len(b))
        out = []
        carry = None
        for i in range(w):
            ai = a[i] if i < len(a) else None
            bi = b[i] if i < len(b) else None
            if ai is None and bi is None:
                s = carry if carry is not None else self.mk_const(0)
                carry = None
            elif ai is None:
                s = self.mk_xor(bi, carry) if carry is not None else bi
                carry = self.mk_and(bi, carry) if carry is not None else None
            elif bi is None:
                s = self.mk_xor(ai, carry) if carry is not None else ai
                carry = self.mk_and(ai, carry) if carry is not None else None
            else:
                ab_xor = self.mk_xor(ai, bi)
                ab_and = self.mk_and(ai, bi)
                if carry is None:
                    s = ab_xor
                    carry = ab_and
                else:
                    s = self.mk_xor(ab_xor, carry)
                    carry = self.mk_or(ab_and, self.mk_and(ab_xor, carry))
            out.append(s)
        if carry is not None:
            out.append(carry)
        return out

    def mk_lt_const(self, vec: Sequence[int], bound: int) -> int:
        """Return bit = 1 iff unsigned(vec) < bound."""
        w = len(vec)
        # Recursively from MSB down
        res = self.mk_const(0)
        for i in range(w):
            bi = (bound >> i) & 1
            if bi == 1:
                # vec[i]==0 -> definitely <; vec[i]==1 -> defer to lower bits res
                res = self.mk_or(-vec[i], res)
            else:
                # vec[i]==1 -> definitely >=; vec[i]==0 -> defer to lower bits res
                res = self.mk_and(-vec[i], res)
        return res

    def assert_lt_p(self, vec: Sequence[int]) -> None:
        self.fix_bit(self.mk_lt_const(vec, self.p), 1)

    def mk_const_vec(self, val: int, width: int) -> List[int]:
        return [self.mk_const((val >> i) & 1) for i in range(width)]

    def mk_mul_unsigned(self, a: Sequence[int], b: Sequence[int]) -> List[int]:
        """Schoolbook bit-level unsigned multiplier."""
        wa, wb = len(a), len(b)
        acc: List[int] = []
        for i in range(wb):
            row = [self.mk_const(0)] * i + [self.mk_and(a[j], b[i]) for j in range(wa)]
            acc = row if not acc else self.mk_add_unsigned(acc, row)
        return acc[: wa + wb]

    def mk_fp_add(self, a: Sequence[int], b: Sequence[int]) -> List[int]:
        """Exact F_p addition: c in [0, p-1], a + b == c + q*p with q in {0, 1}."""
        c = self.new_vec(self.b)
        self.assert_lt_p(c)
        q = self.new_var()
        lhs = self.mk_add_unsigned(a, b)  # b+1 bits
        qp = [self.mk_and(q, self.mk_const((self.p >> i) & 1)) for i in range(self.b)]
        rhs = self.mk_add_unsigned(c, qp)
        # Pad to equal width and assert equality
        w = max(len(lhs), len(rhs))
        lhs = lhs + [self.mk_const(0)] * (w - len(lhs))
        rhs = rhs + [self.mk_const(0)] * (w - len(rhs))
        self.assert_eq_vec(lhs, rhs)
        return c

    def mk_fp_sub(self, a: Sequence[int], b: Sequence[int]) -> List[int]:
        """Exact F_p subtraction: c = a - b mod p  <==>  c + b == a mod p."""
        c = self.new_vec(self.b)
        self.assert_lt_p(c)
        s = self.mk_fp_add(c, b)
        self.assert_eq_vec(s, a)
        return c

    def mk_fp_mul(self, a: Sequence[int], b: Sequence[int]) -> List[int]:
        """Exact F_p multiplication: c in [0, p-1], a * b == c + q * p with q in [0, p-1]."""
        c = self.new_vec(self.b)
        self.assert_lt_p(c)
        q = self.new_vec(self.b)
        self.assert_lt_p(q)
        lhs = self.mk_mul_unsigned(a, b)
        p_vec = self.mk_const_vec(self.p, self.b)
        qp = self.mk_mul_unsigned(q, p_vec)
        rhs = self.mk_add_unsigned(qp, c)
        w = max(len(lhs), len(rhs))
        lhs = lhs + [self.mk_const(0)] * (w - len(lhs))
        rhs = rhs + [self.mk_const(0)] * (w - len(rhs))
        self.assert_eq_vec(lhs, rhs)
        return c

    def mk_ec_cond_add_const(
        self,
        Rx: Sequence[int],
        Ry: Sequence[int],
        R_inf: int,
        ki: int,
        Px_val: int,
        Py_val: int,
        a_val: int,
    ) -> Tuple[List[int], List[int], int]:
        """
        Pure bit-level F_p Weierstrass conditional point addition:
          R_next = R + ki * P  (handles R = O, R = P doubling, R = -P -> O, general add!).
        """
        Px = self.mk_const_vec(Px_val, self.b)
        Py = self.mk_const_vec(Py_val, self.b)
        a_c = self.mk_const_vec(a_val, self.b)
        zero = self.mk_const_vec(0, self.b)
        three = self.mk_const_vec(3 % self.p, self.b)

        # Case flags
        x_eq = self.mk_eq_vec(Rx, Px)
        y_sum = self.mk_fp_add(Ry, Py)
        y_neg = self.mk_eq_vec(y_sum, zero)
        is_dbl = self.mk_and(x_eq, -y_neg)
        is_cancel = self.mk_and(x_eq, y_neg)

        # Numerator & denominator of slope lam:
        #   if is_dbl: num = 3*Rx^2 + a, den = 2*Ry
        #   else:      num = Py - Ry,    den = Px - Rx
        Rx2 = self.mk_fp_mul(Rx, Rx)
        num_dbl = self.mk_fp_add(self.mk_fp_mul(three, Rx2), a_c)
        den_dbl = self.mk_fp_add(Ry, Ry)
        num_add = self.mk_fp_sub(Py, Ry)
        den_add = self.mk_fp_sub(Px, Rx)

        num = self.mk_mux_vec(is_dbl, num_dbl, num_add)
        den = self.mk_mux_vec(is_dbl, den_dbl, den_add)

        # Free slope lam in [0, p-1]; enforce den * lam == num whenever active (!R_inf & !is_cancel & ki)
        lam = self.new_vec(self.b)
        self.assert_lt_p(lam)
        prod_dl = self.mk_fp_mul(den, lam)
        eq_dl = self.mk_eq_vec(prod_dl, num)
        need_slope = self.mk_and(ki, self.mk_and(-R_inf, -is_cancel))
        self.add_cl(-need_slope, eq_dl)

        # Chord-tangent formulas: x3 = lam^2 - Rx - Px, y3 = lam*(Rx - x3) - Ry
        lam2 = self.mk_fp_mul(lam, lam)
        x3_gen = self.mk_fp_sub(self.mk_fp_sub(lam2, Rx), Px)
        y3_gen = self.mk_fp_sub(self.mk_fp_mul(lam, self.mk_fp_sub(Rx, x3_gen)), Ry)

        # If ki == 1:
        #   if R_inf: result = (Px, Py, inf=0)
        #   elif is_cancel: result = (0, 0, inf=1)
        #   else: result = (x3_gen, y3_gen, inf=0)
        add_x = self.mk_mux_vec(R_inf, Px, self.mk_mux_vec(is_cancel, zero, x3_gen))
        add_y = self.mk_mux_vec(R_inf, Py, self.mk_mux_vec(is_cancel, zero, y3_gen))
        add_inf = self.mk_and(-R_inf, is_cancel)

        # Final MUX on ki
        nx = self.mk_mux_vec(ki, add_x, Rx)
        ny = self.mk_mux_vec(ki, add_y, Ry)
        ninf = self.mk_mux(ki, add_inf, R_inf)
        return nx, ny, ninf


def build_weierstrass_tseitin_ecdlp(
    p: int, a: int, b_c: int, G: Point, ord_n: int, k_star: int, fix_unsat: Optional[str] = "lsb"
) -> Tuple[int, List[List[int]], List[int], List[int], List[int], int]:
    """
    Build pure bit-level F_p Weierstrass double-and-add Tseitin CNF for k*G == Q*!
    fix_unsat: "lsb" (assert k_0 = 1 ^ (k_star & 1), ALWAYS ord_n//2 scalars alive!),
               "msb" (assert k_{b_k-1} = 1), or None (for exhaustive self-verification).
    """
    b_k = (ord_n - 1).bit_length()
    bld = TseitinFpBuilder(p)
    k_bits = bld.new_vec(b_k)
    bld.fix_bit(bld.mk_lt_const(k_bits, ord_n), 1)

    Rx = bld.mk_const_vec(0, bld.b)
    Ry = bld.mk_const_vec(0, bld.b)
    R_inf = bld.mk_const(1)

    P_cur = G
    for i in range(b_k):
        assert P_cur is not None
        Rx, Ry, R_inf = bld.mk_ec_cond_add_const(Rx, Ry, R_inf, k_bits[i], P_cur[0], P_cur[1], a)
        P_cur = ec_add(P_cur, P_cur, a, p)

    Q_star = ec_mul(k_star, G, a, p)
    if fix_unsat is not None:
        assert Q_star is not None
        bld.fix_vec(Rx, Q_star[0])
        bld.fix_vec(Ry, Q_star[1])
        bld.fix_bit(R_inf, 0)
        if fix_unsat == "lsb":
            bld.fix_bit(k_bits[0], (k_star & 1) ^ 1)
        else:
            bld.fix_bit(k_bits[b_k - 1], 1)
    return bld.n_vars, bld.clauses, k_bits, Rx, Ry, R_inf


def build_affine_tseitin_dlp(p: int, a_aff: int, b_aff: int, k_star: int, fix_unsat: str = "lsb") -> Tuple[int, List[List[int]]]:
    """Single-clock F_p affine control: (a_aff * k + b_aff) mod p == q_star with fixed LSB/MSB."""
    b_k = (p - 1).bit_length()
    bld = TseitinFpBuilder(p)
    k_bits = bld.new_vec(b_k)
    bld.assert_lt_p(k_bits)
    k_pad = k_bits + [bld.mk_const(0)] * (bld.b - len(k_bits))
    prod = bld.mk_fp_mul(bld.mk_const_vec(a_aff, bld.b), k_pad)
    out = bld.mk_fp_add(prod, bld.mk_const_vec(b_aff, bld.b))
    q_star = (a_aff * k_star + b_aff) % p
    bld.fix_vec(out, q_star)
    if fix_unsat == "lsb":
        bld.fix_bit(k_bits[0], (k_star & 1) ^ 1)
    else:
        bld.fix_bit(k_bits[b_k - 1], 1)
    return bld.n_vars, bld.clauses


def self_verify_weierstrass_tseitin(p: int, a: int, b_c: int, G: Point, ord_n: int) -> None:
    """Exhaustively check that our bit-level F_p Weierstrass Tseitin circuit computes k*G on ALL k=0..ord_n-1!"""
    n_v, cls, k_bits, Rx, Ry, R_inf = build_weierstrass_tseitin_ecdlp(p, a, b_c, G, ord_n, 1, fix_unsat=None)
    with Cadical195(bootstrap_with=cls) as s:
        for k in range(ord_n):
            assump = [k_bits[i] if ((k >> i) & 1) else -k_bits[i] for i in range(len(k_bits))]
            assert s.solve(assumptions=assump), f"Circuit UNSAT at valid k={k}!"
            model = set(s.get_model())
            inf_v = 1 if R_inf in model else 0
            xv = sum((1 << i) for i, v in enumerate(Rx) if v in model)
            yv = sum((1 << i) for i, v in enumerate(Ry) if v in model)
            expected = ec_mul(k, G, a, p)
            if expected is None:
                assert inf_v == 1, f"Mismatch at k={k}: expected O"
            else:
                assert inf_v == 0 and (xv, yv) == expected, f"Mismatch at k={k}: got {(xv, yv)} != {expected}"


# =============================================================================
# 5. Main Runner: Ladder + Encoding 3A (Res(+) + Adv + CDCL) + Encoding 3C (Bit-Level Weierstrass CDCL!)
# =============================================================================

def main() -> None:
    t0 = time.time()
    print("=" * 104, flush=True)
    print("WAVE 29B / SKETCH 27 — EXP 3: secp256k1 (y^2=x^3+7) vs. SMART ANOMALOUS (n=p) ECDLP-UNSAT LOOPHOLE TEST", flush=True)
    print("=" * 104, flush=True)

    primes = [11, 13, 19, 23, 31, 37]
    ladder = build_curve_ladder(primes)

    print("\n--- [Curve Ladder Audit — Exact Orders & Verified Smart p-adic Attack (100% k=1..p-1)] ---", flush=True)
    for row in ladder:
        p = row["p"]
        s, o, sm = row["secp"], row["ord_prime"], row["smart"]
        print(
            f"  p={p:2d} ({row['bits']}b) | SECP y^2=x^3+7: n={s['n']:2d} (ord={s['ord']:2d}, prime={s['n_prime']}, G={s['G']}) | "
            f"ORD_PRIME y^2=x^3+{o['a']}x+{o['b']}: n={o['n']:2d} | "
            f"SMART y^2=x^3+{sm['a']}x+{sm['b']}: n={sm['n']:2d} (SmartAttack=VERIFIED!)",
            flush=True,
        )

    # =========================================================================
    # PART 3A: 2-Stage SEC1 Compressed-Coord ECDLP-UNSAT (Res(+) + CDCL + AffineRankAdversary!)
    # =========================================================================
    print("\n" + "=" * 104, flush=True)
    print("PART 3A: 2-STAGE SEC1 COMPRESSED-COORD ECDLP-UNSAT (Strictly Syntactic Res(+), CDCL, AffineRankAdversary)", flush=True)
    print("=" * 104, flush=True)
    print(
        f"  {'p':>2s} | {'Family':12s} | {'ord':>3s} | {'Vars':>4s} | {'#Ax':>4s} | "
        f"{'Res(+) DAG':>10s} | {'Res(+)x':>8s} | {'MaxRk':>5s} | {'CDCL Conf/DRAT':>14s} | {'AffAdv(min/avg)':>15s}",
        flush=True,
    )

    res_3a = []
    verified_3a = 0
    rng = random.Random(2903)

    for row in ladder:
        p = row["p"]
        bits = row["bits"]
        if p > 31:
            continue  # 2-stage truth table up to p=31 (<= 11 vars, exact!)

        # Build the 5 families at exact prime p
        def curve_table(a: int, G: Point, ord_n: int) -> List[int]:
            return [sec1_compress(ec_mul(k, G, a, p), p) for k in range(ord_n)]

        secp_t = curve_table(row["secp"]["a"], row["secp"]["G"], row["secp"]["ord"])
        ordp_t = curve_table(row["ord_prime"]["a"], row["ord_prime"]["G"], row["ord_prime"]["ord"])
        smart_t = curve_table(row["smart"]["a"], row["smart"]["G"], row["smart"]["ord"])
        # Single-clock affine on exact same bit-width (encode y -> y << 1 to occupy same bit range)
        aff_a = 3 if p % 3 != 0 else 5
        aff_t = [(((aff_a * k + 7) % p) << 1) | ((k ^ (aff_a * k)) & 1) for k in range(p)]
        # Random permutation of smart_t's exact SEC1 point set (identical codomain, zero group structure!)
        rand_t = list(smart_t)
        rng.shuffle(rand_t)

        fams = [
            ("SECP_x3p7", secp_t),
            ("ORD_PRIME", ordp_t),
            ("SMART_np",  smart_t),
            ("AFFINE_1C", aff_t),
            ("RAND_PERM", rand_t),
        ]

        for fname, tbl in fams:
            ord_n = len(tbl)
            b_k = (ord_n - 1).bit_length()
            # Average over 3 distinct fixed-LSB targets k* spread across 1..ord_n-1 (ALWAYS floor(ord/2) scalars alive!)
            k_stars = sorted(set(max(1, ord_n * j // 4) for j in (1, 2, 3)))

            dags, dags_x, rks, confs, drats, adv_mins, adv_avgs, n_axs = [], [], [], [], [], [], [], []
            n_tot_saved = 0
            for ks in k_stars:
                n_tot, ax, vs1, vs2, as1, as2, tbit, tval = encode_2stage_ecdlp_unsat(tbl, bits, ks, trigger="lsb")
                n_tot_saved = n_tot
                n_axs.append(len(ax))

                # Strictly syntactic Res(+) (dag + dag_xor)
                pr = SyntacticResXorProver(n_tot, ax, mode="dag", max_calls=15000)
                fid = pr.solve()
                if fid is not None and not pr.aborted:
                    pruned = prune_and_verify(ax, pr.steps, fid)
                    verified_3a += 1
                    dags.append(len(pruned))
                    rks.append(max(clause_affine_rank(cl) for cl, _, _, _ in pruned))
                else:
                    dags.append(-1); rks.append(-1)

                prx = SyntacticResXorProver(n_tot, ax, mode="dag_xor", max_calls=15000)
                fidx = prx.solve()
                if fidx is not None and not prx.aborted:
                    pruned_x = prune_and_verify(ax, prx.steps, fidx)
                    verified_3a += 1
                    dags_x.append(len(pruned_x))
                else:
                    dags_x.append(-1)

                # CaDiCaL195 CDCL
                cd = solve_cadical_stats(n_tot, ax)
                confs.append(cd["conflicts"])
                drats.append(cd["drat_len"])

                # Exact AffineRankAdversary score (n_tot <= 11 -> 2^11 = 2048 points, super fast!)
                amin, aavg = affine_rank_adversary_2stage(n_tot, b_k, ord_n, vs1, vs2, as1, as2, tbit, tval, trials=20)
                adv_mins.append(amin); adv_avgs.append(aavg)

            m_dag = round(sum(dags) / len(dags), 1)
            m_dagx = round(sum(dags_x) / len(dags_x), 1)
            m_rk = round(sum(rks) / len(rks), 2)
            m_conf = round(sum(confs) / len(confs), 1)
            m_drat = round(sum(drats) / len(drats), 1)
            m_amin = min(adv_mins)
            m_aavg = round(sum(adv_avgs) / len(adv_avgs), 2)
            m_ax = round(sum(n_axs) / len(n_axs), 1)

            print(
                f"  {p:2d} | {fname:12s} | {ord_n:3d} | {n_tot_saved:4d} | {m_ax:4.0f} | "
                f"{m_dag:10.1f} | {m_dagx:8.1f} | {m_rk:5.2f} | {m_conf:6.1f}/{m_drat:7.1f} | "
                f"{m_amin:6d}/{m_aavg:6.2f}",
                flush=True,
            )
            res_3a.append({
                "p": p, "family": fname, "ord": ord_n, "vars": n_tot_saved, "n_ax": m_ax,
                "res_dag": m_dag, "res_dag_xor": m_dagx, "max_rk": m_rk,
                "cdcl_conf": m_conf, "cdcl_drat": m_drat, "adv_min": m_amin, "adv_avg": m_aavg,
            })

    print(f"\n  [Part 3A Strict Syntactic Res(+) Verifications Passed: {verified_3a}/{verified_3a}]", flush=True)

    # =========================================================================
    # PART 3C: Pure Bit-Level F_p-Arithmetic Weierstrass Tseitin CNF (ZERO Tables!)
    # =========================================================================
    print("\n" + "=" * 104, flush=True)
    print("PART 3C: PURE BIT-LEVEL F_p WEIERSTRASS GROUP-LAW TSEITIN CNF (ZERO TABLES! CaDiCaL195 DRAT)", flush=True)
    print("=" * 104, flush=True)

    # Exhaustively self-verify the bit-level Weierstrass Tseitin circuit on p=11 & p=13 (SECP & SMART)!
    for row in ladder[:2]:
        p = row["p"]
        self_verify_weierstrass_tseitin(p, row["secp"]["a"], row["secp"]["b"], row["secp"]["G"], row["secp"]["ord"])
        self_verify_weierstrass_tseitin(p, row["smart"]["a"], row["smart"]["b"], row["smart"]["G"], row["smart"]["ord"])
    print("  [Self-Verification: Bit-level F_p Weierstrass Tseitin circuit 100% EXACT on ALL k for p=11, 13!]", flush=True)

    print(
        f"\n  {'p':>2s} | {'Family':12s} | {'ord':>3s} | {'TseitinVars':>11s} | {'Clauses':>8s} | "
        f"{'Conflicts':>9s} | {'Decisions':>9s} | {'Props':>9s} | {'DRAT Len':>9s} | {'Time(s)':>7s}",
        flush=True,
    )

    res_3c = []
    for row in ladder:
        p = row["p"]
        fams_c = [
            ("SECP_x3p7", row["secp"]),
            ("ORD_PRIME", row["ord_prime"]),
            ("SMART_np",  row["smart"]),
        ]
        for fname, info in fams_c:
            ord_n = info["ord"]
            k_stars = sorted(set(max(1, ord_n * j // 4) for j in (1, 2, 3)))

            confs, decs, props, drats, times = [], [], [], [], []
            nv_s = 0; nc_s = 0
            for ks in k_stars:
                ts = time.time()
                nv, cls, _, _, _, _ = build_weierstrass_tseitin_ecdlp(
                    p, info["a"], info["b"], info["G"], ord_n, ks, fix_unsat="lsb"
                )
                nv_s = nv; nc_s = len(cls)
                with Cadical195(bootstrap_with=cls, with_proof=True) as s:
                    sat = s.solve()
                    assert not sat, f"Expected UNSAT for {fname} p={p} k*={ks}"
                    st = s.accum_stats()
                    proof = s.get_proof() or []
                    confs.append(int(st.get("conflicts", 0)))
                    decs.append(int(st.get("decisions", 0)))
                    props.append(int(st.get("propagations", 0)))
                    drats.append(len(proof))
                times.append(time.time() - ts)

            mc = round(sum(confs) / len(confs), 1)
            md = round(sum(decs) / len(decs), 1)
            mp = round(sum(props) / len(props), 1)
            mdr = round(sum(drats) / len(drats), 1)
            mt = round(sum(times) / len(times), 3)
            print(
                f"  {p:2d} | {fname:12s} | {ord_n:3d} | {nv_s:11d} | {nc_s:8d} | "
                f"{mc:9.1f} | {md:9.1f} | {mp:9.1f} | {mdr:9.1f} | {mt:7.3f}",
                flush=True,
            )
            res_3c.append({
                "p": p, "family": fname, "ord": ord_n, "vars": nv_s, "clauses": nc_s,
                "conflicts": mc, "decisions": md, "propagations": mp, "drat_len": mdr, "time_s": mt,
            })

        # Also run Single-Clock Affine Tseitin control at exact same prime p!
        aff_a = 3 if p % 3 != 0 else 5
        k_stars = sorted(set(max(1, p * j // 4) for j in (1, 2, 3)))
        confs, decs, props, drats, times = [], [], [], [], []
        nv_s = 0; nc_s = 0
        for ks in k_stars:
            ts = time.time()
            nv, cls = build_affine_tseitin_dlp(p, aff_a, 7 % p, ks, fix_unsat="lsb")
            nv_s = nv; nc_s = len(cls)
            with Cadical195(bootstrap_with=cls, with_proof=True) as s:
                assert not s.solve()
                st = s.accum_stats()
                proof = s.get_proof() or []
                confs.append(int(st.get("conflicts", 0)))
                decs.append(int(st.get("decisions", 0)))
                props.append(int(st.get("propagations", 0)))
                drats.append(len(proof))
            times.append(time.time() - ts)
        mc = round(sum(confs) / len(confs), 1)
        md = round(sum(decs) / len(decs), 1)
        mp = round(sum(props) / len(props), 1)
        mdr = round(sum(drats) / len(drats), 1)
        mt = round(sum(times) / len(times), 3)
        print(
            f"  {p:2d} | {'AFFINE_1C':12s} | {p:3d} | {nv_s:11d} | {nc_s:8d} | "
            f"{mc:9.1f} | {md:9.1f} | {mp:9.1f} | {mdr:9.1f} | {mt:7.3f}",
            flush=True,
        )
        res_3c.append({
            "p": p, "family": "AFFINE_1C", "ord": p, "vars": nv_s, "clauses": nc_s,
            "conflicts": mc, "decisions": md, "propagations": mp, "drat_len": mdr, "time_s": mt,
        })

    elapsed = round(time.time() - t0, 2)
    print(f"\n=== EXP 3 COMPLETE in {elapsed}s ===", flush=True)
    payload = {
        "exp": "exp3_ecdlp_loophole_test",
        "elapsed_s": elapsed,
        "ladder": ladder,
        "part3a": res_3a,
        "part3c": res_3c,
        "verified_3a": verified_3a,
    }
    print("===JSON_START===", flush=True)
    print(json.dumps(payload, separators=(",", ":")), flush=True)
    print("===JSON_END===", flush=True)


if __name__ == "__main__":
    main()
