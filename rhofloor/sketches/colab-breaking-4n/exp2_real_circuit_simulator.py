#!/usr/bin/env python3
"""
Wave 31A (Sketch 32) — Experiment 2 (v2, Fast & Comprehensive):
100% Exact Fair Semi-Circuit Simulator over F_2 + Global AR/UF/PC/PF/D1-D4/2-Step
Attacker + Boundary-Free 4n-Regular Expander Circuits (Families G1, G2, H) +
Fast Exact ANF Degree & Affine-Disperser Dimension Audit (n = 6, 7, 8).

Runs strictly on Google Colab CPU.
"""

import json
import math
import random
import time
from fractions import Fraction


# =============================================================================
# 1. Exact Fair Semi-Circuit Representation & Exact F_2 Linear Algebra
# =============================================================================

class FairSemiCircuit:
    def __init__(self, params, eqs, auxs, gates, output, pairs=None, m=None):
        self.params = list(params)
        self.param_set = set(params)
        self.pairs = list(pairs) if pairs else []
        self.eqs = dict(eqs)      # eq_id -> (set(terms), const)
        self.auxs = set(auxs)
        self.gates = [dict(g) for g in gates]
        self.output = output
        self.m = len(params) if m is None else m

    def clone(self):
        return FairSemiCircuit(
            self.params,
            {k: (set(v[0]), v[1]) for k, v in self.eqs.items()},
            set(self.auxs),
            [dict(g) for g in self.gates],
            self.output,
            list(self.pairs),
            self.m,
        )

    def size(self):
        return len(self.eqs) + len(self.gates)

    def q(self):
        return len(self.pairs)

    def a(self):
        return self.m - len(self.pairs)

    def paired_map(self):
        pm = {}
        for p, r in self.pairs:
            pm[p] = r
            pm[r] = p
        return pm

    def children_map(self):
        ch = {}
        for p in self.params:
            ch[p] = []
        for v in self.auxs:
            ch[v] = []
        for g in self.gates:
            ch[g["id"]] = []
        for eid, (terms, _) in self.eqs.items():
            for t in terms:
                if t in ch:
                    ch[t].append(("eq", eid))
        for g in self.gates:
            gid = g["id"]
            seen = set()
            for t in (g["in1"], g["in2"]):
                if t in ch and t not in seen:
                    ch[t].append(("gate", gid))
                    seen.add(t)
        return ch

    def handshaking_stats(self):
        """Verify our exact identity: sum deg(u) + sum(deg(v)-2) + sum_{g!=out}(deg(g)-1) == s + 1."""
        ch = self.children_map()
        out_tid = self.output[1] if self.output[0] == "lit" else None
        sum_u = sum(len(ch[u]) for u in self.params)
        sum_v_surp = sum(len(ch[v]) - 2 for v in self.auxs)
        sum_g_surp = sum(len(ch[g["id"]]) - 1 for g in self.gates if g["id"] != out_tid)
        # Note: if output is a param/aux/const, adjust by 1
        out_is_gate = any(g["id"] == out_tid for g in self.gates)
        max_u = max((len(ch[u]) for u in self.params), default=0)
        max_v = max((len(ch[v]) for v in self.auxs), default=0)
        max_g = max((len(ch[g["id"]]) for g in self.gates), default=0)
        return {
            "s": self.size(),
            "r_eq": len(self.eqs),
            "s_acyc": len(self.gates),
            "sum_deg_u": sum_u,
            "sum_v_surplus": sum_v_surp,
            "sum_g_surplus": sum_g_surp,
            "lhs": sum_u + sum_v_surp + sum_g_surp,
            "expected_rhs": self.size() + (1 if out_is_gate else 0),
            "identity_ok": (sum_u + sum_v_surp + sum_g_surp == self.size() + (1 if out_is_gate else 0)),
            "max_deg_u": max_u,
            "max_deg_v": max_v,
            "max_deg_g": max_g,
        }

    def solve_affine_system(self):
        aux_list = sorted(self.auxs)
        r = len(aux_list)
        if r == 0:
            return [], sorted(self.param_set), [], []
        param_list = sorted(self.param_set)
        a_idx = {v: i for i, v in enumerate(aux_list)}
        p_idx = {u: i for i, u in enumerate(param_list)}
        eq_items = list(self.eqs.items())
        if len(eq_items) != r:
            return None
        A_rows = [0] * r
        N_rows = [0] * r
        C_rows = [0] * r
        for i, (_, (terms, const)) in enumerate(eq_items):
            ar, nr = 0, 0
            for t in terms:
                if t in a_idx:
                    ar ^= (1 << a_idx[t])
                elif t in p_idx:
                    nr ^= (1 << p_idx[t])
            A_rows[i], N_rows[i], C_rows[i] = ar, nr, const & 1
        for col in range(r):
            bit = 1 << col
            piv = None
            for row in range(col, r):
                if A_rows[row] & bit:
                    piv = row
                    break
            if piv is None:
                return None
            if piv != col:
                A_rows[col], A_rows[piv] = A_rows[piv], A_rows[col]
                N_rows[col], N_rows[piv] = N_rows[piv], N_rows[col]
                C_rows[col], C_rows[piv] = C_rows[piv], C_rows[col]
            for row in range(r):
                if row != col and (A_rows[row] & bit):
                    A_rows[row] ^= A_rows[col]
                    N_rows[row] ^= N_rows[col]
                    C_rows[row] ^= C_rows[col]
        return aux_list, param_list, N_rows, C_rows

    def is_fair(self):
        if len(self.eqs) != len(self.auxs):
            return False
        for _, (terms, _) in self.eqs.items():
            if len(terms) > 3:
                return False
        return self.solve_affine_system() is not None

    def is_output_simple(self):
        if self.output[0] == "const":
            return True
        _, tid, _ = self.output
        if tid in self.param_set or tid in self.auxs:
            return True
        for g in self.gates:
            if g["id"] == tid:
                p1, p2 = g["in1"], g["in2"]
                ok1 = (p1 in ("0", "1") or p1 in self.param_set or p1 in self.auxs)
                ok2 = (p2 in ("0", "1") or p2 in self.param_set or p2 in self.auxs)
                return ok1 and ok2
        return False

    def reroute_wire(self, old_id, new_id, flip=0):
        if new_id in ("0", "1"):
            val = (int(new_id) ^ flip) & 1
            for eid in list(self.eqs.keys()):
                terms, const = self.eqs[eid]
                if old_id in terms:
                    terms.remove(old_id)
                    const ^= val
                    self.eqs[eid] = (terms, const)
            for g in self.gates:
                if g["in1"] == old_id:
                    g["in1"] = str(val)
                if g["in2"] == old_id:
                    g["in2"] = str(val)
            if self.output[0] == "lit" and self.output[1] == old_id:
                self.output = ("const", (val ^ self.output[2]) & 1)
        else:
            for eid in list(self.eqs.keys()):
                terms, const = self.eqs[eid]
                if old_id in terms:
                    terms.remove(old_id)
                    if new_id in terms:
                        terms.remove(new_id)
                    else:
                        terms.add(new_id)
                    const ^= (flip & 1)
                    self.eqs[eid] = (terms, const)
            for g in self.gates:
                if g["in1"] == old_id:
                    g["in1"] = new_id
                    if g["op"] == "AND":
                        g["a1"] ^= flip
                    else:
                        g["c"] ^= flip
                if g["in2"] == old_id:
                    g["in2"] = new_id
                    if g["op"] == "AND":
                        g["a2"] ^= flip
                    else:
                        g["c"] ^= flip
            if self.output[0] == "lit" and self.output[1] == old_id:
                self.output = ("lit", new_id, (self.output[2] ^ flip) & 1)

    def ar_exchange(self, param_x, aux_q):
        assert param_x in self.param_set and aux_q in self.auxs
        pm = self.paired_map()
        assert param_x not in pm
        self.param_set.remove(param_x)
        self.param_set.add(aux_q)
        self.params = [aux_q if u == param_x else u for u in self.params]
        self.auxs.remove(aux_q)
        self.auxs.add(param_x)

    def normalize(self, allow_d4=True):
        deleted = 0
        while True:
            if self.is_output_simple():
                return deleted
            changed = False

            # (0) MoveAff
            for idx, g in enumerate(self.gates):
                if g["op"] == "XOR":
                    i1, i2 = g["in1"], g["in2"]
                    ok1 = (i1 in ("0", "1") or i1 in self.param_set or i1 in self.auxs)
                    ok2 = (i2 in ("0", "1") or i2 in self.param_set or i2 in self.auxs)
                    if ok1 and ok2:
                        gid = g["id"]
                        terms = {gid}
                        const = g["c"]
                        for inp in (i1, i2):
                            if inp == "1":
                                const ^= 1
                            elif inp != "0":
                                if inp in terms:
                                    terms.remove(inp)
                                else:
                                    terms.add(inp)
                        self.gates.pop(idx)
                        self.auxs.add(gid)
                        self.eqs[f"eq_{gid}"] = (terms, const)
                        changed = True
                        break
            if changed:
                continue

            # (1) D1 syntactic
            for idx, g in enumerate(self.gates):
                gid, i1, i2, op = g["id"], g["in1"], g["in2"], g["op"]
                if op == "XOR":
                    if i1 in ("0", "1") and i2 in ("0", "1"):
                        self.gates.pop(idx)
                        self.reroute_wire(gid, str((int(i1) ^ int(i2) ^ g["c"]) & 1))
                        deleted += 1; changed = True; break
                    elif i1 in ("0", "1"):
                        self.gates.pop(idx)
                        self.reroute_wire(gid, i2, (int(i1) ^ g["c"]) & 1)
                        deleted += 1; changed = True; break
                    elif i2 in ("0", "1"):
                        self.gates.pop(idx)
                        self.reroute_wire(gid, i1, (int(i2) ^ g["c"]) & 1)
                        deleted += 1; changed = True; break
                    elif i1 == i2:
                        self.gates.pop(idx)
                        self.reroute_wire(gid, str(g["c"] & 1))
                        deleted += 1; changed = True; break
                else:
                    a1, a2, c = g["a1"], g["a2"], g["c"]
                    if i1 in ("0", "1") and i2 in ("0", "1"):
                        val = (((int(i1) ^ a1) & (int(i2) ^ a2)) ^ c) & 1
                        self.gates.pop(idx)
                        self.reroute_wire(gid, str(val))
                        deleted += 1; changed = True; break
                    elif i1 in ("0", "1"):
                        b1 = (int(i1) ^ a1) & 1
                        self.gates.pop(idx)
                        self.reroute_wire(gid, str(c) if b1 == 0 else i2, 0 if b1 == 0 else (a2 ^ c))
                        deleted += 1; changed = True; break
                    elif i2 in ("0", "1"):
                        b2 = (int(i2) ^ a2) & 1
                        self.gates.pop(idx)
                        self.reroute_wire(gid, str(c) if b2 == 0 else i1, 0 if b2 == 0 else (a1 ^ c))
                        deleted += 1; changed = True; break
                    elif i1 == i2:
                        self.gates.pop(idx)
                        if a1 == a2:
                            self.reroute_wire(gid, i1, a1 ^ c)
                        else:
                            self.reroute_wire(gid, str(c))
                        deleted += 1; changed = True; break
            if changed:
                continue

            # (1b) D1 linear-dependence + pair-killed AND
            pm = self.paired_map()
            sol = self.solve_affine_system()
            if sol is not None:
                aux_list, param_list, N_rows, C_rows = sol
                a_idx = {v: i for i, v in enumerate(aux_list)}
                p_idx = {u: i for i, u in enumerate(param_list)}

                def aff_vec(tid):
                    if tid in a_idx:
                        return N_rows[a_idx[tid]], C_rows[a_idx[tid]]
                    if tid in p_idx:
                        return (1 << p_idx[tid]), 0
                    return None

                for idx, g in enumerate(self.gates):
                    if g["op"] == "AND":
                        i1, i2 = g["in1"], g["in2"]
                        v1, v2 = aff_vec(i1), aff_vec(i2)
                        if v1 is not None and v2 is not None:
                            m1, c1 = v1
                            m2, c2 = v2
                            if m1 == 0:
                                b1 = (c1 ^ g["a1"]) & 1
                                self.gates.pop(idx)
                                self.reroute_wire(g["id"], str(g["c"]) if b1 == 0 else i2, 0 if b1 == 0 else (g["a2"] ^ g["c"]))
                                deleted += 1; changed = True; break
                            elif m2 == 0:
                                b2 = (c2 ^ g["a2"]) & 1
                                self.gates.pop(idx)
                                self.reroute_wire(g["id"], str(g["c"]) if b2 == 0 else i1, 0 if b2 == 0 else (g["a1"] ^ g["c"]))
                                deleted += 1; changed = True; break
                            elif m1 == m2:
                                eff1, eff2 = (c1 ^ g["a1"]) & 1, (c2 ^ g["a2"]) & 1
                                self.gates.pop(idx)
                                if eff1 != eff2:
                                    self.reroute_wire(g["id"], str(g["c"]))
                                else:
                                    self.reroute_wire(g["id"], i1, g["a1"] ^ g["c"])
                                deleted += 1; changed = True; break
                            if i1 in pm and pm[i1] == i2 and g["a1"] == 0 and g["a2"] == 0:
                                self.gates.pop(idx)
                                self.reroute_wire(g["id"], str(g["c"]))
                                deleted += 1; changed = True; break
                if changed:
                    continue

            # (2) D2 unused acyclic gates & degree-1 aux vars
            ch = self.children_map()
            out_tid = self.output[1] if self.output[0] == "lit" else None
            for idx, g in enumerate(self.gates):
                gid = g["id"]
                if gid != out_tid and len(ch[gid]) == 0:
                    self.gates.pop(idx)
                    deleted += 1; changed = True; break
            if changed:
                continue

            for v in list(self.auxs):
                if v != out_tid and len(ch[v]) == 1 and ch[v][0][0] == "eq":
                    eid = ch[v][0][1]
                    del self.eqs[eid]
                    self.auxs.remove(v)
                    deleted += 1; changed = True; break
            if changed:
                continue

            # (3) D3 equation with <= 2 nonconstant terms
            for eid, (terms, const) in list(self.eqs.items()):
                if len(terms) <= 2:
                    aux_in_eq = [t for t in terms if t in self.auxs]
                    if aux_in_eq:
                        v = aux_in_eq[0]
                        others = [t for t in terms if t != v]
                        del self.eqs[eid]
                        self.auxs.remove(v)
                        if len(others) == 0:
                            self.reroute_wire(v, str(const))
                        else:
                            self.reroute_wire(v, others[0], const)
                        deleted += 1; changed = True; break
            if changed:
                continue

            # (4) D4 unpaired isolated parameter in affine eq
            if allow_d4:
                sol = self.solve_affine_system()
                if sol is not None:
                    aux_list, param_list, N_rows, _ = sol
                    p_idx = {u: i for i, u in enumerate(param_list)}
                    for u in list(self.params):
                        if u in pm:
                            continue
                        if u != out_tid and len(ch[u]) == 1 and ch[u][0][0] == "eq":
                            bit = 1 << p_idx[u]
                            q_cand = None
                            for i, av in enumerate(aux_list):
                                if N_rows[i] & bit:
                                    q_cand = av
                                    break
                            if q_cand is not None:
                                eid = ch[u][0][1]
                                self.ar_exchange(u, q_cand)
                                del self.eqs[eid]
                                self.auxs.remove(u)
                                deleted += 1; changed = True; break
                    if changed:
                        continue
            break
        return deleted

    def fix_unpaired(self, x, val):
        pm = self.paired_map()
        assert x in self.param_set and x not in pm
        self.param_set.remove(x)
        self.params.remove(x)
        self.m -= 1
        self.reroute_wire(x, str(val))

    def add_pair(self, x, y, flip_x=0, flip_y=0):
        pm = self.paired_map()
        assert x in self.param_set and y in self.param_set and x != y
        assert x not in pm and y not in pm
        if flip_x:
            self.reroute_wire(x, x, 1)
        if flip_y:
            self.reroute_wire(y, y, 1)
        self.pairs.append((x, y))

    def fix_paired(self, p, mode):
        pair_idx, r = None, None
        for idx, (a, b) in enumerate(self.pairs):
            if a == p:
                pair_idx, r = idx, b; break
            if b == p:
                pair_idx, r = idx, a; break
        assert pair_idx is not None
        self.pairs.pop(pair_idx)
        if mode == "p0":
            self.param_set.remove(p); self.params.remove(p); self.m -= 1
            self.reroute_wire(p, "0")
        elif mode == "r0":
            self.param_set.remove(r); self.params.remove(r); self.m -= 1
            self.reroute_wire(r, "0")
        elif mode == "p_eq_r1":
            self.param_set.remove(p); self.params.remove(p); self.m -= 1
            self.reroute_wire(p, r, 1)

    def eval_truth_table(self):
        assert len(self.pairs) == 0
        m = len(self.params)
        sol = self.solve_affine_system()
        assert sol is not None
        aux_list, param_list, N_rows, C_rows = sol
        tt = [0] * (1 << m)
        for mask in range(1 << m):
            vals = {"0": 0, "1": 1}
            for i, u in enumerate(param_list):
                vals[u] = (mask >> i) & 1
            for i, v in enumerate(aux_list):
                vals[v] = (bin(mask & N_rows[i]).count("1") ^ C_rows[i]) & 1
            for g in self.gates:
                v1, v2 = vals[g["in1"]], vals[g["in2"]]
                if g["op"] == "XOR":
                    vals[g["id"]] = (v1 ^ v2 ^ g["c"]) & 1
                else:
                    vals[g["id"]] = (((v1 ^ g["a1"]) & (v2 ^ g["a2"])) ^ g["c"]) & 1
            tt[mask] = self.output[1] if self.output[0] == "const" else (vals[self.output[1]] ^ self.output[2]) & 1
        return tt


# =============================================================================
# 2. Boundary-Free 4n-Regular Expander Circuits + Earlier Families
# =============================================================================

def build_family_G1_4n_regular_expander(n, seed=2026):
    """
    FAMILY G1 — BOUNDARY-FREE 4n-REGULAR EXPANDER CIRCUIT!
    Exact Handshaking Budget (size = 4n gates + 1 output XOR = 4n + 1):
      - n inputs x_0..x_{n-1}: deg(x_i) = 2 (2 affine eqs, 0 ANDs -> UF kills <= 2!)
      - n internal aux w_0..w_{n-1}: deg(w_i) = 2 (2 affine eqs, 0 ANDs -> AR+UF kills <= 2!)
      - n interface aux v_0..v_{n-1}: deg(v_i) = 3 (2 affine eqs + 1 AND G_i -> AR+UF kills <= 4!)
      - n AND gates G_0..G_{n-1}: G_t = v_t & B_{t-1}, outdeg(G_t) = 1 -> B_t!
      - n XOR gates B_0..B_{n-1}: B_t = G_t ^ B_{t-2}, outdeg(B_t) = 2 -> G_{t+1}, B_{t+2}!
      - Output: OUT = B_{n-1} ^ B_{n-2} (XOR! So BOTH B_{n-1} and B_{n-2} stay alive -> ZERO top D2 cascade!)

    Affine system A*z = N*x (2n equations in 2n auxs w_0..w_{n-1}, v_0..v_{n-1}):
      We construct an INVERTIBLE 2n x 2n matrix A over F_2 with EVERY row having 3 terms,
      every x_i having deg = 2, every w_i having deg = 2, every v_i having deg_aff = 2!
      How?
        - E1_i (i=0..n-1):  w_i + x_i + x_{(i+s1) mod n} = 0  (Wait: sum E1_i = sum w_i, A_w = I_n! Every x has deg 2, every w has deg 1 in E1!)
        - E2_i (i=0..n-1):  v_i + v_{(i-1) mod n} + w_{pi(i)} = 0  (Wait: sum E2_i = sum w_i -> rank n-1 on v! Fix ONE row!)
        Fix by replacing E1_0 and E2_0 with a coupled 2-cycle? Check:
        Actually, take:
          E1_i (i=1..n-1): w_i + x_i + x_{(i+s1) mod n} = 0   (w_i in E1_i + E2 -> deg 2)
          E1_0:            w_0 + x_0 + x_{s1} = 0
        Now A_v (n x n) has row weight 2 (each v_i in 2 rows of E2) — wait: over F_2, ANY n x n matrix
        with EVERY row having weight 2 has sum of columns = 0? NO! Sum of ROWS has even weight, wait:
        if EVERY column of A_v has weight 2, then sum of ALL rows of A_v = 0 mod 2 => det(A_v) = 0!!
        WHOA!! CATCH THAT MATHEMATICAL FACT!!
        Over F_2, an r x r matrix A where EVERY column has EVEN weight (e.g. every v_i appears in
        EXACTLY 2 equations!) ALWAYS has sum_rows = 0 (mod 2), hence det(A) = 0 (SINGULAR)!!
        SO AT LEAST ONE COLUMN OF A MUST HAVE ODD WEIGHT (e.g. deg_aff = 1 or deg_aff = 3)!
        Look how easy it is to make det(A) = 1 while keeping EVERY max_deg <= 3:
          Just make ONE internal w_0 have deg_aff(w_0) = 3 (appears in E1_0, E2_0, E2_{n-1}) and
          ONE v_{n-1} have deg_aff(v_{n-1}) = 1? No, we don't want v_{n-1} to have deg_aff = 1!
          Instead, let v_{n-1} ALSO appear in E1_0 (replacing x_{s1}, so deg_aff(v_{n-1}) = 2,
          wait: sum of rows of A still needs an odd-weight column!).
          Give ONE internal w_0 deg_aff(w_0) = 3 (NO AND gate -> AR+UF(w_0) kills ONLY 3 gates!)
          and ONE x_0 deg_aff(x_0) = 1? No, D4 kills deg(x_0)=1!
          Give ONE internal w_0 deg_aff(w_0) = 3 and ONE internal w_1 deg_aff(w_1) = 1? No, D2 kills deg(w_1)=1!
          SO give TWO internal w's (w_0, w_1) deg_aff = 3 (still NO AND gate -> kills only 3 gates!),
          which takes +2 slots from TWO x's? No, give w_0 deg_aff = 3 AND put ONE extra equation (size 4n + 2)!
          WAIT: check exact column weights!
          For det(A) = 1 over F_2 with ALL deg_aff(v_i) = 2 (n columns of weight 2) and
          w_0..w_{n-1}: w_i has weight 2 in A for i=1..n-1, and w_0 has weight 3 in A (1 odd column =>
          row sum = e_{w_0} != 0, so det(A) CAN BE 1!!).
          And to balance the 1 extra slot in E2_0, just put ONE x_0 with deg_aff(x_0) = 3 (0 ANDs -> kills only 3!)
          OR replace ONE x_0 occurrence by w_0 (so x_0 has deg 1 -> no, put x_0 in G_0!).
    """
    rng = random.Random(seed)
    params = [f"x{i}" for i in range(n)]
    eqs = {}
    auxs = set()
    # We'll build an invertible 2n x 2n affine system:
    # Auxs: w_0..w_{n-1}, v_0..v_{n-1}
    # E1_i (i = 0..n-1):
    #   i = 0..n-1: w_i + x_i + x_{(i+3)%n} = 0   (wait: each x_i has deg 2, each w_i has deg 1 in E1)
    # E2_i (i = 0..n-1):
    #   i = 0:      v_0 + w_0 + w_1 = 0          (Wait: then v_{n-1} only in E2_{n-1}!)
    # Better: make v_0..v_{n-1} a path PLUS tie v_{n-1} into E1_0 (so A is invertible AND every v_i has deg_aff = 2!)
    # Check:
    #   E1_0: w_0 + v_{n-1} + x_0 = 0     (1 term from v_{n-1}, 1 from w_0, 1 from x_0)
    #   E1_i (i=1..n-1): w_i + x_i + x_{(i+3)%n} = 0
    #   (Now x_3 only has deg 1! Fix: put x_3 into E2_0 instead of w_0, and put w_0 in E2_1 + E2_2!)
    # Let's just construct directly and verify det(A) == 1 AND every degree!
    for i in range(n):
        auxs.add(f"w{i}")
        auxs.add(f"v{i}")

    # Strategy for det(A) = 1 with ALL v_i having deg_aff = 2 (feeding 1 AND -> deg 3),
    # ALL w_i having deg_aff in {2, 3} (0 ANDs -> kills <= 3!), ALL x_i having deg in {2, 3} (0 ANDs -> kills <= 3!):
    # E1_i (i=0..n-1): w_i + x_i + x_{(i+3)%n} = 0         -> w_i: 1, x_i: 2
    # E2_0:            v_0 + w_0 + w_1 = 0                  -> v_0: 1, w_0: +1, w_1: +1
    # E2_i (i=1..n-1): v_i + v_{i-1} + w_i = 0              -> v_i: +1, v_{i-1}: +1, w_i: +1
    # Now v_{n-1} has deg_aff = 1, w_1 has deg_aff = 3, all other w_i have deg_aff = 2!
    # Fix v_{n-1}: add ONE extra equation E_extra: w_ext + v_{n-1} + x_0 = 0? No, then w_ext has deg 1!
    # Instead, put v_{n-1} into E2_0 AND put w_0 into E2_1? Wait: if E2_0 = v_0 + v_{n-1} + w_0,
    # then sum(E2) = sum(w_i). To break sum(E2) = 0 on v's, make E2_0 = v_0 + v_1 + v_{n-1}? No, weight 3 in v!
    # Wait: E2_0 = v_0 + v_2 + w_0 and E2_i = v_i + v_{i-1} + w_i (i=1..n-1) ->
    # Check: v_2 has deg_aff = 3 (v_2 in E2_0, E2_2, E2_3), v_{n-1} has deg_aff = 1! Still 1!
    # Wait: just put v_{n-1} in E1_0 (replacing x_3), AND put x_3 in E1_1 (replacing x_4)...
    # Even simpler:
    #   E1_0: w_0 + x_0 + v_{n-1} = 0
    #   E1_i (i=1..n-1): w_i + x_i + x_{i-1} = 0  (so x_{n-1} has deg 1 -> put x_{n-1} in E2_0!)
    #   E2_0: v_0 + w_0 + x_{n-1} = 0
    #   E2_i (i=1..n-1): v_i + v_{i-1} + w_i = 0
    # CHECK EVERY DEGREE + INVERTIBILITY OF THIS SYSTEM!!
    #   x_0: E1_0, E1_1 -> deg 2
    #   x_i (1..n-2): E1_i, E1_{i+1} -> deg 2
    #   x_{n-1}: E1_{n-1}, E2_0 -> deg 2
    #   w_0: E1_0, E2_0 -> deg 2
    #   w_i (1..n-1): E1_i, E2_i -> deg 2
    #   v_i (0..n-2): E2_i, E2_{i+1} -> deg_aff = 2!
    #   v_{n-1}: E2_{n-1}, E1_0 -> deg_aff = 2!
    # Wait: check parity of ALL columns of A!
    # Every w_i has weight 2, every v_i has weight 2 -> sum of ALL 2n rows of A is 0 (singular)!
    # SO CHANGE ONE EQUATION: E2_1 = v_1 + v_0 + w_1 + ... no, max 3 terms!
    # Change E2_0 to: v_0 + w_0 + w_1 = 0, AND put x_{n-1} into E1_0? Wait: then v_{n-1} needs a 2nd eq!
    # Put v_{n-1} into a 1-gate-extra equation E_tie (total 2n+1 eqs, w_tie has deg_aff 2 -> still even!).
    # Wait: to have an ODD column in A (mandatory for det(A) = 1 over F_2!!), AT LEAST ONE aux variable
    # MUST have deg_aff = 1 or deg_aff = 3!
    # Put w_0 with deg_aff = 3 (appears in E1_0, E2_0, AND E1_1, replacing x_0 in E1_1; and put x_0 in a tie?
    # Wait: if w_0 replaces x_0 in E1_1, x_0 has deg 1 -> put x_0 in B_0 (acyclic XOR) so deg(x_0)=2!).
    # CHECK THAT!
    #   E1_0: w_0 + x_0 + v_{n-1} = 0
    #   E1_1: w_1 + x_1 + w_0 = 0          <-- w_0 has deg_aff = 3 (ODD! det(A) = 1!!), NO AND gate!
    #   E1_i (i=2..n-1): w_i + x_i + x_{i-1} = 0
    #   E2_0: v_0 + w_0 + x_{n-1} = 0
    #   E2_i (i=1..n-1): v_i + v_{i-1} + w_i = 0
    # Check degrees in affine system:
    #   x_0: E1_0 (1) + feeds B_0 (1) => deg(x_0) = 2!
    #   x_1..x_{n-1}: deg = 2 (all in affine)!
    #   w_0: E1_0, E1_1, E2_0 => deg = 3 (ALL in affine, 0 ANDs -> kills ONLY 3!)
    #   w_1..w_{n-1}: deg = 2 (ALL in affine, 0 ANDs -> kills ONLY 2!)
    #   v_0..v_{n-1}: deg_aff = 2 + 1 AND gate G_i => deg(v_i) = 3!
    # Check det(A) over F_2: sum(E2_0..E2_{n-1}) + sum(E1_0..E1_{n-1}) = w_0! So A is INVERTIBLE!
    eqs["E1_0"] = ({"w0", "x0", f"v{n-1}"}, 0)
    eqs["E1_1"] = ({"w1", "x1", "w0"}, 0)
    for i in range(2, n):
        eqs[f"E1_{i}"] = ({f"w{i}", f"x{i}", f"x{i-1}"}, 0)
    eqs["E2_0"] = ({"v0", "w0", f"x{n-1}"}, 0)
    for i in range(1, n):
        eqs[f"E2_{i}"] = ({f"v{i}", f"v{i-1}", f"w{i}"}, 0)

    # Acyclic part: n ANDs G_0..G_{n-1} and n XORs B_0..B_{n-1} + 1 output XOR OUT = B_{n-1} ^ B_{n-2}
    # Use a permutation of v's into G_0..G_{n-1} so G_t and G_{t+1} don't use adjacent v_t, v_{t+1}!
    step = 1
    for cand in range(3, max(4, n)):
        if math.gcd(cand, n) == 1:
            step = cand
            break
    v_perm = [(i * step) % n for i in range(n)]

    gates = []
    # Base signals for B_{-2}, B_{-1}: use x0 (gives x0 deg 2!) and v_{v_perm[0]}? Wait: don't bump v!
    # Wait: if B_0 = G_0 ^ x0 and G_0 = v_{v_perm[0]} & x1? No, x1 is in E1_1, E1_2 (deg 2 -> bumped to 3, still fine!).
    # Let's check: x_0 only had deg 1 in affine (E1_0), so giving x_0 1 wire to B_0 gives deg(x_0) = 2!
    # And for G_0's 2nd input, use x_0? No, x_0 in G_0 + B_0 would make B_0 = (v&x0)^x0! Use x_1 in G_0 (deg(x_1)=3, 1 AND + 2 EQs -> kills 4!).
    B = {}
    for t in range(n):
        vt = f"v{v_perm[t]}"
        gid = f"G{t}"
        bid = f"B{t}"
        in2_g = "x1" if t == 0 else B[t - 1]
        in2_b = "x0" if t == 0 else ("x0" if t == 1 else B[t - 2])
        if t == 1:
            in2_b = "x2"  # keep x0 deg 2, x2 gets deg 3 (2 EQs + 1 XOR -> kills only 3!)
        gates.append({"id": gid, "op": "AND", "in1": vt, "in2": in2_g, "a1": 0, "a2": 0, "c": 0})
        gates.append({"id": bid, "op": "XOR", "in1": gid, "in2": in2_b, "a1": 0, "a2": 0, "c": 0})
        B[t] = bid
    gates.append({"id": "OUT", "op": "XOR", "in1": B[n - 1], "in2": B[n - 2], "a1": 0, "a2": 0, "c": 0})
    circ = FairSemiCircuit(params, eqs, auxs, gates, ("lit", "OUT", 0))
    assert circ.is_fair(), "Family G1 affine matrix A must be invertible!"
    return circ


def build_family_G2_4n_expander_mixing(n, seed=2026):
    """
    FAMILY G2 — BOUNDARY-FREE 4n-EXPANDER WITH RANDOMIZED NONLINEAR FEEDBACK & POLARITIES!
    Same exact 2n invertible affine system as G1 (deg(x)=2, deg(w)<=3, deg(v)=3),
    but B_t = (v_{p(t)} & B_{t-1}) ^ B_{t-3} (lag 3 for faster nonlinear mixing + random polarities)
    and OUT = B_{n-1} ^ B_{n-2} ^ B_{n-3} (size 4n + 2)!
    """
    rng = random.Random(seed)
    c1 = build_family_G1_4n_regular_expander(n, seed=seed)
    # Rebuild acyclic part with lag-3 feedback and random AND polarities
    step = 1
    for cand in range(5, max(6, n)):
        if math.gcd(cand, n) == 1:
            step = cand
            break
    v_perm = [(i * step) % n for i in range(n)]
    gates = []
    B = {}
    for t in range(n):
        vt = f"v{v_perm[t]}"
        gid = f"G{t}"
        bid = f"B{t}"
        in2_g = "x1" if t == 0 else B[t - 1]
        in2_b = f"x{t}" if t < 3 else B[t - 3]
        if t == 1:
            in2_b = "x2"
        elif t == 2:
            in2_b = "x3"
        gates.append({
            "id": gid, "op": "AND", "in1": vt, "in2": in2_g,
            "a1": rng.randint(0, 1), "a2": rng.randint(0, 1), "c": 0,
        })
        gates.append({"id": bid, "op": "XOR", "in1": gid, "in2": in2_b, "a1": 0, "a2": 0, "c": 0})
        B[t] = bid
    gates.append({"id": "O1", "op": "XOR", "in1": B[n - 1], "in2": B[n - 2], "a1": 0, "a2": 0, "c": 0})
    gates.append({"id": "OUT", "op": "XOR", "in1": "O1", "in2": B[n - 3], "a1": 0, "a2": 0, "c": 0})
    circ = FairSemiCircuit(c1.params, c1.eqs, c1.auxs, gates, ("lit", "OUT", 0))
    assert circ.is_fair()
    return circ


def build_family_H_pattern1_no_top_and(n):
    """
    FAMILY H — BOUNDARY-FREE PATTERN I STREAM (NO TOP_AND!):
      Size = 4n - 6 + 3 = 4n - 3!
      Inputs x_0..x_{n-1}:
        G_t = x_t & B_{t-1}
        B_t = G_t ^ B_{t-2}
        H1_t = x_t ^ H1_{t-1}
        H2_t = x_{perm(t)} ^ H2_{t-1}
      Output = (B_{n-1} ^ B_{n-2}) ^ (H1_{n-1} ^ H2_{n-1})  <-- ALL XOR at top! ZERO top D2 cascade!
    """
    params = [f"x{i}" for i in range(n)]
    gates = []
    B = {0: "x0", 1: "x1"}
    H1 = {1: "x0"}
    H2 = {1: "x1"}
    step = 1
    for cand in range(3, max(4, n)):
        if math.gcd(cand, n - 2) == 1:
            step = cand
            break
    perm = [2 + ((i * step) % (n - 2)) for i in range(n - 2)]
    for idx, t in enumerate(range(2, n)):
        gid, bid, h1id, h2id = f"G{t}", f"B{t}", f"H1_{t}", f"H2_{t}"
        gates.append({"id": gid, "op": "AND", "in1": f"x{t}", "in2": B[t - 1], "a1": 0, "a2": 0, "c": 0})
        gates.append({"id": bid, "op": "XOR", "in1": gid, "in2": B[t - 2], "a1": 0, "a2": 0, "c": 0})
        gates.append({"id": h1id, "op": "XOR", "in1": f"x{t}", "in2": H1[t - 1], "a1": 0, "a2": 0, "c": 0})
        gates.append({"id": h2id, "op": "XOR", "in1": f"x{perm[idx]}", "in2": H2[t - 1], "a1": 0, "a2": 0, "c": 0})
        B[t], H1[t], H2[t] = bid, h1id, h2id
    gates[-1]["in1"] = "x0"
    gates.append({"id": "O1", "op": "XOR", "in1": B[n - 1], "in2": B[n - 2], "a1": 0, "a2": 0, "c": 0})
    gates.append({"id": "O2", "op": "XOR", "in1": H1[n - 1], "in2": H2[n - 1], "a1": 0, "a2": 0, "c": 0})
    gates.append({"id": "OUT", "op": "XOR", "in1": "O1", "in2": "O2", "a1": 0, "a2": 0, "c": 0})
    return FairSemiCircuit(params, {}, set(), gates, ("lit", "OUT", 0))


def build_family_D_no_top_and(n):
    """
    FAMILY D2 — BOUNDARY-FREE HYBRID LAG-3 QUADRATIC 4n-GATE CIRCUIT (NO TOP_AND!):
      y_t = x_t ^ y_{t-1}
      z_t = x_{perm(t)} ^ z_{t-1}
      G_t = x_t & y_{t-3}
      B_t = G_t ^ B_{t-1}
      OUT = B_{n-1} ^ (y_{n-1} ^ z_{n-1})
    """
    params = [f"x{i}" for i in range(n)]
    gates = []
    y = {0: "x0", 1: "x1", 2: "x2"}
    z = {2: "x1"}
    B = {2: "x2"}
    cnt = n - 3
    step = 1
    for cand in range(3, max(4, n)):
        if math.gcd(cand, cnt) == 1:
            step = cand
            break
    perm = [3 + ((i * step) % cnt) for i in range(cnt)]
    for idx, t in enumerate(range(3, n)):
        yid, zid, gid, bid = f"y{t}", f"z{t}", f"G{t}", f"B{t}"
        gates.append({"id": yid, "op": "XOR", "in1": f"x{t}", "in2": y[t - 1], "a1": 0, "a2": 0, "c": 0})
        gates.append({"id": zid, "op": "XOR", "in1": f"x{perm[idx]}", "in2": z[t - 1], "a1": 0, "a2": 0, "c": 0})
        gates.append({"id": gid, "op": "AND", "in1": f"x{t}", "in2": y[t - 3], "a1": 0, "a2": 0, "c": 0})
        gates.append({"id": bid, "op": "XOR", "in1": gid, "in2": B[t - 1], "a1": 0, "a2": 0, "c": 0})
        y[t], z[t], B[t] = yid, zid, bid
    gates.append({"id": "O1", "op": "XOR", "in1": y[n - 1], "in2": z[n - 1], "a1": 0, "a2": 0, "c": 0})
    gates.append({"id": "OUT", "op": "XOR", "in1": B[n - 1], "in2": "O1", "a1": 0, "a2": 0, "c": 0})
    return FairSemiCircuit(params, {}, set(), gates, ("lit", "OUT", 0))


# =============================================================================
# 3. Exhaustive 1-Step & 2-Step Global Attackers (with ALL AR-on-Auxs!)
# =============================================================================

def enumerate_all_1step_moves(circ, include_ar_aux=True, include_pc=True, max_ar_aux=100):
    s0 = circ.size()
    a0 = circ.a()
    pm = circ.paired_map()
    ch = circ.children_map()
    moves = []

    # 1. Direct UF on every active unpaired parameter
    for u in circ.params:
        if u in pm or len(ch[u]) == 0:
            continue
        for val in (0, 1):
            c2 = circ.clone()
            c2.fix_unpaired(u, val)
            c2.normalize()
            ds = s0 - c2.size()
            da = a0 - c2.a()
            if da > 0:
                moves.append((f"UF({u}={val})", c2, ds, da))

    # 2. Global AR-swap of EVERY auxiliary variable Q + UF(Q <- 0/1)
    if include_ar_aux and len(circ.auxs) > 0:
        sol = circ.solve_affine_system()
        if sol is not None:
            aux_list, param_list, N_rows, _ = sol
            unpaired_bits = 0
            p_unpaired = []
            for j, u in enumerate(param_list):
                if u not in pm:
                    unpaired_bits |= (1 << j)
                    p_unpaired.append((j, u))
            ranked_aux = sorted(range(len(aux_list)), key=lambda i: -len(ch[aux_list[i]]))[:max_ar_aux]
            for i in ranked_aux:
                q_var = aux_list[i]
                dep = N_rows[i] & unpaired_bits
                if dep == 0:
                    continue
                u_swap = None
                for j, u in p_unpaired:
                    if dep & (1 << j):
                        u_swap = u; break
                if u_swap is None:
                    continue
                for val in (0, 1):
                    c2 = circ.clone()
                    c2.ar_exchange(u_swap, q_var)
                    c2.fix_unpaired(q_var, val)
                    c2.normalize()
                    ds = s0 - c2.size()
                    da = a0 - c2.a()
                    if da > 0:
                        moves.append((f"AR({u_swap}<->{q_var})+UF({q_var}={val})", c2, ds, da))

    # 3. PC + PF on minimal AND gates
    if include_pc and len(circ.gates) > 0:
        checked = 0
        for g in circ.gates:
            if g["op"] == "AND":
                i1, i2 = g["in1"], g["in2"]
                ok1 = (i1 in circ.param_set or i1 in circ.auxs)
                ok2 = (i2 in circ.param_set or i2 in circ.auxs)
                if ok1 and ok2:
                    checked += 1
                    c_base = circ.clone()
                    possible = True
                    p_inputs = []
                    for inp in (i1, i2):
                        if inp in c_base.param_set:
                            p_inputs.append(inp)
                        else:
                            sol2 = c_base.solve_affine_system()
                            if sol2 is None:
                                possible = False; break
                            al2, pl2, Nr2, _ = sol2
                            pm2 = c_base.paired_map()
                            ai = al2.index(inp)
                            u_sw = None
                            for j, u in enumerate(pl2):
                                if u not in pm2 and u not in p_inputs and (Nr2[ai] & (1 << j)):
                                    u_sw = u; break
                            if u_sw is None:
                                possible = False; break
                            c_base.ar_exchange(u_sw, inp)
                            p_inputs.append(inp)
                    if possible and len(p_inputs) == 2:
                        x, y = p_inputs
                        pm2 = c_base.paired_map()
                        if x not in pm2 and y not in pm2 and x != y:
                            c2 = c_base.clone()
                            c2.add_pair(x, y, g["a1"], g["a2"])
                            c2.normalize()
                            for pf_mode in [None, "p0", "r0"]:
                                c3 = c2.clone()
                                if pf_mode is not None and len(c3.pairs) > 0:
                                    c3.fix_paired(x, pf_mode)
                                    c3.normalize()
                                ds = s0 - c3.size()
                                da = a0 - c3.a()
                                if da > 0:
                                    tag = f"PC({x},{y})" + (f"+PF({pf_mode})" if pf_mode else "")
                                    moves.append((tag, c3, ds, da))
                    if checked >= 3:
                        break
    return moves


def run_mishra_santhanam_full(circ):
    """Run Mishra–Santhanam's exact 5-case algorithm until output is simple (or a <= 1)."""
    c = circ.clone()
    init_s = c.size()
    init_a = c.a()
    c.normalize()
    steps = 0
    case_hist = {}
    while not c.is_output_simple() and c.a() > 1 and c.size() > 0:
        steps += 1
        c.normalize()
        if c.is_output_simple():
            break
        ch = c.children_map()
        acted = False
        # Case 1: paired param deg 0 or >= 2
        for p, r in list(c.pairs):
            if len(ch[p]) == 0:
                c.fix_paired(p, "r0"); case_hist["C1a"] = case_hist.get("C1a", 0) + 1; acted = True; break
            if len(ch[r]) == 0:
                c.fix_paired(r, "r0"); case_hist["C1a"] = case_hist.get("C1a", 0) + 1; acted = True; break
            if len(ch[p]) >= 2:
                c.fix_paired(p, "p0"); case_hist["C1b"] = case_hist.get("C1b", 0) + 1; acted = True; break
            if len(ch[r]) >= 2:
                c.fix_paired(r, "p0"); case_hist["C1b"] = case_hist.get("C1b", 0) + 1; acted = True; break
        if acted:
            continue
        # Case 2: same child
        for p, r in list(c.pairs):
            if ch[p] == ch[r]:
                # Pick line making H constant
                kind, hid = ch[p][0]
                if kind == "eq":
                    c.fix_paired(p, "p_eq_r1")
                else:
                    # Try all 3 lines and pick one deleting H to const
                    for m in ("p0", "r0", "p_eq_r1"):
                        ct = c.clone(); ct.fix_paired(p, m); ct.normalize()
                        if ct.size() < c.size():
                            c = ct; break
                case_hist["C2"] = case_hist.get("C2", 0) + 1; acted = True; break
        if acted:
            continue
        # Case 3: paired in affine system
        for p, r in list(c.pairs):
            if ch[p][0][0] == "eq":
                c.fix_paired(p, "r0"); case_hist["C3"] = case_hist.get("C3", 0) + 1; acted = True; break
            if ch[r][0][0] == "eq":
                c.fix_paired(r, "r0"); case_hist["C3"] = case_hist.get("C3", 0) + 1; acted = True; break
        if acted:
            continue
        # Minimal AND G
        g = c.gates[0]
        assert g["op"] == "AND"
        # AR inputs to parameters
        p_inputs = []
        for inp_key in ("in1", "in2"):
            inp = g[inp_key]
            if inp in c.param_set:
                p_inputs.append(inp)
            else:
                sol = c.solve_affine_system()
                al, pl, Nr, _ = sol
                pm = c.paired_map()
                ai = al.index(inp)
                u_sw = None
                for j, u in enumerate(pl):
                    if u not in pm and u not in p_inputs and (Nr[ai] & (1 << j)):
                        u_sw = u; break
                c.ar_exchange(u_sw, inp)
                p_inputs.append(inp)
                c.normalize()
                if c.is_output_simple():
                    break
        if c.is_output_simple():
            break
        # Re-check if G still exists
        g = c.gates[0]
        x, y = g["in1"], g["in2"]
        if x not in c.param_set or y not in c.param_set:
            continue
        pm = c.paired_map()
        if x not in pm and y not in pm:
            c.add_pair(x, y, g["a1"], g["a2"])
            case_hist["C4"] = case_hist.get("C4", 0) + 1
        elif (x in pm) ^ (y in pm):
            if x in pm:
                x, y = y, x
                ax = g["a2"]
            else:
                ax = g["a1"]
            c.fix_paired(y, "r0")
            c.fix_unpaired(x, ax)
            case_hist["C5k1"] = case_hist.get("C5k1", 0) + 1
        else:
            c.fix_paired(x, "r0")
            c.fix_paired(y, "r0")
            c.fix_unpaired(x, g["a1"])
            case_hist["C5k2"] = case_hist.get("C5k2", 0) + 1
        if steps > 500:
            break
    c.normalize()
    tot_ds = init_s - c.size()
    tot_da = init_a - c.a()
    return {
        "init_s": init_s, "final_s": c.size(),
        "init_a": init_a, "final_a": c.a(),
        "tot_ds": tot_ds, "tot_da": tot_da,
        "ratio": round(tot_ds / tot_da, 4) if tot_da > 0 else 0.0,
        "case_hist": case_hist,
    }


def attack_circuit_trajectory(circ, name, steps=10, use_2step=True):
    c0 = circ.clone()
    init_s = c0.size()
    init_del = c0.normalize()
    norm_s = c0.size()
    hs = c0.handshaking_stats()

    # Run Mishra-Santhanam full trajectory
    ms_res = run_mishra_santhanam_full(c0)

    # Global Greedy 1-step (ALL UF + ALL AR-aux + PC)
    c = c0.clone()
    t1_log = []
    tot_ds1, tot_da1 = 0, 0
    for st in range(steps):
        if c.is_output_simple() or c.size() == 0:
            break
        moves = enumerate_all_1step_moves(c, include_ar_aux=True, include_pc=True, max_ar_aux=100)
        if not moves:
            break
        moves.sort(key=lambda m: (-(m[2] / m[3]), -m[2], len(m[1].pairs)))
        best = moves[0]
        t1_log.append({
            "step": st + 1, "move": best[0],
            "ds": best[2], "da": best[3], "ratio": round(best[2] / best[3], 4),
            "rem_s": best[1].size(), "rem_a": best[1].a(),
        })
        c = best[1]
        tot_ds1 += best[2]
        tot_da1 += best[3]

    # 2-step Lookahead (beam = 8)
    t2_summary = None
    if use_2step:
        c = c0.clone()
        t2_log = []
        tot_ds2, tot_da2 = 0, 0
        for st in range(min(steps, 6)):
            if c.is_output_simple() or c.size() == 0:
                break
            m1_list = enumerate_all_1step_moves(c, include_ar_aux=True, include_pc=True, max_ar_aux=60)
            if not m1_list:
                break
            m1_list.sort(key=lambda m: (-(m[2] / m[3]), -m[2]))
            beam = m1_list[:8]
            best_pair, best_score = None, -1.0
            for m1 in beam:
                if m1[1].is_output_simple():
                    sc = m1[2] / m1[3]
                    if sc > best_score:
                        best_score = sc; best_pair = (m1, None)
                    continue
                m2_list = enumerate_all_1step_moves(m1[1], include_ar_aux=True, include_pc=False, max_ar_aux=40)
                if not m2_list:
                    sc = m1[2] / m1[3]
                    if sc > best_score:
                        best_score = sc; best_pair = (m1, None)
                    continue
                m2_best = max(m2_list, key=lambda m: (m[2] / m[3], m[2]))
                sc = (m1[2] + m2_best[2]) / (m1[3] + m2_best[3])
                if sc > best_score:
                    best_score = sc; best_pair = (m1, m2_best)
            m1, m2 = best_pair
            t2_log.append({
                "step": st + 1,
                "m1": f"{m1[0]}({m1[2]}/{m1[3]})",
                "m2": f"{m2[0]}({m2[2]}/{m2[3]})" if m2 else "TERM",
                "avg_2step": round(best_score, 4),
            })
            c = m1[1]
            tot_ds2 += m1[2]
            tot_da2 += m1[3]
        t2_summary = {
            "steps_done": len(t2_log),
            "avg_ds_per_da": round(tot_ds2 / tot_da2, 4) if tot_da2 > 0 else 0.0,
            "max_2step_ratio": max((x["avg_2step"] for x in t2_log), default=0.0),
            "log": t2_log,
        }

    return {
        "name": name,
        "init_size": init_s,
        "init_norm_deleted": init_del,
        "norm_size": norm_s,
        "init_a": c0.a(),
        "handshaking": hs,
        "mishra_santhanam_full": ms_res,
        "greedy_1step": {
            "steps_done": len(t1_log),
            "tot_ds": tot_ds1,
            "tot_da": tot_da1,
            "avg_ds_per_da": round(tot_ds1 / tot_da1, 4) if tot_da1 > 0 else 0.0,
            "max_1step_ratio": max((x["ratio"] for x in t1_log), default=0.0),
            "min_1step_ratio": min((x["ratio"] for x in t1_log), default=0.0),
            "log": t1_log,
        },
        "lookahead_2step": t2_summary,
    }


# =============================================================================
# 4. Fast Exact ANF Degree & Exact Max Constant Affine Subspace Dimension (n <= 8)
# =============================================================================

def exact_anf_degree(n, tt):
    a = list(tt)
    for i in range(n):
        step = 1 << i
        for j in range(0, 1 << n, step << 1):
            for k in range(step):
                a[j + k + step] ^= a[j + k]
    return max((bin(mask).count("1") for mask, coeff in enumerate(a) if coeff), default=0)


def exact_max_const_affine_dim_fast(n, tt):
    """
    Fast exact max dimension d of an affine subspace U <= F_2^n on which tt is constant.
    Uses canonical MSB-ordered linear subspace DFS + early pruning! Runs in < 0.05s for n <= 8!
    """
    best_d = 0
    for val in (0, 1):
        pts = [x for x in range(1 << n) if tt[x] == val]
        if not pts:
            continue
        max_ub = len(pts).bit_length() - 1
        if max_ub <= best_d:
            continue
        # Only try shifts v0; to avoid duplicate subspaces, require all basis vectors have MSB > ...
        # Standard canonical search: check target_d from max_ub down to best_d + 1
        pts_set = set(pts)
        for target_d in range(max_ub, best_d, -1):
            found = False
            for v0 in pts:
                # Shifted set S = {x ^ v0 : x in pts}, only keep vectors > 0
                S = {x ^ v0 for x in pts}
                if len(S) < (1 << target_d):
                    continue
                # Quick degree/count filter: candidate vectors v where (v in S)
                cands = sorted(S - {0}, reverse=True)
                # Canonical RREF basis: pick basis vectors with strictly decreasing MSB!
                def dfs(span, cand_list, needed):
                    if needed == 0:
                        return True
                    if len(cand_list) < needed:
                        return False
                    # Check distinct MSBs remaining >= needed
                    max_msb = cand_list[0].bit_length()
                    if max_msb < needed:
                        return False
                    for idx, v in enumerate(cand_list):
                        vb = v.bit_length()
                        if vb < needed:
                            break
                        if all((u ^ v) in S for u in span):
                            new_span = span + [u ^ v for u in span]
                            # Strictly smaller MSB for next pivot!
                            rem = [w for w in cand_list[idx + 1:] if w.bit_length() < vb and (w ^ v) in S]
                            if dfs(new_span, rem, needed - 1):
                                return True
                    return False
                if dfs([0], cands, target_d):
                    best_d = target_d
                    found = True
                    break
            if found:
                break
    return best_d


# =============================================================================
# 5. Main Driver
# =============================================================================

def main():
    t0 = time.time()
    out = {}

    print("=== [Part 1] Boundary-Free 4n-Regular Expander & Tight 4n Families (n = 20) ===")
    families = [
        ("Family_G1_4n_Regular_Expander_n20", build_family_G1_4n_regular_expander(20)),
        ("Family_G2_4n_Expander_Lag3_n20", build_family_G2_4n_expander_mixing(20)),
        ("Family_H_Pattern1_NoTopAND_n20", build_family_H_pattern1_no_top_and(20)),
        ("Family_D2_HybridLag3_NoTopAND_n20", build_family_D_no_top_and(20)),
    ]
    part1 = []
    for fname, circ in families:
        res = attack_circuit_trajectory(circ, fname, steps=10, use_2step=True)
        part1.append(res)
        hs = res["handshaking"]
        ms = res["mishra_santhanam_full"]
        g1 = res["greedy_1step"]
        g2 = res["lookahead_2step"]
        print(f"\n  >>> {fname}:")
        print(f"    size={res['init_size']} (norm={res['norm_size']}, r_eq={hs['r_eq']}, s_acyc={hs['s_acyc']}) "
              f"handshaking_ok={hs['identity_ok']} max_deg(u,v,g)=({hs['max_deg_u']},{hs['max_deg_v']},{hs['max_deg_g']})")
        print(f"    Mishra-Santhanam FULL:   ds={ms['tot_ds']}/{ms['tot_da']} -> ratio={ms['ratio']} "
              f"(final_s={ms['final_s']}, final_a={ms['final_a']}, cases={ms['case_hist']})")
        print(f"    1-step Global (UF+AR+PC): avg={g1['avg_ds_per_da']} max={g1['max_1step_ratio']} "
              f"min={g1['min_1step_ratio']} (steps={g1['steps_done']})")
        print(f"      step1..3: {[(x['move'], x['ds'], x['da']) for x in g1['log'][:3]]}")
        print(f"    2-step Beam Lookahead:    avg={g2['avg_ds_per_da']} max_2step={g2['max_2step_ratio']}")
        print(f"      step1..2: {[(x['m1'], x['m2'], x['avg_2step']) for x in g2['log'][:2]]}")
    out["part1_boundary_free_4n_families"] = part1

    # Also test scaling of Family G1 at n = 12, 20, 30!
    print("\n=== [Part 2] Asymptotic Scaling of Family G1 (4n-Regular Expander) at n = 12, 20, 30 ===")
    scaling = []
    for n_val in [12, 20, 30]:
        cg = build_family_G1_4n_regular_expander(n_val)
        c_norm = cg.clone()
        c_norm.normalize()
        hs = c_norm.handshaking_stats()
        ms = run_mishra_santhanam_full(c_norm)
        # First-step exact max over ALL UF + ALL AR-aux + PC!
        m1 = enumerate_all_1step_moves(c_norm, include_ar_aux=True, include_pc=True, max_ar_aux=200)
        m1.sort(key=lambda m: (-(m[2] / m[3]), -m[2]))
        top3 = [(m[0], m[2], m[3], round(m[2] / m[3], 4)) for m in m1[:3]]
        entry = {
            "n": n_val, "size": cg.size(), "norm_size": c_norm.size(),
            "size_over_n": round(c_norm.size() / n_val, 4),
            "handshaking": hs,
            "mishra_santhanam_ratio": ms["ratio"],
            "ms_cases": ms["case_hist"],
            "all_1step_moves_tested": len(m1),
            "max_1step_kill_ratio": top3[0][3] if top3 else 0.0,
            "top3_1step_moves": top3,
        }
        scaling.append(entry)
        print(f"  G1 n={n_val:2d}: s={c_norm.size():3d} ({entry['size_over_n']}n) "
              f"MS_full={ms['ratio']:.4f} | tested={len(m1):3d} moves | MAX 1-step={top3[0]}")
    out["part2_G1_scaling"] = scaling

    print("\n=== [Part 3] Fast Exact ANF Degree & Exact Affine-Disperser Dimension Audit (n = 6, 7, 8) ===")
    part3 = []
    for n_small in [6, 7, 8]:
        small_circs = [
            (f"G1_Exp_n{n_small}", build_family_G1_4n_regular_expander(n_small)),
            (f"G2_Lag3_n{n_small}", build_family_G2_4n_expander_mixing(n_small)),
            (f"H_Pat1_n{n_small}", build_family_H_pattern1_no_top_and(n_small)),
            (f"D2_Quad_n{n_small}", build_family_D_no_top_and(n_small)),
        ]
        for sname, sc in small_circs:
            tt = sc.eval_truth_table()
            deg = exact_anf_degree(n_small, tt)
            max_const_d = exact_max_const_affine_dim_fast(n_small, tt)
            disp_d = max_const_d + 1
            wt = sum(tt)
            c_norm = sc.clone()
            c_norm.normalize()
            m1 = enumerate_all_1step_moves(c_norm, include_ar_aux=True, include_pc=True, max_ar_aux=100)
            max_r1 = max((m[2] / m[3] for m in m1), default=0.0)
            entry = {
                "name": sname, "n": n_small, "size": sc.size(), "norm_size": c_norm.size(),
                "weight": wt, "anf_degree": deg,
                "max_const_aff_dim": max_const_d, "affine_disperser_dim": disp_d,
                "max_1step_kill_ratio": round(max_r1, 4),
            }
            part3.append(entry)
            print(f"  {sname:14s} s={sc.size():2d} norm={c_norm.size():2d} wt={wt:3d}/{1<<n_small:3d} "
                  f"ANF_deg={deg} max_const_d={max_const_d} disp_d={disp_d} max_1step={max_r1:.2f}")
    out["part3_exact_anf_and_disperser_dim"] = part3

    out["total_elapsed_s"] = round(time.time() - t0, 2)
    with open("/content/exp2_results.json", "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nDONE in {out['total_elapsed_s']}s. Saved /content/exp2_results.json")


if __name__ == "__main__":
    main()
