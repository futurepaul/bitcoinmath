#!/usr/bin/env python3
"""
Independent Exact Verification of All Astra 6.3 Referee Revisions (Track 5)
===========================================================================
Verifies symbolically (exact integer / F_2 / F_4 / Fraction arithmetic):
  1. Pang-Goldreich4 Corollary: the 3 formal degree-<=4 polynomial identities in F_2[A, c, d]
     deriving the width-3 clause falsity products (1+c)A, (1+d)A, cd(A+1) from P = A + c*d
     plus (c^2+c) and (d^2+d).
  2. Theorem 2 counterexample (Astra): F = {x^2+x+y^2+y+1} over F_4 splits 8 roots into
     3 disjoint nonempty leaks of sizes (2, 2, 4).
  3. Theorem 3 sharp rank threshold r_j < b: constructive F_2 affine section Q(a' + t*q) = Q(a') + t
     tested across b = 1, 2, 3, 4 (all r_j = b - 1) AND explicit rank-b obstruction (u_j = 0 forces
     IP_b == 0 identically over F_4^{2b}, missing all nonzero targets).
  4. Theorem 6 counterexamples (Astra): C = (x1*x2)^2 + u1*u2 has q_12 == 0 while matching f's
     mixed derivative; C = f^2 + u1^3 matches f^2 through order-2 jets while having nonzero d/dx1.
  5. Theorem 7 acyclic negative-dipole trivalent network: contracts all internal wires of the
     arity-<=3 COPY_3 + leaf-AND tree from scratch to compute T(0) = 2^d, T(1) = 1, Boolean shadow x,
     and CoM_deg(1) = 1 - 2^d (for d = 1..4).
  6. Track 5A acyclic inner-product control IP_h (h = 3..6): exact F_2 rank == h, exact Q rank == 2^h - 1
     (gap 2^h - 1 - h = 4, 11, 26, 57), AND exact minimum CoM_deg over all 1-inputs == 2!
"""

from __future__ import annotations
import itertools
import os
import sys
from fractions import Fraction

THIS_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, THIS_DIR)
import eraser_test_a_resxor_ghosts as test_a
import eraser_test_b_tensor_ghosts as test_b
import overnight_deep_push_tests as odp


def verify_1_pang_pin_identities() -> None:
    # Variables: 0=A, 1=c, 2=d in formal F_2[A, c, d]
    fmul, fadd = test_a.fpoly_mul, test_a.fpoly_add
    one = {()}
    A, c, d = {((0, 1),)}, {((1, 1),)}, {((2, 1),)}
    P = fadd(A, fmul(c, d))
    uc = fadd(fmul(c, c), c)
    ud = fadd(fmul(d, d), d)

    # Identity 1: (1+c)*P + d*(c^2+c) == (1+c)*A  (max deg 3)
    lhs1 = fadd(fmul(fadd(one, c), P), fmul(d, uc))
    rhs1 = fmul(fadd(one, c), A)
    assert lhs1 == rhs1
    assert max(test_a.fmon_deg(m) for m in fmul(fadd(one, c), P)) <= 3
    assert max(test_a.fmon_deg(m) for m in fmul(d, uc)) <= 3

    # Identity 2: (1+d)*P + c*(d^2+d) == (1+d)*A  (max deg 3)
    lhs2 = fadd(fmul(fadd(one, d), P), fmul(c, ud))
    rhs2 = fmul(fadd(one, d), A)
    assert lhs2 == rhs2

    # Identity 3: c*d*P + d^2*(c^2+c) + c*(d^2+d) == c*d*(A+1)  (max deg 4)
    term3a = fmul(fmul(c, d), P)
    term3b = fmul(fmul(d, d), uc)
    term3c = fmul(c, ud)
    lhs3 = fadd(fadd(term3a, term3b), term3c)
    rhs3 = fmul(fmul(c, d), fadd(A, one))
    assert lhs3 == rhs3
    assert max(test_a.fmon_deg(m) for m in term3a) <= 4
    assert max(test_a.fmon_deg(m) for m in term3b) <= 4
    assert max(test_a.fmon_deg(m) for m in term3c) <= 3
    print("[PASS 1] Pang-Goldreich4 formal degree-<=4 pin-to-clause PC identities verified.")


def verify_2_thm2_counterexample() -> None:
    # F = {x^2 + x + y^2 + y + 1} over F_4 (elements 0,1,2,3; a^2+a = 0 on {0,1}, 1 on {2,3})
    def f_eval(x, y):
        ax = test_a.F4_MUL[x][x] ^ x
        ay = test_a.F4_MUL[y][y] ^ y
        return ax ^ ay ^ 1

    roots = [(x, y) for x in range(4) for y in range(4) if f_eval(x, y) == 0]
    assert len(roots) == 8
    # Proof:
    #   Step A: res on y of (x=0 v y=0) & (x=0 v y=1) -> (x=0), sheet S={x=1}, leak: x=1, y in {2,3} (size 2)
    #   Step B: res on y of (x=1 v y=0) & (x=1 v y=1) -> (x=1), sheet S={x=0}, leak: x=0, y in {2,3} (size 2)
    #   Step C: res on x of (x=0) & (x=1) -> (), sheet S=F_4^2, leak: x in {2,3} (size 4)
    leakA = [z for z in roots if z[0] == 1 and z[1] in (2, 3)]
    leakB = [z for z in roots if z[0] == 0 and z[1] in (2, 3)]
    leakC = [z for z in roots if z[0] in (2, 3)]
    assert len(leakA) == 2 and len(leakB) == 2 and len(leakC) == 4
    assert set(leakA) | set(leakB) | set(leakC) == set(roots)
    assert not (set(leakA) & set(leakB)) and not (set(leakA) & set(leakC)) and not (set(leakB) & set(leakC))
    print("[PASS 2] Theorem 2 counterexample F={x^2+x+y^2+y+1}: 8 F_4 roots -> 3 disjoint leaks of sizes (2, 2, 4).")


def verify_3_thm3_sharp_affine_section() -> None:
    # 3A: Verify sharp r_j = b - 1 threshold across b = 1, 2, 3, 4 (50 random matrices each = 200 total)
    import random
    rng = random.Random(42)
    for b in (1, 2, 3, 4):
        r = b - 1
        checked = 0
        for _ in range(50):
            rows = [rng.randrange(1, 1 << (2 * b)) for _ in range(r)]
            # Fast F_2 nullspace U = ker(rows)
            rref = []
            for rm in rows:
                x = rm
                for br in rref:
                    p = br.bit_length() - 1
                    if (x >> p) & 1:
                        x ^= br
                if x:
                    p = x.bit_length() - 1
                    rref = [br ^ x if ((br >> p) & 1) else br for br in rref]
                    rref.append(x)
                    rref.sort(reverse=True)
            pivs = [br.bit_length() - 1 for br in rref]
            piv_set = set(pivs)
            free = [j for j in range(2 * b) if j not in piv_set]
            U = []
            for f in free:
                vec = [0] * (2 * b)
                vec[f] = 1
                for br, pv in zip(rref, pivs):
                    if (br >> f) & 1:
                        vec[pv] = 1
                U.append(vec)
            # Basis of R = {v : (0, v) in U}
            r_rows = rows + [1 << t for t in range(b)]
            rref2 = []
            for rm in r_rows:
                x = rm
                for br in rref2:
                    p = br.bit_length() - 1
                    if (x >> p) & 1:
                        x ^= br
                if x:
                    p = x.bit_length() - 1
                    rref2 = [br ^ x if ((br >> p) & 1) else br for br in rref2]
                    rref2.append(x)
                    rref2.sort(reverse=True)
            pivs2 = [br.bit_length() - 1 for br in rref2]
            free2 = [j for j in range(2 * b) if j not in set(pivs2)]
            R_vecs = []
            for f in free2:
                vec = [0] * (2 * b)
                vec[f] = 1
                for br, pv in zip(rref2, pivs2):
                    if (br >> f) & 1:
                        vec[pv] = 1
                R_vecs.append(vec)
            # Find q = (0, v) in R and p in U with p_u . v == 1 over F_2
            found = None
            for q in R_vecs:
                for p in U:
                    dot = sum(p[t] & q[b + t] for t in range(b)) & 1
                    if dot == 1:
                        found = (p, q)
                        break
                if found:
                    break
            assert found is not None
            p_vec, q_vec = found
            a0 = [rng.randint(0, 1) for _ in range(2 * b)]
            w_a0_q = sum((a0[t] & q_vec[b + t]) ^ (a0[b + t] & q_vec[t]) for t in range(b)) & 1
            coef = 1 ^ w_a0_q
            a_prime = [a0[i] ^ (coef & p_vec[i]) for i in range(2 * b)]
            # Verify Q(a' + t*q) == Q(a') + t for ALL t in F_4 = {0,1,2,3}
            ip_ap = sum(a_prime[t] & a_prime[b + t] for t in range(b)) & 1
            for t_val in (0, 1, 2, 3):
                pt = [a_prime[i] ^ test_a.F4_MUL[t_val][q_vec[i]] for i in range(2 * b)]
                got = 0
                for idx in range(b):
                    got ^= test_a.F4_MUL[pt[idx]][pt[b + idx]]
                assert got == (ip_ap ^ t_val)
            checked += 1
        assert checked == 50

        # 3B: Explicit rank-b obstruction: A_obs enforces u_0 = ... = u_{b-1} = 0
        obs_mat = [[1 if c == r_idx else 0 for c in range(2 * b)] for r_idx in range(b)]
        assert test_b.rank_f2_matrix(obs_mat) == b
        # Enumerate ALL 4^b points of W_{F_4} = {0}^b x F_4^b and check IP_b == 0 identically
        for v_tuple in itertools.product((0, 1, 2, 3), repeat=b):
            u_tuple = (0,) * b
            val = 0
            for idx in range(b):
                val ^= test_a.F4_MUL[u_tuple[idx]][v_tuple[idx]]
            assert val == 0, "rank-b constraint u=0 must force IP_b == 0!"
    print("[PASS 3] Theorem 3 sharp r_j < b affine section (200/200) AND rank-b obstruction (b=1..4) verified.")


def verify_4_thm6_counterexamples() -> None:
    fmul, fadd = test_a.fpoly_mul, test_a.fpoly_add
    x0, x1 = {((0, 1),)}, {((1, 1),)}
    u0, u1 = fadd(fmul(x0, x0), x0), fadd(fmul(x1, x1), x1)
    f = fmul(x0, x1)
    f2 = fmul(f, f)
    C1 = fadd(f2, fmul(u0, u1))
    exp1 = odp.canonical_ibool_expansion(2, C1)
    assert exp1.get((1, 1), set()) == set(), "q_12 should cancel to 0!"
    assert test_a.fpoly_reduce_bool(odp.hasse_deriv_formal(C1, (1, 1))) == {0}, "mixed deriv should be 1!"

    # Jet cutoff counterexample: C2 = f^2 + u0^3 matches f^2 through order-2 jets, yet d/dx0 != 0
    u0_cub = fmul(u0, fmul(u0, u0))
    C2 = fadd(f2, u0_cub)
    for alpha in [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]:
        assert test_a.fpoly_reduce_bool(odp.hasse_deriv_formal(C2, alpha)) == test_a.fpoly_reduce_bool(odp.hasse_deriv_formal(f2, alpha))
    assert odp.hasse_deriv_formal(C2, (1, 0)) != set(), "Formal d/dx0 of f^2+u0^3 must be nonzero (u0^2)!"
    print("[PASS 4] Theorem 6 counterexamples (f^2+u1u2 -> q12=0; f^2+u1^3 -> identical order-2 jets, non-square) verified.")


def contract_acyclic_dipole_tree(d: int) -> list[int]:
    """
    Directly contracts the acyclic arity-<=3 trivalent tensor network with:
      - 1 exterior leg x in {0, 1}
      - (d - 1) internal COPY_3 equality gates fanning x out into leaf copies c_0, ..., c_{d-1}
        (each COPY_3 gate has 0/1 tensor entry 1 iff all 3 incident wires are equal)
      - d leaf tensors L_k(c_k, y_k) with private internal bit y_k in {0, 1},
        tensor entry 1 iff NOT (c_k == 1 and y_k == 1).
    Sums over ALL assignments to internal wires (tree edges + leaf bits) to compute [T(0), T(1)].
    """
    # Tree nodes: node 0 is the root (incident to exterior leg x).
    # For d == 1, no COPY_3 gates are needed (just one leaf copy c_0 = x).
    # For d >= 2, build a binary tree of (d - 1) COPY_3 gates producing d leaf wires.
    # Internal tree wire indices: root wire 0 (= x), then each COPY_3 gate k splits parent_wire[k]
    # into two fresh child wires (2k+1, 2k+2), giving 2d - 1 total tree wires (wire 0 fixed to x,
    # wires 1..2d-2 internal; leaves are the last d wires: d-1 .. 2d-2).
    n_tree_internal = 2 * d - 2  # wires 1 .. 2d-2
    leaf_wires = list(range(d - 1, 2 * d - 1))
    counts = [0, 0]
    for x in (0, 1):
        total = 0
        # Enumerate ALL assignments to internal tree wires (1..2d-2) and leaf bits y_0..y_{d-1}
        for tree_bits in itertools.product((0, 1), repeat=n_tree_internal):
            wires = (x,) + tree_bits
            # Check all (d - 1) COPY_3 gates: wire[k] == wire[2k+1] == wire[2k+2]
            ok = True
            for k in range(d - 1):
                if not (wires[k] == wires[2 * k + 1] == wires[2 * k + 2]):
                    ok = False
                    break
            if not ok:
                continue
            for y_bits in itertools.product((0, 1), repeat=d):
                leaf_ok = True
                for idx, lw in enumerate(leaf_wires):
                    # Leaf tensor entry: 1 iff (c_k, y_k) != (1, 1)
                    if wires[lw] == 1 and y_bits[idx] == 1:
                        leaf_ok = False
                        break
                if leaf_ok:
                    total += 1
        counts[x] = total
    return counts


def verify_5_acyclic_dipole_and_ip_gap() -> None:
    # 5A: Direct contraction of Astra's acyclic negative-dipole trivalent tree
    for d in (1, 2, 3, 4):
        T = contract_acyclic_dipole_tree(d)
        assert T == [1 << d, 1], f"Expected [{1 << d}, 1], got {T}"
        assert (T[0] & 1) == 0 and (T[1] & 1) == 1, "Boolean shadow must be x!"
        com_1 = Fraction(1 * T[1] - T[0], T[1])
        assert com_1 == 1 - (1 << d)

    # 5B: Acyclic inner product IP_h(x, y) on N = 2h bits:
    #     exact rk_F2 == h, exact rk_Q == 2^h - 1 (gap 2^h - 1 - h), and exact min CoM_deg == 2!
    for h in (3, 4, 5, 6):
        size = 1 << h
        mat = [[((x & y).bit_count() & 1) for y in range(size)] for x in range(size)]
        rf2 = test_b.rank_f2_matrix(mat)
        rq = test_b.rank_q_exact(mat)
        assert rf2 == h and rq == size - 1
        assert rq - rf2 == size - 1 - h

        # Compute exact minimum CoM_deg(IP_h; x, y) over ALL 1-inputs (x, y)
        # Since T_Z == T_F2 == IP_h (unique internal assignment per supported input),
        # CoM_deg(IP_h; x, y) = |(x, y)| - sum_{i: bit_i=1} IP_h((x, y) ^ e_i).
        min_com = None
        for x in range(size):
            for y in range(size):
                if ((x & y).bit_count() & 1) != 1:
                    continue
                down_sum = 0
                wt = x.bit_count() + y.bit_count()
                for b in range(h):
                    if (x >> b) & 1:
                        down_sum += (((x ^ (1 << b)) & y).bit_count() & 1)
                    if (y >> b) & 1:
                        down_sum += ((x & (y ^ (1 << b))).bit_count() & 1)
                com = wt - down_sum
                assert com == 2 * (x & y).bit_count()
                if min_com is None or com < min_com:
                    min_com = com
        assert min_com == 2, f"Expected min CoM_deg(IP_{h}) == 2, got {min_com}"
    print("[PASS 5] Acyclic dipole tree contracted directly (T=[2^d,1], CoM=1-2^d) & IP_h exact Q/F_2 rank gap (4, 11, 26, 57) + min CoM_deg == 2 verified.")


def main() -> None:
    verify_1_pang_pin_identities()
    verify_2_thm2_counterexample()
    verify_3_thm3_sharp_affine_section()
    verify_4_thm6_counterexamples()
    verify_5_acyclic_dipole_and_ip_gap()
    print("ALL 5 ASTRA REVISION VERIFICATIONS PASSED!")


if __name__ == "__main__":
    main()
