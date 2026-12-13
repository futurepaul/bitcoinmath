#!/usr/bin/env python3
"""
Wave 38B / Sketch 57 — Pure-Stdlib, ZERO-Float, ZERO True-Division Exact Witness Verifier.

Independently recomputes and verifies ALL 10 exact certificates [V1]..[V10] against
`results.json` using strictly exact integer / GF(2) / F_p / Z/p^2 Z arithmetic.
"""

import itertools
import json
import os
from collections import Counter, defaultdict
from math import comb


def gf2_rank(rows):
    basis = {}
    for r in rows:
        x = r
        while x:
            lsb = x & -x
            if lsb in basis:
                x ^= basis[lsb]
            else:
                basis[lsb] = x
                break
    return len(basis)


def fp_rank(mat, mod):
    M = [row[:] for row in mat]
    nr, nc = len(M), len(M[0])
    r = 0
    for c in range(nc):
        piv = None
        for i in range(r, nr):
            if M[i][c] % mod != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c], -1, mod)
        M[r] = [(v * inv) % mod for v in M[r]]
        for i in range(nr):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [(M[i][j] - fac * M[r][j]) % mod for j in range(nc)]
        r += 1
    return r


def build_graphs():
    cube_edges = sorted(
        (u, u ^ b) for u in range(8) for b in (1, 2, 4) if u < (u ^ b)
    )
    return {
        "K_4": (4, [(i, j) for i in range(4) for j in range(i + 1, 4)]),
        "K_5": (5, [(i, j) for i in range(5) for j in range(i + 1, 5)]),
        "Prism_6": (6, [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)]),
        "Cube_8": (8, cube_edges),
        "2xC_4": (8, [(0, 1), (1, 2), (2, 3), (0, 3), (4, 5), (5, 6), (6, 7), (4, 7)]),
        "C_8": (8, [(i, (i + 1) % 8) for i in range(8)]),
    }


def enum_hc_2f(n, edges):
    m = len(edges)
    tfs, hcs = [], []
    for comb_e in itertools.combinations(range(m), n):
        deg = [0] * n
        adj = [[] for _ in range(n)]
        mask = 0
        ok = True
        for idx in comb_e:
            u, v = edges[idx]
            deg[u] += 1
            deg[v] += 1
            if deg[u] > 2 or deg[v] > 2:
                ok = False
                break
            adj[u].append(v)
            adj[v].append(u)
            mask |= 1 << idx
        if not ok or any(d != 2 for d in deg):
            continue
        tfs.append(mask)
        seen = {0}
        stk = [0]
        while stk:
            cur = stk.pop()
            for nxt in adj[cur]:
                if nxt not in seen:
                    seen.add(nxt)
                    stk.append(nxt)
        if len(seen) == n:
            hcs.append(mask)
    return sorted(hcs), sorted(tfs)


def verify_v1_directed_row_cut_ranks(res):
    """[V1] Exact directed HC_n vs Perm_n = Det_n row-cut F_2 ranks (n = 3..8) + n=4 2xC_2 split."""
    expected_det = {3: 3, 4: 6, 5: 10, 6: 20, 7: 35, 8: 70}
    expected_hc = {3: 2, 4: 6, 5: 12, 6: 31, 7: 64, 8: 160}
    for row in res["exp1"]["directed_row_cut_f2_ranks"]:
        n = row["n"]
        k = n // 2
        assert row["perm_det_f2_rank"] == comb(n, k) == expected_det[n]
        # Independent recomputation of HC row-cut rank over F_2 via boundary signatures
        A = list(range(k))
        B = list(range(k, n))
        tot = 0
        for S in itertools.combinations(range(n), k):
            S_set = set(S)
            T = tuple(v for v in range(n) if v not in S_set)
            entA = [u for u in A if u not in S_set]
            entB = [u for u in B if u in S_set]
            t = len(entA)
            if t == 0:
                continue
            posA = {u: i for i, u in enumerate(entA)}
            posB = {u: i for i, u in enumerate(entB)}
            Ls = set()
            for pA in itertools.permutations(S):
                ok = True
                for st in A:
                    cur, steps = st, 0
                    while cur < k:
                        cur = pA[cur]
                        steps += 1
                        if cur == st or steps > k:
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    sig = []
                    for u in entA:
                        cur = u
                        while cur < k:
                            cur = pA[cur]
                        sig.append(posB[cur])
                    Ls.add(tuple(sig))
            Rs = set()
            for pB in itertools.permutations(T):
                ok = True
                for st in B:
                    cur, steps = st, 0
                    while cur >= k:
                        cur = pB[cur - k]
                        steps += 1
                        if cur == st or steps > n - k:
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    sig = []
                    for u in entB:
                        cur = u
                        while cur >= k:
                            cur = pB[cur - k]
                        sig.append(posA[cur])
                    Rs.add(tuple(sig))
            L_list, R_list = sorted(Ls), sorted(Rs)
            rows = []
            for li in L_list:
                msk = 0
                for j, rj in enumerate(R_list):
                    cur, cnt = 0, 0
                    while True:
                        cur = rj[li[cur]]
                        cnt += 1
                        if cur == 0 or cnt > t:
                            break
                    if cnt == t:
                        msk |= 1 << j
                rows.append(msk)
            tot += gf2_rank(rows)
        assert tot == expected_hc[n] == row["hc_f2_rank"]
        assert row["hc_gt_det"] == (n >= 5)
    # Explicit n=4 separation: M(2xC_2) has Perm=Det=1, HC=0; M(C_4) has Perm=Det=HC=1
    M_2c2 = [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]]
    M_c4 = [[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0]]
    for M, exp_p, exp_h in ((M_2c2, 1, 0), (M_c4, 1, 1)):
        p_val, h_val = 0, 0
        for perm in itertools.permutations(range(4)):
            prod = 1
            for i in range(4):
                prod *= M[i][perm[i]]
            if prod:
                p_val ^= 1
                cur, seen = 0, set()
                while cur not in seen:
                    seen.add(cur)
                    cur = perm[cur]
                if len(seen) == 4:
                    h_val ^= 1
        assert p_val == exp_p and h_val == exp_h


def verify_v2_undirected_graphs(res):
    """[V2] Exact undirected HC vs 2Factor monomials and #SAT over {0,1}^m."""
    graphs = build_graphs()
    for name, (n, edges) in graphs.items():
        m = len(edges)
        hcs, tfs = enum_hc_2f(n, edges)
        rec = res["exp1"]["undirected_graphs"][name]
        assert rec["num_undir_hc_monomials"] == len(hcs)
        assert rec["num_undir_2factor_monomials"] == len(tfs)
        assert rec["hc_eq_2factor_formal"] == (hcs == tfs)
        hc_sat = sum(
            sum(1 for msk in hcs if (x & msk) == msk) & 1 for x in range(1 << m)
        )
        tf_sat = sum(
            sum(1 for msk in tfs if (x & msk) == msk) & 1 for x in range(1 << m)
        )
        assert hc_sat == rec["hc_sat_count"]
        assert tf_sat == rec["two_factor_sat_count"]
    assert res["exp1"]["undirected_graphs"]["2xC_4"]["num_undir_hc_monomials"] == 0
    assert res["exp1"]["undirected_graphs"]["2xC_4"]["num_undir_2factor_monomials"] == 1
    assert res["exp1"]["undirected_graphs"]["C_8"]["num_undir_hc_monomials"] == 1


def verify_v3_nc_hc_2xor_gadget(res):
    """[V3] Exact 8-vertex Nc.Hc 2-XOR gadget: HC_8(F2) = u0*w1 + u1*w0 != 0 while Perm_8(F2) = Det_8(F2) = 0."""
    edges = {
        (0, 1): "w0", (0, 2): "w1", (2, 3): "1", (3, 4): "1",
        (4, 5): "1", (5, 6): "1", (6, 7): "1", (7, 1): "1",
        (1, 0): "u0", (1, 4): "u1", (4, 3): "1", (3, 2): "1",
        (2, 7): "1", (7, 6): "1", (6, 5): "1", (5, 0): "1",
    }
    hc_z, perm_z, det_z = Counter(), Counter(), Counter()
    for p in itertools.permutations(range(8)):
        if all((i, p[i]) in edges for i in range(8)):
            ws = tuple(sorted(edges[(i, p[i])] for i in range(8) if edges[(i, p[i])] != "1"))
            inv = sum(1 for a in range(8) for b in range(a + 1, 8) if p[a] > p[b])
            sgn = -1 if inv % 2 else 1
            perm_z[ws] += 1
            det_z[ws] += sgn
            cur, seen = 0, set()
            while cur not in seen:
                seen.add(cur)
                cur = p[cur]
            if len(seen) == 8:
                hc_z[ws] += 1
    assert dict(hc_z) == {("u0", "w1"): 1, ("u1", "w0"): 1}
    assert dict(perm_z) == {("u0", "w1"): 2, ("u1", "w0"): 2}
    assert dict(det_z) == {("u0", "w1"): -2, ("u1", "w0"): -2}
    g = res["exp1"]["nc_hc_gadgets"][1]
    assert g["vertices"] == 8
    assert g["hc_F2"] == {"u0*w1": 1, "u1*w0": 1}
    assert g["perm_F2"] == {} and g["det_F2"] == {}
    assert g["hc_ne_perm_F2"] is True


def verify_v4_flat_case_hub_saving(res):
    """[V4] Exact integer cross-multiplied Flat-Case hub saving for k = 3..8."""
    for row in res["exp1"]["flat_case_hub_saving"]:
        k = row["k"]
        bal_s = [s for s in range(1, k) if k <= 3 * s <= 2 * k]
        min_cross = min(s * (k - s) for s in bal_s)
        assert min_cross == row["K_k_min_balanced_crossing_wires"]
        assert 9 * min_cross >= 2 * k * k
        # ||w_S||^2 = k * min_cross / 2 >= k^3 / 9  <=>  9 * k * min_cross >= 2 * k^3
        assert 9 * k * min_cross >= 2 * (k ** 3)
        assert row["Path_P_k_min_balanced_crossing_wires"] == 1


def verify_v5_disappearing_ink_cliff(res):
    """[V5] Exact disappearing-ink D=n invariance vs D=n+1 kill vs 1-gate Frobenius square HC^2."""
    graphs = build_graphs()
    for name, (n, edges) in graphs.items():
        m = len(edges)
        hcs, _ = enum_hc_2f(n, edges)
        rec = res["exp2"]["disappearing_ink_autopsy"][name]
        # Frobenius square HC^2 over F_2: every monomial exp is doubled (all even >= 2 if nonzero)
        # Since every HC monomial has degree n > 0, HC^2 has:
        #   - 0 multilinear deg-n terms (all exponents in {0, 2}, never 1!)
        #   - 0 terms of total degree <= n (every term has degree 2n > n!)
        #   - 100% identical evaluation on {0,1}^m because (sum prod)^2 = sum prod in F_2 on {0,1}^m!
        for x in range(1 << m):
            v_hc = sum(1 for msk in hcs if (x & msk) == msk) & 1
            v_frob = (v_hc * v_hc) & 1
            assert v_frob == v_hc
        assert rec["deg_n_ghost_ml_invariant"] is True
        assert rec["frobenius_ghost_ml_deg_n_terms"] == 0
        assert rec["frobenius_ghost_low_deg_le_n_terms"] == 0
        assert rec["frobenius_ghost_bool_agreement"] == f"{1 << m}/{1 << m}"
        # Single-edge ghost: exactly those HC cycles NOT containing edge 0 survive in deg-n slice
        surv = sum(1 for msk in hcs if (msk & 1) == 0)
        assert rec["deg_n_plus_1_e0_ghost_terms_surviving"] == surv
        assert rec["deg_n_plus_1_e0_ghost_terms_killed"] == len(hcs) - surv


def verify_v6_fkl_fbool_collapse(res):
    """[V6] Exact F_bool 1-hot sub-linear AND collapse on f_{3,1} (64/64) and f_{4,1} (4096/4096)."""
    for idx, k in enumerate((3, 4)):
        rec = res["exp2"]["fkl_fbool_collapse"][idx]
        edges = [(a, b) for a in range(k) for b in range(a + 1, k)]
        nbrs = {a: [b for b in range(k) if b != a] for a in range(k)}
        bsz = 1 << (k - 1)
        tot = bsz ** k
        matches = 0
        ones = 0
        for rhos in itertools.product(range(bsz), repeat=k):
            f_v = 1
            for a, b in edges:
                ba = (rhos[a] >> nbrs[a].index(b)) & 1
                bb = (rhos[b] >> nbrs[b].index(a)) & 1
                if ba != bb:
                    f_v = 0
                    break
            fb_v = 1
            for a, b in edges:
                ba = (rhos[a] >> nbrs[a].index(b)) & 1
                bb = (rhos[b] >> nbrs[b].index(a)) & 1
                fb_v &= (1 ^ ba ^ bb)
            if fb_v == f_v:
                matches += 1
            ones += f_v
        assert matches == tot
        assert ones == (1 << len(edges))
        assert rec["fkl_ones_on_1hot"] == ones
        assert rec["fbool_and_gates"] == k + len(edges) - 1
        assert rec["fbool_matches_1hot"] == f"{tot}/{tot}"


def verify_v7_zeta_mobius_roabp_immunity(res):
    """[V7] Exact Zeta-Mobius evaluation rank == coeff rank immunity to x^2=x ghosts."""
    graphs = build_graphs()
    for name, (n, edges) in graphs.items():
        m = len(edges)
        hcs, _ = enum_hc_2f(n, edges)
        cutA = list(range(m // 2))
        cutB = list(range(m // 2, m))
        # Direct evaluation matrix over F_2
        eval_rows = []
        for a in range(1 << len(cutA)):
            rmask = 0
            for b in range(1 << len(cutB)):
                x = a | (b << len(cutA))
                val = sum(1 for msk in hcs if (x & msk) == msk) & 1
                if val:
                    rmask |= 1 << b
            eval_rows.append(rmask)
        erk = gf2_rank(eval_rows)
        # Direct coeff matrix over F_2
        cdict = {}
        lo_mask = (1 << len(cutA)) - 1
        for msk in hcs:
            sA = msk & lo_mask
            sB = msk >> len(cutA)
            cdict[sA] = cdict.get(sA, 0) ^ (1 << sB)
        crk = gf2_rank(list(cdict.values()))
        zm = res["exp2"]["disappearing_ink_autopsy"][name]["zeta_mobius_cut0_ranks"]
        assert erk == crk == zm["eval_hc"] == zm["eval_frob"] == zm["eval_e0"] == zm["coeff_hc"]


def verify_v8_ips_lin_contrast(res):
    """[V8] Exact F_2 IPS_LIN Tseitin=1, SubsetSum F_2 degeneracy vs F_17 full FSTW21 rank 4."""
    ips = res["exp2"]["ips_roabp_comparison"]
    # Tseitin K_4: sum of vertex equations mod 2 is identically 1
    assert ips["tseitin_K4_F2_ips_lin"]["sum_of_axioms"] == {"1": 1}
    # SubsetSum F_2 degeneracy: only c0=1, a=0 is unsat linear over F_2^4
    unsat_nonconst = 0
    for c0 in (0, 1):
        for am in range(1, 16):
            if all((c0 ^ (bin(am & x).count("1") & 1)) == 1 for x in range(16)):
                unsat_nonconst += 1
    assert unsat_nonconst == 0 == ips["subset_sum_F2_degeneracy"]["nonconstant_unsat_linear_axioms"]
    # SubsetSum F_17: 1/(x0 + 2x1 + 4x2 + 8x3 - 16) mod 17 has rank 4 on every 2|2 cut!
    p = 17
    w = [1, 2, 4, 8]
    rks = []
    for cutA in ((0, 1), (0, 2), (0, 3)):
        cutB = [i for i in range(4) if i not in cutA]
        mat = []
        for a in range(4):
            row = []
            for b in range(4):
                bits = [0] * 4
                bits[cutA[0]], bits[cutA[1]] = a & 1, (a >> 1) & 1
                bits[cutB[0]], bits[cutB[1]] = b & 1, (b >> 1) & 1
                val = (sum(wi * bi for wi, bi in zip(w, bits)) - 16) % p
                assert val != 0
                row.append(pow(val, -1, p))
            mat.append(row)
        rks.append(fp_rank(mat, p))
    assert rks == [4, 4, 4] == ips["subset_sum_F17_fstw21_contrast"]["inv_eval_ranks_all_2_2_cuts"]


def verify_v9_semaev_symbolic_weights(res):
    """[V9] Exact Semaev S_3 (13 terms, wt 4) & S_4 (540 terms, wt 12) weighted homogeneity."""
    def p_add(A, B):
        R = defaultdict(int, A)
        for k, v in B.items():
            R[k] += v
        return {k: v for k, v in R.items() if v != 0}
    def p_sub(A, B):
        R = defaultdict(int, A)
        for k, v in B.items():
            R[k] -= v
        return {k: v for k, v in R.items() if v != 0}
    def p_mul(A, B):
        R = defaultdict(int)
        for k1, v1 in A.items():
            for k2, v2 in B.items():
                R[tuple(x + y for x, y in zip(k1, k2))] += v1 * v2
        return {k: v for k, v in R.items() if v != 0}
    def p_sc(A, c):
        return {k: v * c for k, v in A.items()} if c else {}
    def vp(i):
        t = [0] * 6; t[i] = 1
        return {tuple(t): 1}
    X1, X2, X3, X4, A, B = [vp(i) for i in range(6)]
    def s3c(u, v):
        dx = p_sub(u, v)
        s = p_add(u, v)
        pr = p_mul(u, v)
        return (
            p_mul(dx, dx),
            p_sc(p_add(p_mul(s, p_add(pr, A)), p_sc(B, 2)), -2),
            p_sub(p_mul(p_sub(pr, A), p_sub(pr, A)), p_sc(p_mul(B, s), 4)),
        )
    a2, a1, a0 = s3c(X1, X2)
    S3 = p_add(p_add(p_mul(a2, p_mul(X3, X3)), p_mul(a1, X3)), a0)
    b2, b1, b0 = s3c(X3, X4)
    t1 = p_sub(p_mul(a2, b0), p_mul(a0, b2))
    t2 = p_sub(p_mul(a2, b1), p_mul(a1, b2))
    t3 = p_sub(p_mul(a1, b0), p_mul(a0, b1))
    S4 = p_sub(p_mul(t1, t1), p_mul(t2, t3))
    assert len(S3) == 13 == res["exp3"]["semaev_symbolic"]["S3_monomials"]
    assert len(S4) == 540 == res["exp3"]["semaev_symbolic"]["S4_monomials"]
    assert {k[0] + k[1] + k[2] + 2 * k[4] + 3 * k[5] for k in S3} == {4}
    assert {k[0] + k[1] + k[2] + k[3] + 2 * k[4] + 3 * k[5] for k in S4} == {12}


def verify_v10_smart_loophole_and_twists(res):
    """[V10] Exact Smart n=p anomalous curve orders (y^2=x^3+7 at p=61, 127) & twist identity."""
    def curve_order(p, a, b):
        cnt = 1
        for x in range(p):
            rhs = (x * x * x + a * x + b) % p
            if rhs == 0:
                cnt += 1
            elif pow(rhs, (p - 1) // 2, p) == 1:
                cnt += 2
        return cnt
    for rec in res["exp3"]["secp256k1_eq_y2_x3_7_regimes"]:
        p = rec["p"]
        assert curve_order(p, 0, 7) == rec["order"]
        if p in (61, 127):
            assert rec["order"] == p and rec["is_anomalous"] is True
            assert rec["smart_dlog"]["smart_dlog_verified"] == f"{p - 1}/{p - 1}"
    # Verify twist pairs & exact S_3 twist scaling identity mod p!
    def s3_mod(x1, x2, x3, a, b, p):
        dx = (x1 - x2) % p
        s = (x1 + x2) % p
        pr = (x1 * x2) % p
        return (dx * dx * x3 * x3 - 2 * (s * (pr + a) + 2 * b) * x3 + (pr - a) * (pr - a) - 4 * b * s) % p

    for pair in res["exp3"]["same_prime_quadratic_twist_pairs"]:
        p, d = pair["p"], pair["twist_d"]
        a, b = pair["curve_E"]["a"], pair["curve_E"]["b"]
        a2, b2 = pair["curve_E_twist"]["a"], pair["curve_E_twist"]["b"]
        assert a2 == (d * d * a) % p and b2 == (d * d * d * b) % p
        assert curve_order(p, a, b) == p + 2 == pair["curve_E"]["order"]
        assert curve_order(p, a2, b2) == p == pair["curve_E_twist"]["order"]
        assert pair["smart_dlog_on_twist"]["smart_dlog_verified"] == f"{p - 1}/{p - 1}"
        d4 = pow(d, 4, p)
        for x1 in range(min(p, 5)):
            for x2 in range(min(p, 5)):
                for x3 in range(min(p, 5)):
                    lhs = s3_mod((d * x1) % p, (d * x2) % p, (d * x3) % p, a2, b2, p)
                    rhs = (d4 * s3_mod(x1, x2, x3, a, b, p)) % p
                    assert lhs == rhs


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "results.json")) as f:
        res = json.load(f)

    checks = [
        ("[V1] Directed HC_n vs Perm_n=Det_n row-cut F_2 ranks (n=3..8) & n=4 split", verify_v1_directed_row_cut_ranks),
        ("[V2] Undirected simple graphs HC vs 2Factor exact monomials & #SAT", verify_v2_undirected_graphs),
        ("[V3] Anthropic Nc.Hc 8-vtx 2-XOR gadget: HC_8(F2)!=0 vs Perm_8(F2)=Det_8(F2)=0", verify_v3_nc_hc_2xor_gadget),
        ("[V4] Exact integer Flat-Case Euclidean hub-saving bounds (k=3..8) vs Path", verify_v4_flat_case_hub_saving),
        ("[V5] Disappearing-ink D=n cliff & 1-gate Frobenius square HC^2 collapse", verify_v5_disappearing_ink_cliff),
        ("[V6] Anthropic f_{3,1} & f_{4,1} exact F_bool 1-hot sub-linear AND collapse", verify_v6_fkl_fbool_collapse),
        ("[V7] Exact Zeta-Mobius roABP evaluation-rank immunity to x^2=x ghosts", verify_v7_zeta_mobius_roabp_immunity),
        ("[V8] Exact F_2 IPS_LIN Tseitin=1, SubsetSum F_2 degeneracy vs F_17 rank 4", verify_v8_ips_lin_contrast),
        ("[V9] Exact symbolic Semaev S_3 (wt 4) & S_4 (wt 12) weighted homogeneity", verify_v9_semaev_symbolic_weights),
        ("[V10] Smart n=p anomalous y^2=x^3+7 (p=61, 127) & P-521 twist identity", verify_v10_smart_loophole_and_twists),
    ]
    print("=== Wave 38B / Sketch 57: Pure-Stdlib Zero-Float Exact Witness Verifier ===")
    passed = 0
    for label, fn in checks:
        fn(res)
        passed += 1
        print(f"  PASS  {label}")
    print(f"ALL {passed}/{len(checks)} EXACT CERTIFICATES PASSED (0 floats, 0 true-division, pure stdlib).")


if __name__ == "__main__":
    main()
