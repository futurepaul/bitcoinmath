#!/usr/bin/env python3
r"""
Wave 26C — Sketch 18, Experiment 2B:
Surgical Probe of the Exact Window [D_plucker, D_grass, D_linC] & Adversarial Router Eraser!

1. Exact OpenMP-C Bilinear Coordinate-Descent Solver over F_p for S = 2 optimized wires:
   - On p = 43 (n = 31, B = 8, M_avg = 3.75): D_plk = 2, D_grass = 2, D_linC = 4.
     Tests exact solvability at D = 2, 3, 4 with independent 100% verification on all n-1 points.
   - On p = 103 (n = 97, B = 16, M_avg = 6.0): D_plk = 6, D_grass = 9, D_linC = 14.
     Sweeps D = 6..14 with exact C coordinate-descent over C in F_p^{2B} minimizing exact
     linear inconsistency codimension (nrows - rank), independently verifying every hit!
2. Adversarial Router Test on p = 103 (n = 97, S = 2, B = 16) and p = 199 (n = 197, S = 2, B = 24):
   Even when the attacker chooses ANY router (greedily assigning curve points to the richest
   linear combiner f_j = c_{j,0} + c_{j,1} w_1 + c_{j,2} w_2), measure max curve coverage out
   of n - 1 points for degree-D wires D in {1, 2, 3}!
"""

import os

os.environ["OMP_NUM_THREADS"] = "16"
os.environ["OPENBLAS_NUM_THREADS"] = "16"
os.environ["MKL_NUM_THREADS"] = "16"

import json
import random
import subprocess
import time

from exp2_bounty1a_combiner_eraser import (
    C_BIN,
    ensure_c_bin,
    enumerate_subgroup,
    eval_basis_VD_mod_const,
    route_general_balanced,
    build_strips_data,
    solve_linear_mod_p,
)


def run_coord_c(p: int, S: int, d: int, strips_data, restarts=64, max_sweeps=4, seed=42):
    B = len(strips_data)
    lines = [f"coord {p} {S} {d} {B}"]
    for ks_j, phis_j in strips_data:
        lines.append(str(len(ks_j)))
        for k_val, phi_vec in zip(ks_j, phis_j):
            lines.append(f"{k_val} " + " ".join(map(str, phi_vec)))
    lines.append(f"{restarts} {max_sweeps} {seed}")
    payload = "\n".join(lines) + "\n"
    proc = subprocess.run([C_BIN], input=payload, text=True, capture_output=True, check=True)
    out = proc.stdout.strip()
    kv = {}
    C_vals = None
    for tok in out.split()[1:]:
        k, v = tok.split("=")
        if k == "C":
            C_vals = [int(x) for x in v.split(",")]
        else:
            kv[k] = int(v)
    kv["C_vals"] = C_vals
    return kv


def verify_solution_in_python(pts, pt_to_k, routes, B, S, phi_rows, d, p, C_vals):
    """Given C_vals (length B*S), solve linearly for A=(w_1..w_S) and verify 100% of n-1 points!"""
    by_j = [[] for _ in range(B)]
    for i, j in enumerate(routes):
        by_j[j].append(i)
    A_mat = []
    b_vec = []
    for j in range(B):
        idxs = by_j[j]
        i0 = idxs[0]
        k0 = pt_to_k[pts[i0]] % p
        p0 = phi_rows[i0]
        cj = [C_vals[j * S + r] % p for r in range(S)]
        for i in idxs[1:]:
            u = [(phi_rows[i][c] - p0[c]) % p for c in range(d)]
            row = []
            for r in range(S):
                row.extend([(cj[r] * val) % p for val in u])
            A_mat.append(row)
            b_vec.append((pt_to_k[pts[i]] - k0) % p)
    ok, _, A_vec = solve_linear_mod_p(A_mat, b_vec, p)
    if not ok:
        return False
    # Check 100% of all n-1 points!
    ws = [A_vec[r * d : (r + 1) * d] for r in range(S)]
    hits = 0
    for j in range(B):
        idxs = by_j[j]
        cj = [C_vals[j * S + r] % p for r in range(S)]
        i0 = idxs[0]
        s0 = sum(
            cj[r] * (sum(ws[r][c] * phi_rows[i0][c] for c in range(d)) % p)
            for r in range(S)
        ) % p
        c0 = (pt_to_k[pts[i0]] - s0) % p
        for i in idxs:
            si = sum(
                cj[r] * (sum(ws[r][c] * phi_rows[i][c] for c in range(d)) % p)
                for r in range(S)
            ) % p
            if (c0 + si) % p == pt_to_k[pts[i]] % p:
                hits += 1
    return hits == len(pts)


def test_adversarial_router(p, n, pts, pt_to_k, B, S=2, D_list=(1, 2, 3), trials_A=20, seed=777):
    rng = random.Random(seed)
    m = len(pts)
    ks = [pt_to_k[P] % p for P in pts]
    out = []
    for D in D_list:
        phi_rows, d = eval_basis_VD_mod_const(pts, p, D)
        best_cov = 0
        best_strip_sizes = []
        wire_candidates = []
        if D == 1:
            wire_candidates.append([[P[0] % p, P[1] % p] for P in pts])
        if D == 2:
            wire_candidates.append([[P[1] % p, (P[0] * P[1]) % p] for P in pts])
        for _ in range(trials_A):
            a1 = [rng.randrange(p) for _ in range(d)]
            a2 = [rng.randrange(p) for _ in range(d)]
            W = [
                [
                    sum(a1[c] * phi_rows[i][c] for c in range(d)) % p,
                    sum(a2[c] * phi_rows[i][c] for c in range(d)) % p,
                ]
                for i in range(m)
            ]
            wire_candidates.append(W)

        for W in wire_candidates:
            uncovered = set(range(m))
            strip_sizes = []
            for _ in range(B):
                if len(uncovered) <= S + 1:
                    strip_sizes.append(len(uncovered))
                    uncovered.clear()
                    break
                unc_list = list(uncovered)
                best_hits = set()
                for _t in range(250):
                    tri = rng.sample(unc_list, S + 1)
                    A_mat = [[1, W[i][0], W[i][1]] for i in tri]
                    b_vec = [ks[i] for i in tri]
                    ok, _, coef = solve_linear_mod_p(A_mat, b_vec, p)
                    if not ok:
                        continue
                    c0, c1, c2 = coef
                    hits = {i for i in unc_list if (c0 + c1 * W[i][0] + c2 * W[i][1]) % p == ks[i]}
                    if len(hits) > len(best_hits):
                        best_hits = hits
                strip_sizes.append(len(best_hits))
                uncovered -= best_hits
            cov = m - len(uncovered)
            if cov > best_cov:
                best_cov = cov
                best_strip_sizes = strip_sizes
        out.append({
            "D": D,
            "d": d,
            "B": B,
            "S": S,
            "trivial_interp_B_Splus1": B * (S + 1),
            "best_greedy_adv_coverage": best_cov,
            "total_points": m,
            "max_single_strip_hits": max(best_strip_sizes) if best_strip_sizes else 0,
            "avg_strip_hits": sum(best_strip_sizes) / len(best_strip_sizes) if best_strip_sizes else 0.0,
        })
    return out


def main():
    t0 = time.time()
    ensure_c_bin()
    print("=" * 96)
    print("WAVE 26C — SKETCH 18 EXPERIMENT 2B: EXACT C BILINEAR SOLVER & ADVERSARIAL ROUTER ERASER")
    print("=" * 96)

    # 1. Exact bilinear search on p = 43 (n = 31, B = 8, S = 2)
    G43, pts43, pk43 = enumerate_subgroup(43, 0, 7, 31)
    routes43 = route_general_balanced(pts43, 8, seed=2302 + 43)
    print("\n[1] Exact Bilinear Search on p = 43 (n = 31, B = 8, S = 2; D_plk=2, D_grass=2, D_linC=4)")
    res43 = []
    for D in [2, 3, 4]:
        phi_rows, d = eval_basis_VD_mod_const(pts43, 43, D)
        strips = build_strips_data(pts43, pk43, routes43, 8, phi_rows)
        r = run_coord_c(43, 2, d, strips, restarts=256, max_sweeps=6, seed=4300 + D)
        ver = False
        if r["solved"] == 1:
            ver = verify_solution_in_python(pts43, pk43, routes43, 8, 2, phi_rows, d, 43, r["C_vals"])
            assert ver, f"Verification failed at p=43, D={D}!"
        print(f"  D={D} (d={d:2d}, 2d={2*d:2d} vs eqs={r['nrows']:2d}): solved={bool(r['solved'])}, "
              f"verified={ver}, best_inc={r['best_inc']} (rst={r['restart']})")
        res43.append({"D": D, "d": d, "nrows": r["nrows"], "ncols": r["ncols"],
                      "solved": bool(r["solved"]), "verified": ver, "best_inc": r["best_inc"]})

    # 2. Exact bilinear search on p = 103 (n = 97, B = 16, S = 2)
    G103, pts103, pk103 = enumerate_subgroup(103, 0, 5, 97)
    routes103 = route_general_balanced(pts103, 16, seed=2302 + 103)
    print("\n[2] Exact Bilinear Search on p = 103 (n = 97, B = 16, S = 2; D_plk=6, D_grass=9, D_linC=14)")
    res103 = []
    for D in [8, 9, 10, 11, 12, 13, 14]:
        phi_rows, d = eval_basis_VD_mod_const(pts103, 103, D)
        strips = build_strips_data(pts103, pk103, routes103, 16, phi_rows)
        r = run_coord_c(103, 2, d, strips, restarts=32, max_sweeps=4, seed=10300 + D)
        ver = False
        if r["solved"] == 1:
            ver = verify_solution_in_python(pts103, pk103, routes103, 16, 2, phi_rows, d, 103, r["C_vals"])
            assert ver, f"Verification failed at p=103, D={D}!"
        print(f"  D={D:2d} (d={d:2d}, 2d={2*d:2d} vs eqs={r['nrows']:2d}): solved={bool(r['solved'])}, "
              f"verified={ver}, best_inc={r['best_inc']} (rst={r['restart']})")
        res103.append({"D": D, "d": d, "nrows": r["nrows"], "ncols": r["ncols"],
                       "solved": bool(r["solved"]), "verified": ver, "best_inc": r["best_inc"]})

    # 3. Adversarial Greedy Router Test on p = 103 and p = 199
    print("\n[3] Adversarial Greedy Router Test (S = 2, B = ceil(n^0.6)): Max Curve Points Covered")
    adv103 = test_adversarial_router(103, 97, pts103, pk103, B=16, S=2, D_list=(1, 2, 3), trials_A=20)
    for row in adv103:
        print(f"  p=103 (n-1=96, B=16, trivial B(S+1)=48) D={row['D']}: "
              f"best_cov={row['best_greedy_adv_coverage']}/{row['total_points']}, "
              f"max_strip={row['max_single_strip_hits']}, avg_strip={row['avg_strip_hits']:.2f}")

    G199, pts199, pk199 = enumerate_subgroup(199, 1, 3, 197)
    adv199 = test_adversarial_router(199, 197, pts199, pk199, B=24, S=2, D_list=(1, 2, 3), trials_A=10)
    for row in adv199:
        print(f"  p=199 (n-1=196, B=24, trivial B(S+1)=72) D={row['D']}: "
              f"best_cov={row['best_greedy_adv_coverage']}/{row['total_points']}, "
              f"max_strip={row['max_single_strip_hits']}, avg_strip={row['avg_strip_hits']:.2f}")

    out = {
        "p43_bilinear": res43,
        "p103_bilinear": res103,
        "adv_router_p103": adv103,
        "adv_router_p199": adv199,
        "elapsed_s": time.time() - t0,
    }
    out_path = os.path.join(os.path.dirname(__file__), "exp2b_results.json")
    with open(out_path, "w") as fp:
        json.dump(out, fp, indent=2)
    print(f"\nSaved {out_path} in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
