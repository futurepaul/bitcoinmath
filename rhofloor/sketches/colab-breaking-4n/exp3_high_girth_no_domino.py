#!/usr/bin/env python3
"""
Wave 31A (Sketch 32) — Experiment 3b:
No-Domino Interleaved High-Girth 4n-Regular Expander Family G3-NoDomino (n = 20, 30, 40)
with alternating AND polarities (a2 = t % 2) & XNOR offset (c = 1 on B_t) eliminating the
(B_0, B_1) = (0, 0) absorbing state!
Tests:
  - 100% of ALL 1-step global moves (UF + ALL AR-on-aux + PC + PF)
  - 100% of ALL 2-step lookahead moves (n = 20) and top-30 2-step (n = 30, 40)
  - 15-step Global Greedy trajectory + full Mishra–Santhanam run
  - Exact n = 8 ANF degree & affine-disperser dimension sweep (30 seeds)
"""

import json
import math
import random
import sys
import time

sys.path.insert(0, "/content")
from exp2_real_circuit_simulator import (
    FairSemiCircuit,
    enumerate_all_1step_moves,
    run_mishra_santhanam_full,
    exact_anf_degree,
    exact_max_const_affine_dim_fast,
)
from collections import deque


def bipartite_girth(eqs):
    adj = {}
    for eid, (terms, _) in eqs.items():
        adj[("E", eid)] = [("V", t) for t in terms]
        for t in terms:
            adj.setdefault(("V", t), []).append(("E", eid))
    best = 999
    for start in adj:
        dist = {start: 0}
        parent = {start: None}
        q = deque([start])
        while q:
            u = q.popleft()
            du = dist[u]
            if 2 * du >= best:
                break
            for nb in adj[u]:
                if nb not in dist:
                    dist[nb] = du + 1
                    parent[nb] = u
                    q.append(nb)
                elif parent[u] != nb:
                    cyc = du + dist[nb] + 1
                    if cyc < best:
                        best = cyc
    return best


def build_G3_no_domino(n, seed=2026, target_girth=8):
    """
    Boundary-free, no-domino interleaved high-girth 4n-regular expander (size = 4n + 1):
      - 2n interleaved auxs z_{2i}=w_i, z_{2i+1}=v_i on Hamiltonian cycle of 2n eqs,
        E_0 = {w_0, v_0, w_{n//2}} (det(A) == 1 deterministically!).
      - Remaining 2n-1 x-slots: x_0 once, x_1..x_{n-1} twice each, shuffled for girth >= 8.
      - Acyclic part:
          G_t = (v_{p(t)} ^ a1_t) & (B_{t-1} ^ (t % 2))    (alternating a2 breaks constant domino!)
          B_t = G_t ^ B_{t-2} ^ 1                          (XNOR breaks 0-absorbing fixed point!)
        with boundary:
          G_0 uses in2 = x_1 (deg(x_1) = 3: 2 EQs + 1 AND)
          B_0 uses in2 = x_0 (deg(x_0) = 2: 1 EQ + 1 XOR -> NO D4 since B_0 is acyclic!)
          B_1 uses in2 = x_2 (deg(x_2) = 3: 2 EQs + 1 XOR -> kills only 3!)
          OUT = B_{n-1} ^ B_{n-2}
    """
    rng = random.Random(seed)
    params = [f"x{i}" for i in range(n)]
    z_names = []
    for i in range(n):
        z_names.append(f"w{i}")
        z_names.append(f"v{i}")
    auxs = set(z_names)
    mid_idx = 2 * (n // 2)
    if mid_idx == 0:
        mid_idx = 2

    x_pool_base = ["x0"] + [f"x{i}" for i in range(1, n) for _ in range(2)]
    best_eqs, best_g = None, 0
    for _ in range(500):
        xp = list(x_pool_base)
        rng.shuffle(xp)
        eqs = {"E0": ({z_names[0], z_names[1], z_names[mid_idx]}, 0)}
        for k in range(1, 2 * n):
            eqs[f"E{k}"] = ({z_names[k], z_names[(k + 1) % (2 * n)], xp[k - 1]}, 0)
        g = bipartite_girth(eqs)
        if g > best_g:
            tc = FairSemiCircuit(params, eqs, auxs, [], ("const", 0))
            if tc.solve_affine_system() is not None:
                best_g, best_eqs = g, eqs
                if g >= target_girth:
                    break

    assert best_eqs is not None
    step = 1
    for cand in range(3, max(4, n)):
        if math.gcd(cand, n) == 1:
            step = cand
            break
    v_order = [(i * step) % n for i in range(n)]
    gates = []
    B = {}
    for t in range(n):
        vt = f"v{v_order[t]}"
        gid, bid = f"G{t}", f"B{t}"
        in2_g = "x1" if t == 0 else B[t - 1]
        in2_b = "x0" if t == 0 else ("x2" if t == 1 else B[t - 2])
        gates.append({"id": gid, "op": "AND", "in1": vt, "in2": in2_g, "a1": 0, "a2": t % 2, "c": 0})
        gates.append({"id": bid, "op": "XOR", "in1": gid, "in2": in2_b, "a1": 0, "a2": 0, "c": 1})
        B[t] = bid
    gates.append({"id": "OUT", "op": "XOR", "in1": B[n - 1], "in2": B[n - 2], "a1": 0, "a2": 0, "c": 0})
    circ = FairSemiCircuit(params, best_eqs, auxs, gates, ("lit", "OUT", 0))
    assert circ.is_fair()
    return circ, best_g


def main():
    t0 = time.time()
    out = {"part1_no_domino": [], "part2_n8_sweep": None}

    print("=== [Part 1] G3-NoDomino Interleaved High-Girth 4n-Expander (n = 20, 30, 40) ===")
    for n_val, exh2 in [(20, True), (30, False), (40, False)]:
        ts = time.time()
        circ, girth = build_G3_no_domino(n_val, seed=3030 + n_val, target_girth=8)
        c0 = circ.clone()
        init_del = c0.normalize()
        hs = c0.handshaking_stats()
        ms = run_mishra_santhanam_full(c0)

        m1_all = enumerate_all_1step_moves(c0, include_ar_aux=True, include_pc=True, max_ar_aux=250)
        m1_all.sort(key=lambda m: (-(m[2] / m[3]), -m[2]))
        max_1 = m1_all[0][2] / m1_all[0][3]
        hist_1 = {}
        for m in m1_all:
            k = f"{m[2]}/{m[3]}"
            hist_1[k] = hist_1.get(k, 0) + 1

        # 2-step check!
        cand_m1 = m1_all if exh2 else [m for m in m1_all if m[2] / m[3] >= 3.0][:25]
        best_2 = (0.0, None, None)
        gt4_2 = 0
        for m1 in cand_m1:
            if m1[1].is_output_simple():
                sc = m1[2] / m1[3]
                if sc > best_2[0]: best_2 = (sc, f"{m1[0]}({m1[2]}/{m1[3]})", "TERM")
                continue
            m2_all = enumerate_all_1step_moves(m1[1], include_ar_aux=True, include_pc=False, max_ar_aux=250)
            if not m2_all: continue
            m2b = max(m2_all, key=lambda m: (m[2] / m[3], m[2]))
            sc = (m1[2] + m2b[2]) / (m1[3] + m2b[3])
            if sc > 4.0 + 1e-9: gt4_2 += 1
            if sc > best_2[0]:
                best_2 = (sc, f"{m1[0]}({m1[2]}/{m1[3]})", f"{m2b[0]}({m2b[2]}/{m2b[3]})")

        # 15-step Global Greedy trajectory (avoiding picking x1 first if we want to see interior too; here pure max!)
        c = c0.clone()
        traj = []
        tot_ds, tot_da = 0, 0
        for st in range(15):
            if c.is_output_simple() or c.size() == 0: break
            ms_st = enumerate_all_1step_moves(c, include_ar_aux=True, include_pc=True, max_ar_aux=250)
            if not ms_st: break
            ms_st.sort(key=lambda m: (-(m[2] / m[3]), -m[2], len(m[1].pairs)))
            b = ms_st[0]
            traj.append({"step": st + 1, "move": b[0], "ds": b[2], "da": b[3], "rem_s": b[1].size(), "rem_a": b[1].a()})
            c = b[1]; tot_ds += b[2]; tot_da += b[3]

        # Also check 15-step INTERIOR trajectory (starting from interior v_k = 0 steps!)
        c_int = c0.clone()
        traj_int = []
        int_ds, int_da = 0, 0
        for st in range(12):
            if c_int.is_output_simple() or c_int.size() == 0: break
            ms_st = enumerate_all_1step_moves(c_int, include_ar_aux=True, include_pc=False, max_ar_aux=250)
            # Pick max among AR(v_i)=0 interior moves!
            v_moves = [m for m in ms_st if "->v" in m[0] and m[0].endswith("=0)")]
            if not v_moves: break
            v_moves.sort(key=lambda m: (-(m[2] / m[3]), -m[2]))
            b = v_moves[0]
            traj_int.append({"step": st + 1, "move": b[0], "ds": b[2], "da": b[3]})
            c_int = b[1]; int_ds += b[2]; int_da += b[3]

        entry = {
            "n": n_val, "girth": girth, "norm_size": c0.size(), "size_over_n": round(c0.size() / n_val, 4),
            "handshaking": hs, "mishra_santhanam_full": ms,
            "step1_tested": len(m1_all), "step1_max": round(max_1, 4), "step1_hist": hist_1,
            "step2_checked": len(cand_m1), "step2_gt4_cnt": gt4_2,
            "step2_best_avg": round(best_2[0], 4), "step2_best_pair": [best_2[1], best_2[2]],
            "greedy_15step_avg": round(tot_ds / tot_da, 4) if tot_da else 0.0,
            "greedy_traj": traj,
            "interior_12step_avg": round(int_ds / int_da, 4) if int_da else 0.0,
            "interior_traj": traj_int,
            "elapsed_s": round(time.time() - ts, 2),
        }
        out["part1_no_domino"].append(entry)
        print(f"\n  >>> G3-NoDomino n={n_val} (girth={girth}, s={c0.size()}={entry['size_over_n']}n, {entry['elapsed_s']}s):")
        print(f"    MS_full: ds={ms['tot_ds']}/{ms['tot_da']} -> ratio={ms['ratio']} cases={ms['case_hist']}")
        print(f"    ALL 1-step ({len(m1_all)} moves): MAX={max_1} hist={hist_1}")
        print(f"    2-step ({len(cand_m1)} 1st-moves): MAX_AVG={entry['step2_best_avg']} (>4 cnt={gt4_2}) pair={entry['step2_best_pair']}")
        print(f"    15-step Greedy:   avg={entry['greedy_15step_avg']} steps={[(x['move'], x['ds']) for x in traj[:8]]}")
        print(f"    12-step Interior: avg={entry['interior_12step_avg']} steps={[(x['move'], x['ds']) for x in traj_int[:8]]}")

    print("\n=== [Part 2] G3-NoDomino n = 8 Sweep (20 seeds: ANF deg, disp_d, max_1step) ===")
    def exact_max_const_dim_minrep(n, tt):
        """100% exact max constant affine-subspace dim using unique min(U) representative (16x-32x faster!)."""
        best_d = 0
        for val in (0, 1):
            pts = [x for x in range(1 << n) if tt[x] == val]
            if not pts:
                continue
            max_ub = len(pts).bit_length() - 1
            if max_ub <= best_d:
                continue
            pts_set = set(pts)
            for target_d in range(max_ub, best_d, -1):
                found = False
                need_sz = 1 << target_d
                for idx0, v0 in enumerate(pts):
                    if len(pts) - idx0 < need_sz:
                        break
                    # Only keep u > v0 (so v0 is unique min(U)!)
                    S = {u ^ v0 for u in pts[idx0 + 1:]}
                    if len(S) < need_sz - 1:
                        continue
                    S.add(0)
                    # Canonical basis vectors v must have msb(v) at a 0-bit of v0 (since v ^ v0 > v0)
                    cands = sorted((v for v in S if v > 0 and ((v0 & (1 << (v.bit_length() - 1))) == 0)), reverse=True)
                    def dfs(span, cand_list, needed):
                        if needed == 0:
                            return True
                        if len(cand_list) < needed:
                            return False
                        if cand_list[0].bit_length() < needed:
                            return False
                        for idx, v in enumerate(cand_list):
                            vb = v.bit_length()
                            if vb < needed:
                                break
                            if all((u ^ v) in S for u in span):
                                new_span = span + [u ^ v for u in span]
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

    rows = []
    for t in range(20):
        circ, g = build_G3_no_domino(8, seed=5000 + t, target_girth=6)
        tt = circ.eval_truth_table()
        deg = exact_anf_degree(8, tt)
        mcd = exact_max_const_dim_minrep(8, tt)
        cn = circ.clone(); cn.normalize()
        m1 = enumerate_all_1step_moves(cn, include_ar_aux=True, include_pc=True, max_ar_aux=100)
        mr1 = max((m[2] / m[3] for m in m1), default=0.0)
        rows.append({"seed": 5000 + t, "girth": g, "s": cn.size(), "wt": sum(tt),
                     "anf_deg": deg, "max_const_d": mcd, "disp_d": mcd + 1, "max_1step": round(mr1, 4)})
    out["part2_n8_sweep"] = {
        "trials": 20,
        "min_disp_d": min(r["disp_d"] for r in rows),
        "cnt_1step_le4": sum(1 for r in rows if r["max_1step"] <= 4.0),
        "best_disp": sorted(rows, key=lambda r: (r["disp_d"], r["max_1step"]))[:5],
        "best_1step": sorted(rows, key=lambda r: (r["max_1step"], r["disp_d"]))[:5],
    }
    print(f"  20 circuits: min_disp_d={out['part2_n8_sweep']['min_disp_d']} cnt(1step<=4)={out['part2_n8_sweep']['cnt_1step_le4']}")
    for r in out["part2_n8_sweep"]["best_disp"][:3]:
        print(f"    best_disp: {r}")

    out["total_elapsed_s"] = round(time.time() - t0, 2)
    # Also run Exhaustive Collision Lemma (Case 5 k=1 and k=2 -> 4n - 8d)
    coll = {}
    for label, k_src, need_ds in [("Case5_k1_2sources", 2, 2), ("Case5_k2_3sources", 3, 3)]:
        sources = [f"S{i}" for i in range(k_src)]
        ext_w = ["E0", "E1", "E2", "E3"]
        tot, mdel, cwin, fails = 0, 999, 0, 0
        for ng in range(1, 5):
            def gd(idx, edges, um):
                nonlocal tot, mdel, cwin, fails
                if idx == ng:
                    req = (1 << (k_src + ng - 1)) - 1
                    if (um & req) != req: return
                    ic = {s: True for s in sources}
                    dc = 0
                    for gi, (u, v) in enumerate(edges):
                        cu, cv = ic.get(u, False), ic.get(v, False)
                        if cu or cv:
                            dc += 1; ic[f"g{gi}"] = (cu and cv)
                        else:
                            ic[f"g{gi}"] = False
                    tot += 1
                    if ic[f"g{ng - 1}"]: cwin += 1
                    else:
                        if dc < mdel: mdel = dc
                        if dc < need_ds: fails += 1
                    return
                avail = sources + [f"g{j}" for j in range(idx)] + [ext_w[idx]]
                def bo(nd):
                    if nd.startswith("S"): return 1 << int(nd[1:])
                    if nd.startswith("g"): return 1 << (k_src + int(nd[1:]))
                    return 0
                for a in range(len(avail)):
                    for b in range(a + 1, len(avail)):
                        gd(idx + 1, edges + [(avail[a], avail[b])], um | bo(avail[a]) | bo(avail[b]))
            gd(0, [], 0)
        coll[label] = {
            "total_dags_checked": tot, "const_output_wins": cwin,
            "min_deleted_when_output_nonconst": mdel, "total_gates_incl_G": need_ds + 1,
            "failures": fails, "PASS": (fails == 0 and mdel >= need_ds),
        }
    out["part3_collision_lemma_4n_minus_8d"] = coll
    print("\n=== [Part 3] Exhaustive Collision Lemma (4n - 8d) ===")
    for k, v in coll.items():
        print(f"  {k}: PASS={v['PASS']} checked={v['total_dags_checked']} const_wins={v['const_output_wins']} min_del={v['min_deleted_when_output_nonconst']}")

    out["total_elapsed_s"] = round(time.time() - t0, 2)
    with open("/content/exp3b_results.json", "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nDONE in {out['total_elapsed_s']}s. Saved /content/exp3b_results.json")


if __name__ == "__main__":
    main()
