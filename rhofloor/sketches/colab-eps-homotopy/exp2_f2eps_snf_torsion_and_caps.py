#!/usr/bin/env python3
"""
Wave 32D / Sketch 37 — Experiment 2:
Exact PID F_2[eps]-SNF Torsion Across the Homotopy (eps = 0 -> eps = 1),
Triple Loophole Test (ExistsHC vs ExistsPM vs Exists2Factor vs Rand_MonoHC vs RandCirc),
eps-Shifted Partial Derivative SNF (SPD_{k,l}(eps)), and Exact Circuit-Size vs Torsion/Rank Caps!
"""

from __future__ import annotations

import itertools
import json
import math
import random
import time
from collections import Counter, defaultdict
from typing import Dict, List, Optional, Sequence, Set, Tuple

# Reuse exact F_2[eps] and R_eps primitives (self-contained so script runs standalone on Colab)

def f2eps_mul(a: int, b: int) -> int:
    if a == 0 or b == 0:
        return 0
    if a.bit_count() < b.bit_count():
        a, b = b, a
    res = 0
    while b:
        lsb = b & -b
        res ^= a << (lsb.bit_length() - 1)
        b ^= lsb
    return res


def f2eps_divmod(a: int, b: int) -> Tuple[int, int]:
    if b == 0:
        raise ZeroDivisionError("f2eps_divmod by zero")
    db = b.bit_length() - 1
    q = 0
    while a and (a.bit_length() - 1) >= db:
        sh = (a.bit_length() - 1) - db
        q ^= 1 << sh
        a ^= b << sh
    return q, a


def f2eps_egcd(a: int, b: int) -> Tuple[int, int, int]:
    u0, u1 = 1, 0
    v0, v1 = 0, 1
    while b:
        q, r = f2eps_divmod(a, b)
        a, b = b, r
        u0, u1 = u1, u0 ^ f2eps_mul(q, u1)
        v0, v1 = v1, v0 ^ f2eps_mul(q, v1)
    return a, u0, v0


def f2eps_factor_split(a: int) -> Tuple[int, int, int]:
    if a == 0:
        return (-1, -1, 0)
    v0 = (a & -a).bit_length() - 1
    u = a >> v0
    v1 = 0
    while (u.bit_count() & 1) == 0:
        u, rem = f2eps_divmod(u, 0b11)
        assert rem == 0
        v1 += 1
    return v0, v1, u


def f2eps_str(a: int) -> str:
    if a == 0:
        return "0"
    v0, v1, u = f2eps_factor_split(a)
    parts = []
    if v0 == 1:
        parts.append("e")
    elif v0 > 1:
        parts.append(f"e^{v0}")
    if v1 == 1:
        parts.append("(1+e)")
    elif v1 > 1:
        parts.append(f"(1+e)^{v1}")
    if u != 1:
        terms = []
        for i in range(u.bit_length()):
            if (u >> i) & 1:
                terms.append("1" if i == 0 else ("e" if i == 1 else f"e^{i}"))
        parts.append("(" + "+".join(terms) + ")")
    return "*".join(parts) if parts else "1"


def gf2_rank_bitrows(rows: Sequence[int]) -> int:
    basis: Dict[int, int] = {}
    for r in rows:
        x = r
        while x:
            p = x.bit_length() - 1
            b = basis.get(p)
            if b is None:
                basis[p] = x
                break
            x ^= b
    return len(basis)


def f2eps_snf(mat: List[List[int]], verify: bool = True) -> List[int]:
    nz_rows = [row for row in mat if any(v != 0 for v in row)]
    if not nz_rows:
        return []
    n_cols_raw = len(nz_rows[0])
    nz_col_idxs = [c for c in range(n_cols_raw) if any(row[c] != 0 for row in nz_rows)]
    M = [[row[c] for c in nz_col_idxs] for row in nz_rows]
    R = len(M)
    C = len(M[0])

    inv_factors: List[int] = []
    t = 0
    while t < R and t < C:
        best_deg = 10**9
        best_rc = None
        for r in range(t, R):
            row_r = M[r]
            for c in range(t, C):
                v = row_r[c]
                if v != 0:
                    dv = v.bit_length() - 1
                    if dv < best_deg:
                        best_deg = dv
                        best_rc = (r, c)
                        if best_deg == 0:
                            break
            if best_deg == 0:
                break
        if best_rc is None:
            break
        pr, pc = best_rc
        if pr != t:
            M[t], M[pr] = M[pr], M[t]
        if pc != t:
            for r in range(R):
                M[r][t], M[r][pc] = M[r][pc], M[r][t]

        while True:
            changed = False
            for r in range(t + 1, R):
                if M[r][t] != 0:
                    piv = M[t][t]
                    q, rem = f2eps_divmod(M[r][t], piv)
                    if rem == 0:
                        row_t = M[t]
                        row_r = M[r]
                        for c in range(t, C):
                            if row_t[c]:
                                row_r[c] ^= f2eps_mul(q, row_t[c])
                    else:
                        g, u, v = f2eps_egcd(piv, M[r][t])
                        p_g, r1 = f2eps_divmod(piv, g)
                        m_g, r2 = f2eps_divmod(M[r][t], g)
                        assert r1 == 0 and r2 == 0
                        row_t = M[t]
                        row_r = M[r]
                        for c in range(t, C):
                            a, b = row_t[c], row_r[c]
                            row_t[c] = f2eps_mul(u, a) ^ f2eps_mul(v, b)
                            row_r[c] = f2eps_mul(m_g, a) ^ f2eps_mul(p_g, b)
                        changed = True

            for c in range(t + 1, C):
                if M[t][c] != 0:
                    piv = M[t][t]
                    q, rem = f2eps_divmod(M[t][c], piv)
                    if rem == 0:
                        for r in range(t, R):
                            if M[r][t]:
                                M[r][c] ^= f2eps_mul(q, M[r][t])
                    else:
                        g, u, v = f2eps_egcd(piv, M[t][c])
                        p_g, r1 = f2eps_divmod(piv, g)
                        m_g, r2 = f2eps_divmod(M[t][c], g)
                        assert r1 == 0 and r2 == 0
                        for r in range(t, R):
                            a, b = M[r][t], M[r][c]
                            M[r][t] = f2eps_mul(u, a) ^ f2eps_mul(v, b)
                            M[r][c] = f2eps_mul(m_g, a) ^ f2eps_mul(p_g, b)
                        changed = True

            if changed:
                continue

            piv = M[t][t]
            if piv == 1:
                break
            bad_r = -1
            for r in range(t + 1, R):
                row_r = M[r]
                for c in range(t + 1, C):
                    val = row_r[c]
                    if val != 0:
                        _, rem = f2eps_divmod(val, piv)
                        if rem != 0:
                            bad_r = r
                            break
                if bad_r != -1:
                    break
            if bad_r == -1:
                break
            row_t = M[t]
            row_b = M[bad_r]
            for c in range(t, C):
                row_t[c] ^= row_b[c]

        inv_factors.append(M[t][t])
        t += 1

    if verify:
        for i in range(len(inv_factors) - 1):
            _, rem = f2eps_divmod(inv_factors[i + 1], inv_factors[i])
            assert rem == 0
        rows0 = []
        rows1 = []
        for row in nz_rows:
            b0 = 0
            b1 = 0
            for ci, c in enumerate(nz_col_idxs):
                v = row[c]
                if v & 1:
                    b0 |= 1 << ci
                if v.bit_count() & 1:
                    b1 |= 1 << ci
            if b0:
                rows0.append(b0)
            if b1:
                rows1.append(b1)
        assert gf2_rank_bitrows(rows0) == sum(1 for d in inv_factors if (d & 1) == 1)
        assert gf2_rank_bitrows(rows1) == sum(1 for d in inv_factors if (d.bit_count() & 1) == 1)

    return inv_factors


def summarize_snf_compact(inv_factors: List[int]) -> Dict[str, object]:
    r = len(inv_factors)
    splits = [f2eps_factor_split(d) for d in inv_factors]
    a_spec = [v0 for v0, _, _ in splits]
    b_spec = [v1 for _, v1, _ in splits]
    u_non1 = [f2eps_str(u) for _, _, u in splits if u != 1]
    rk0 = sum(1 for a in a_spec if a == 0)
    rk1 = sum(1 for b in b_spec if b == 0)
    sum_deg = sum(d.bit_length() - 1 for d in inv_factors)
    return {
        "rk0": rk0,
        "rk_e": r,
        "rk1": rk1,
        "tor_e": r - rk0,
        "tor_1pe": r - rk1,
        "a_max": max(a_spec) if a_spec else 0,
        "b_max": max(b_spec) if b_spec else 0,
        "sum_a": sum(a_spec),
        "sum_b": sum(b_spec),
        "sum_deg": sum_deg,
        "n_phantom": len(u_non1),
        "a_hist": dict(sorted(Counter(a_spec).items())),
        "b_hist": dict(sorted(Counter(b_spec).items())),
        "non_unit_factors": [f2eps_str(d) for d in inv_factors if d != 1],
    }


REps = Dict[int, int]


def reps_add(a: REps, b: REps) -> REps:
    if len(a) < len(b):
        a, b = b, a
    out = dict(a)
    for m, cb in b.items():
        v = out.get(m, 0) ^ cb
        if v:
            out[m] = v
        elif m in out:
            del out[m]
    return out


def reps_mul(a: REps, b: REps) -> REps:
    if not a or not b:
        return {}
    out: REps = {}
    for s, cs in a.items():
        for t, ct in b.items():
            u = s | t
            ov = (s & t).bit_count()
            prod = f2eps_mul(cs, ct) << ov
            v = out.get(u, 0) ^ prod
            if v:
                out[u] = v
            elif u in out:
                del out[u]
    return out


def reps_lin(mask: int, const: int = 0) -> REps:
    out: REps = {}
    if const & 1:
        out[0] = 1
    m = mask
    while m:
        lsb = m & -m
        out[lsb] = 1
        m ^= lsb
    return out


def reps_cut_matrix(p: REps, X_vars: Sequence[int], Y_vars: Sequence[int]) -> List[List[int]]:
    x_pos = {v: i for i, v in enumerate(X_vars)}
    y_pos = {v: i for i, v in enumerate(Y_vars)}
    row_map: Dict[int, int] = {}
    col_map: Dict[int, int] = {}
    entries: List[Tuple[int, int, int]] = []
    for m, coeff in p.items():
        rx = 0
        ry = 0
        mm = m
        while mm:
            lsb = mm & -mm
            v = lsb.bit_length() - 1
            if v in x_pos:
                rx |= 1 << x_pos[v]
            else:
                ry |= 1 << y_pos[v]
            mm ^= lsb
        if rx not in row_map:
            row_map[rx] = len(row_map)
        if ry not in col_map:
            col_map[ry] = len(col_map)
        entries.append((row_map[rx], col_map[ry], coeff))
    if not entries:
        return []
    mat = [[0] * len(col_map) for _ in range(len(row_map))]
    for r, c, coeff in entries:
        mat[r][c] ^= coeff
    return mat


def canonical_ie_reps(witnesses: Sequence[int]) -> REps:
    """F_W^{IE}(x; eps) = 1 + prod_{w in W} (1 + x^w) in R_eps (mod 2)."""
    p: REps = {0: 1}
    for w in witnesses:
        # p = p + p * x^w
        add: Dict[int, int] = {}
        for m, cm in p.items():
            u = m | w
            ov = (m & w).bit_count()
            add[u] = add.get(u, 0) ^ (cm << ov)
        for u, cu in add.items():
            if cu:
                v = p.get(u, 0) ^ cu
                if v:
                    p[u] = v
                elif u in p:
                    del p[u]
    # F = 1 + p
    v0 = p.get(0, 0) ^ 1
    if v0:
        p[0] = v0
    elif 0 in p:
        del p[0]
    return p


def enumerate_pms(n: int, edges: List[Tuple[int, int]]) -> List[int]:
    target = n // 2
    m = len(edges)
    out: List[int] = []
    def dfs(start: int, used: int, mask: int, cnt: int) -> None:
        if cnt == target:
            out.append(mask)
            return
        if m - start < target - cnt:
            return
        for i in range(start, m):
            u, v = edges[i]
            uv = (1 << u) | (1 << v)
            if (used & uv) == 0:
                dfs(i + 1, used | uv, mask | (1 << i), cnt + 1)
    dfs(0, 0, 0, 0)
    return sorted(out)


def enumerate_2factors(n: int, edges: List[Tuple[int, int]]) -> Tuple[List[int], List[int]]:
    m = len(edges)
    deg = [0] * n
    rem = [0] * n
    for u, v in edges:
        rem[u] += 1
        rem[v] += 1
    twofs: List[int] = []
    def dfs(i: int, mask: int, chosen: int) -> None:
        if chosen == n:
            if all(d == 2 for d in deg):
                twofs.append(mask)
            return
        if i == m or chosen + (m - i) < n:
            return
        u, v = edges[i]
        rem[u] -= 1
        rem[v] -= 1
        if deg[u] < 2 and deg[v] < 2:
            deg[u] += 1
            deg[v] += 1
            if deg[u] + rem[u] >= 2 and deg[v] + rem[v] >= 2:
                dfs(i + 1, mask | (1 << i), chosen + 1)
            deg[u] -= 1
            deg[v] -= 1
        if deg[u] + rem[u] >= 2 and deg[v] + rem[v] >= 2:
            dfs(i + 1, mask, chosen)
        rem[u] += 1
        rem[v] += 1
    dfs(0, 0, 0)
    twofs.sort()
    hcs: List[int] = []
    for mk in twofs:
        adj = [[] for _ in range(n)]
        for i, (u, v) in enumerate(edges):
            if (mk >> i) & 1:
                adj[u].append(v)
                adj[v].append(u)
        seen = [False] * n
        comps = 0
        for s in range(n):
            if not seen[s]:
                comps += 1
                cur = s
                while not seen[cur]:
                    seen[cur] = True
                    nxt = [w for w in adj[cur] if not seen[w]]
                    if not nxt:
                        break
                    cur = nxt[0]
        if comps == 1:
            hcs.append(mk)
    return twofs, hcs


def exact_2adic_snf_tor(mat_rows: List[List[int]]) -> int:
    R = len(mat_rows)
    C = len(mat_rows[0]) if R else 0
    M = [list(row) for row in mat_rows]
    MOD = 1 << 24
    inv_v2: List[int] = []
    r0 = c0 = 0
    while r0 < R and c0 < C:
        best_v = 100
        best_rc = None
        for r in range(r0, R):
            for c in range(c0, C):
                val = M[r][c] % MOD
                if val:
                    vv = (val & -val).bit_length() - 1
                    if vv < best_v:
                        best_v = vv
                        best_rc = (r, c)
                        if best_v == 0:
                            break
            if best_v == 0:
                break
        if best_rc is None:
            break
        pr, pc = best_rc
        if pr != r0:
            M[r0], M[pr] = M[pr], M[r0]
        if pc != c0:
            for r in range(R):
                M[r][c0], M[r][pc] = M[r][pc], M[r][c0]
        inv_v2.append(best_v)
        piv = M[r0][c0] % MOD
        inv_odd = pow(piv >> best_v, -1, MOD)
        for r in range(r0 + 1, R):
            val = M[r][c0] % MOD
            if val:
                q = ((val >> best_v) * inv_odd) % MOD
                for c in range(c0, C):
                    M[r][c] = (M[r][c] - q * M[r0][c]) % MOD
        for c in range(c0 + 1, C):
            val = M[r0][c] % MOD
            if val:
                q = ((val >> best_v) * inv_odd) % MOD
                for r in range(r0 + 1, R):
                    M[r][c] = (M[r][c] - q * M[r][c0]) % MOD
                M[r0][c] = 0
        r0 += 1
        c0 += 1
    rk2 = sum(1 for v in inv_v2 if v == 0)
    return len(inv_v2) - rk2


def build_tt_exists(d: int, witnesses: Sequence[int]) -> List[int]:
    n = 1 << d
    tt = [0] * n
    for w in witnesses:
        tt[w] = 1
    for bit in range(d):
        step = 1 << bit
        for i in range(0, n, step << 1):
            for j in range(step):
                tt[i + j + step] |= tt[i + j]
    return tt


# =============================================================================
# PART 2A: Triple Loophole Test on Canonical IE Lift F_W^{IE}(x; eps)
#          (ExistsPM vs Exists2F vs ExistsHC vs Rand_MonoHC across 6 graphs!)
# =============================================================================

def run_part2a_triple_loophole_ie() -> Dict[str, object]:
    print("\n" + "=" * 92, flush=True)
    print("PART 2A: TRIPLE LOOPHOLE TEST — CANONICAL IE F_W^{IE}(x; eps) F_2[eps]-SNF vs 2-ADIC SNF", flush=True)
    print("=" * 92, flush=True)

    K4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    Prism6 = [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)]
    K33 = [(i, 3 + j) for i in range(3) for j in range(3)]
    G6_10e = Prism6 + [(0, 4)]
    Oct6 = [(i, j) for i in range(6) for j in range(i + 1, 6) if (i, j) not in {(0, 3), (1, 4), (2, 5)}]
    Cube8 = [(u, v) for u in range(8) for v in range(u + 1, 8) if (u ^ v).bit_count() == 1]

    graph_list = [
        ("K_4", 4, K4, {0, 1}),
        ("Prism_6", 6, Prism6, {0, 1, 2}),
        ("K_3_3", 6, K33, {0, 1, 2}),
        ("G6_10e_2tri", 6, G6_10e, {0, 1, 2}),
        ("Octahedron_6", 6, Oct6, {0, 1, 2}),
        ("Cube_8", 8, Cube8, {0, 1, 2, 3}),
    ]

    rng = random.Random(20261207)
    out: Dict[str, object] = {}

    print(f"  {'Graph':12s} | {'Func':11s} | {'#W':>2s} | {'rk0->rkE->rk1':13s} | "
          f"{'tor_e':>5s} {'tor1e':>5s} {'aMax':>4s} {'bMax':>4s} {'phU':>3s} | {'tor2(Z)':>7s}", flush=True)
    print("  " + "-" * 86, flush=True)

    for gname, n, edges, VL in graph_list:
        d = len(edges)
        EL = [i for i, (u, v) in enumerate(edges) if u in VL and v in VL]
        ER = [i for i, (u, v) in enumerate(edges) if u not in VL and v not in VL]
        EC = [i for i, (u, v) in enumerate(edges) if (u in VL) != (v in VL)]
        half = len(EC) // 2
        X_idx = EL + EC[:half]
        Y_idx = ER + EC[half:]

        pms = enumerate_pms(n, edges)
        twofs, hcs = enumerate_2factors(n, edges)

        g_entry: Dict[str, object] = {}
        for pname, ws in [("ExistsPM", pms), ("Exists2F", twofs), ("ExistsHC", hcs)]:
            poly = canonical_ie_reps(ws)
            mat = reps_cut_matrix(poly, X_idx, Y_idx)
            snf = summarize_snf_compact(f2eps_snf(mat))
            # Compare directly with Paul's 2-adic SNF torsion on the EXACT same cut!
            tt = build_tt_exists(d, ws)
            mat_z = []
            for x in range(1 << len(X_idx)):
                mx = sum((1 << X_idx[b]) for b in range(len(X_idx)) if (x >> b) & 1)
                row = []
                for y in range(1 << len(Y_idx)):
                    my = sum((1 << Y_idx[b]) for b in range(len(Y_idx)) if (y >> b) & 1)
                    row.append(tt[mx | my])
                mat_z.append(row)
            tor2 = exact_2adic_snf_tor(mat_z)
            snf["tor2_Z"] = tor2
            snf["n_witnesses"] = len(ws)
            snf["deg_eps"] = max((c.bit_length() - 1 for c in poly.values()), default=0)
            g_entry[pname] = snf
            rk_str = f"{snf['rk0']:2d} -> {snf['rk_e']:2d} -> {snf['rk1']:2d}"
            print(f"  {gname:12s} | {pname:11s} | {len(ws):2d} | {rk_str:13s} | "
                  f"{snf['tor_e']:5d} {snf['tor_1pe']:5d} {snf['a_max']:4d} {snf['b_max']:4d} {snf['n_phantom']:3d} | {tor2:7d}",
                  flush=True)

        # Rand_MonoHC control: 8 random seeds of len(hcs) distinct random n-edge subsets!
        all_n_sets = [sum(1 << i for i in comb) for comb in itertools.combinations(range(d), n)]
        r_tor_e, r_tor_1pe, r_amax, r_bmax, r_tor2, r_ph = [], [], [], [], [], []
        n_seeds = 8 if len(hcs) <= 12 else 5
        for _ in range(n_seeds):
            rws = sorted(rng.sample(all_n_sets, len(hcs)))
            poly = canonical_ie_reps(rws)
            mat = reps_cut_matrix(poly, X_idx, Y_idx)
            snf = summarize_snf_compact(f2eps_snf(mat, verify=True))
            tt = build_tt_exists(d, rws)
            mat_z = [
                [tt[sum((1 << X_idx[b]) for b in range(len(X_idx)) if (x >> b) & 1) |
                    sum((1 << Y_idx[b]) for b in range(len(Y_idx)) if (y >> b) & 1)]
                 for y in range(1 << len(Y_idx))]
                for x in range(1 << len(X_idx))
            ]
            r_tor_e.append(snf["tor_e"])
            r_tor_1pe.append(snf["tor_1pe"])
            r_amax.append(snf["a_max"])
            r_bmax.append(snf["b_max"])
            r_ph.append(snf["n_phantom"])
            r_tor2.append(exact_2adic_snf_tor(mat_z))
        g_entry["Rand_MonoHC"] = {
            "n_seeds": n_seeds,
            "tor_e_list": r_tor_e,
            "tor_1pe_list": r_tor_1pe,
            "a_max_list": r_amax,
            "b_max_list": r_bmax,
            "n_phantom_list": r_ph,
            "tor2_Z_list": r_tor2,
            "tor_e_mean": round(sum(r_tor_e) / n_seeds, 2),
            "tor_1pe_mean": round(sum(r_tor_1pe) / n_seeds, 2),
            "tor2_Z_mean": round(sum(r_tor2) / n_seeds, 2),
        }
        print(f"  {gname:12s} | {'Rand_Mono':11s} | {len(hcs):2d} | {'(mean ' + str(n_seeds) + 's)':13s} | "
              f"{sum(r_tor_e)/n_seeds:5.2f} {sum(r_tor_1pe)/n_seeds:5.2f} {sum(r_amax)/n_seeds:4.1f} "
              f"{sum(r_bmax)/n_seeds:4.1f} {sum(r_ph)/n_seeds:3.1f} | {sum(r_tor2)/n_seeds:7.2f}", flush=True)
        out[gname] = g_entry

    # Also test Conditioned Crossing-Cut on Cube_8 (setting x|_{EC} = 1 inside F_W^{IE}!)
    print("\n  --- Cube_8 Conditioned Crossing-Cut (x|_{EC} = 1) in R_eps ---", flush=True)
    VL = {0, 1, 2, 3}
    EL = [i for i, (u, v) in enumerate(Cube8) if u in VL and v in VL]
    ER = [i for i, (u, v) in enumerate(Cube8) if u not in VL and v not in VL]
    EC_mask = sum(1 << i for i, (u, v) in enumerate(Cube8) if (u in VL) != (v in VL))
    pms8 = enumerate_pms(8, Cube8)
    twofs8, hcs8 = enumerate_2factors(8, Cube8)
    cond_out = {}
    for pname, ws in [("ExistsPM", pms8), ("Exists2F", twofs8), ("ExistsHC", hcs8)]:
        # Project witnesses by setting EC edges to 1 (removing EC bits from each witness mask!)
        pws = [w & ~EC_mask for w in ws]
        # Note: in F_W^{IE}(x_L, x_R, 1_EC; eps), setting x_c = 1 means overlapping EC edges have 1^2 = 1?
        # Wait: if we substitute x_c = 1 BEFORE x^2 = eps*x vs AFTER x^2 = eps*x!
        # Let's do BOTH: (a) evaluate F_W^{IE}(x; eps) first, THEN restrict x_c = 1 (setting x^S -> x^{S \ EC})!
        # That preserves the EXACT eps-overlaps on EC edges!
        poly_full = canonical_ie_reps(ws)
        poly_cond: REps = {}
        for m, cm in poly_full.items():
            mc = m & ~EC_mask
            v = poly_cond.get(mc, 0) ^ cm
            if v:
                poly_cond[mc] = v
            elif mc in poly_cond:
                del poly_cond[mc]
        snf_c = summarize_snf_compact(f2eps_snf(reps_cut_matrix(poly_cond, EL, ER)))
        cond_out[pname] = snf_c
        print(f"  Cube_8 cond {pname:9s}: rk0={snf_c['rk0']} -> rk(e)={snf_c['rk_e']} -> rk1={snf_c['rk1']} | "
              f"tor_e={snf_c['tor_e']}, tor_1pe={snf_c['tor_1pe']} | non_unit={snf_c['non_unit_factors']}", flush=True)
    out["Cube_8_conditioned_EC1"] = cond_out
    return out


# =============================================================================
# PART 2B: Exact eps-Shifted Partial Derivative Matrix SPD_{k,l}(eps) SNF!
# =============================================================================

def spd_eps_snf(poly: REps, n_vars: int, k: int, ell: int) -> Dict[str, object]:
    """
    Build exact F_2[eps] Shifted Partial Derivative matrix SPD_{k, ell}(poly; eps):
      Rows: (alpha, beta) with |alpha| == k, |beta| <= ell
      Cols: square-free monomials x^S
      Entry: coefficient of x^S in x^beta * Delta^alpha(poly) computed in R_eps!
    """
    # Precompute Delta^alpha(poly) for |alpha| == k
    row_dicts: List[Dict[int, int]] = []
    col_map: Dict[int, int] = {}
    shifts = [sum(1 << i for i in comb) for r in range(ell + 1) for comb in itertools.combinations(range(n_vars), r)]
    for alpha_comb in itertools.combinations(range(n_vars), k):
        amask = sum(1 << i for i in alpha_comb)
        deriv: REps = {}
        for m, c in poly.items():
            if (m & amask) == amask:
                deriv[m ^ amask] = c
        if not deriv:
            continue
        for bmask in shifts:
            rd: Dict[int, int] = {}
            for m, c in deriv.items():
                u = m | bmask
                ov = (m & bmask).bit_count()
                v = rd.get(u, 0) ^ (c << ov)
                if v:
                    rd[u] = v
                elif u in rd:
                    del rd[u]
            if rd:
                for u in rd:
                    if u not in col_map:
                        col_map[u] = len(col_map)
                row_dicts.append(rd)
    if not row_dicts:
        return {"rows": 0, "cols": 0, "snf": summarize_snf_compact([])}
    n_cols = len(col_map)
    mat = [[0] * n_cols for _ in range(len(row_dicts))]
    for ri, rd in enumerate(row_dicts):
        row = mat[ri]
        for u, c in rd.items():
            row[col_map[u]] = c
    # Only run full PID SNF if dims manageable (<= 400); check rank0/rank1 always!
    inv = f2eps_snf(mat, verify=True)
    return {"rows": len(row_dicts), "cols": n_cols, "snf": summarize_snf_compact(inv)}


def run_part2b_eps_spd() -> Dict[str, object]:
    print("\n" + "=" * 92, flush=True)
    print("PART 2B: EXACT eps-SHIFTED PARTIAL DERIVATIVES SPD_{k,l}(eps) PID-SNF!", flush=True)
    print("=" * 92, flush=True)

    res: Dict[str, object] = {}

    # 1. Classic Sketch 24 Law 1A benchmark: HC_4 vs Det_4(off) (12 off-diag vars, k=2, l=1)!
    #    Recall: formal SPD_{2,1} is 320 vs 308, Boolean SPD_{2,1} ties at 248 == 248!
    #    Let's see the EXACT F_2[eps]-SNF interpolating 320/308 (formal) -> eps=0 (sq-free!) -> 248==248 (eps=1)!
    off_pairs = [(i, j) for i in range(4) for j in range(4) if i != j]
    pair_idx = {p: idx for idx, p in enumerate(off_pairs)}
    hc4: REps = {}
    det4_off: REps = {}
    for perm in itertools.permutations(range(4)):
        if any(perm[i] == i for i in range(4)):
            continue
        m = sum(1 << pair_idx[(i, perm[i])] for i in range(4))
        det4_off[m] = det4_off.get(m, 0) ^ 1
        # Check single 4-cycle
        cur, st = 0, 0
        while True:
            cur = perm[cur]
            st += 1
            if cur == 0:
                break
        if st == 4:
            hc4[m] = hc4.get(m, 0) ^ 1

    # Wait: SPD_{2,1} on 12 vars has ~66*13 = 858 rows and ~12+66+220 = 298 cols!
    # Wait: let's check rows/cols of HC_4 & Det_4(off) for SPD_{2,1}:
    # Each 2nd deriv of deg-4 poly has deg 2; shifts of deg <= 1 give deg 2 or 3 (at most C(12,2)+C(12,3) = 66+220=286 cols!).
    # Number of nonzero 2nd derivs of HC_4: 6 cycles * C(4,2) = at most 36 pairs (actually 24 or 30!), * 13 shifts ~ 300 rows!
    # 300 x 286 over F_2[eps] with deg <= 1 entries is super fast! Let's run it!
    for name, poly in [("HC_4", hc4), ("Det_4_off", det4_off)]:
        t0 = time.time()
        sp = spd_eps_snf(poly, 12, k=2, ell=1)
        s = sp["snf"]
        print(f"  SPD_{{2,1}}(eps) {name:16s} ({sp['rows']:3d}x{sp['cols']:3d}, {time.time()-t0:.2f}s): "
              f"rk0={s['rk0']:3d} -> rk(e)={s['rk_e']:3d} -> rk1={s['rk1']:3d} | "
              f"tor_e={s['tor_e']:3d}, tor_1pe={s['tor_1pe']:3d} | a_hist={s['a_hist']}, b_hist={s['b_hist']}", flush=True)
        res[f"SPD21_{name}"] = sp

    # 2. Prism_6: ExistsHC_Maj3_7AND vs ExistsHC_synML_8AND vs Exists2F_synMLOR_11AND vs ExistsPM (k=2, l=1)
    #    Actually for Prism_6 (9 vars), let's test ParityHC vs Parity2F vs ParityPM AND ExistsHC_Maj3_7AND vs ExistsHC_synML_8AND!
    Prism6 = [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)]
    pms6 = enumerate_pms(6, Prism6)
    twofs6, hcs6 = enumerate_2factors(6, Prism6)
    v = [{1 << i: 1} for i in range(9)]
    p0 = reps_mul(v[0], v[3])
    p1 = reps_mul(v[1], v[4])
    p2 = reps_mul(v[2], v[5])
    T0 = reps_mul(p1, v[6])
    T1 = reps_mul(p2, v[7])
    T2 = reps_mul(p0, v[8])
    hc7 = reps_add(T0, reps_mul(reps_add(T0, T1), reps_add(T0, T2)))
    hc8 = reps_add(reps_mul(T0, T1), reps_mul(T2, reps_add(T0, T1)))

    # 3. f_9^{lock} (9 vars): m=3 vs m=4 vs m=5 vs ANF vs raw_prod at SPD_{2,1}!
    r0_m, r1_m, r2_m = 0b000000111, 0b000111000, 0b111000000
    c0_m, c1_m, c2_m = 0b001001001, 0b010010010, 0b100100100
    z0 = reps_mul(reps_lin(r0_m ^ r1_m), reps_lin(r1_m ^ r2_m))
    z1 = reps_mul(reps_lin(c0_m ^ c1_m), reps_lin(c1_m ^ c2_m))
    f9_m3 = reps_mul(reps_add(reps_lin(r1_m), z0), reps_add(reps_lin(c1_m), z1))
    w0 = reps_mul(reps_lin(r0_m), reps_lin(r1_m))
    w1 = reps_mul(reps_lin(r2_m), reps_lin(r0_m ^ r1_m))
    w2 = reps_mul(reps_lin(c0_m ^ c1_m), reps_lin(c1_m ^ c2_m))
    f9_m4 = reps_mul(reps_add(w0, w1), reps_add(reps_lin(c1_m), w2))
    u0 = reps_mul(reps_lin(r0_m), reps_lin(r1_m))
    u1 = reps_mul(reps_lin(r2_m), reps_lin(r0_m ^ r1_m))
    u2 = reps_mul(reps_lin(c0_m), reps_lin(c1_m))
    u3 = reps_mul(reps_lin(c2_m), reps_lin(c0_m ^ c1_m))
    f9_m5 = reps_mul(reps_add(u0, u1), reps_add(u2, u3))
    f9_anf = {m: 1 for m, c in f9_m3.items() if c.bit_count() & 1}

    targets_spd = [
        ("Prism6_ParityPM", {w: 1 for w in pms6}, 9, 1, 1),
        ("Prism6_Parity2F", {w: 1 for w in twofs6}, 9, 2, 1),
        ("Prism6_ParityHC", {w: 1 for w in hcs6}, 9, 2, 1),
        ("Prism6_HC_7AND", hc7, 9, 2, 1),
        ("Prism6_HC_8AND", hc8, 9, 2, 1),
        ("f9_lock_m3", f9_m3, 9, 2, 1),
        ("f9_lock_m4", f9_m4, 9, 2, 1),
        ("f9_lock_m5", f9_m5, 9, 2, 1),
        ("f9_lock_ANF", f9_anf, 9, 2, 1),
    ]
    for name, poly, nv, kk, ll in targets_spd:
        t0 = time.time()
        sp = spd_eps_snf(poly, nv, k=kk, ell=ll)
        s = sp["snf"]
        print(f"  SPD_{{{kk},{ll}}}(eps) {name:16s} ({sp['rows']:3d}x{sp['cols']:3d}, {time.time()-t0:.2f}s): "
              f"rk0={s['rk0']:3d} -> rk(e)={s['rk_e']:3d} -> rk1={s['rk1']:3d} | "
              f"tor_e={s['tor_e']:3d}, tor_1pe={s['tor_1pe']:3d} | a_max={s['a_max']:2d}, b_max={s['b_max']:2d}, phU={s['n_phantom']}",
              flush=True)
        res[f"SPD_{name}"] = sp

    return res


# =============================================================================
# PART 2C & 2D: Random Circuits of Same Gate Count m + Circuit-Size vs Torsion/Rank Caps!
# =============================================================================

def eval_random_circuit_reps(n: int, m: int, max_depth: int, rng: random.Random) -> Tuple[REps, int]:
    """
    Generate a random m-AND XOR+AND circuit of multiplicative depth <= max_depth on n vars,
    and evaluate it exactly in R_eps. Returns (output_REps, actual_depth).
    """
    gates: List[REps] = []
    depths: List[int] = []
    for t in range(m):
        # Choose eligible earlier gates whose depth < max_depth
        elig = [s for s in range(t) if depths[s] < max_depth]
        def rand_wire() -> Tuple[REps, int]:
            lmask = rng.randrange(1 << n)
            c0 = rng.getrandbits(1)
            w = reps_lin(lmask, c0)
            wd = 0
            for s in elig:
                if rng.getrandbits(1):
                    w = reps_add(w, gates[s])
                    if depths[s] > wd:
                        wd = depths[s]
            return w, wd
        u, du = rand_wire()
        v, dv = rand_wire()
        g = reps_mul(u, v)
        gd = max(du, dv) + 1
        gates.append(g)
        depths.append(gd)
    # Output wire: include last gate + random combo of earlier gates + linear form
    out = dict(gates[-1])
    for s in range(m - 1):
        if rng.getrandbits(1):
            out = reps_add(out, gates[s])
    out = reps_add(out, reps_lin(rng.randrange(1 << n), rng.getrandbits(1)))
    return out, max(depths)


def run_part2cd_rand_and_caps() -> Dict[str, object]:
    print("\n" + "=" * 92, flush=True)
    print("PART 2C & 2D: RANDOM m-AND CIRCUITS & EXACT CIRCUIT-SIZE vs (rk_e, tor_e, a_max, sum_deg) CAPS!", flush=True)
    print("=" * 92, flush=True)

    rng = random.Random(3204)
    # 1. Verify Depth-1 Universal Torsion Cap Theorem: sum_deg(d_i) <= 2, tor_e <= 2, tor_1pe <= 2, rk_e <= 2m + 2!
    depth1_checks = []
    for n, m, trials in [(8, 3, 40), (8, 5, 40), (8, 8, 40), (10, 6, 30), (10, 12, 20)]:
        X_v = list(range(n // 2))
        Y_v = list(range(n // 2, n))
        max_rk_e = max_tor_e = max_tor_1pe = max_sdeg = max_amax = max_bmax = 0
        for _ in range(trials):
            poly, dep = eval_random_circuit_reps(n, m, max_depth=1, rng=rng)
            assert dep == 1
            snf = summarize_snf_compact(f2eps_snf(reps_cut_matrix(poly, X_v, Y_v)))
            assert snf["rk_e"] <= 2 * m + 2, f"Depth-1 rk_e cap violated! {snf['rk_e']} > {2*m+2}"
            assert snf["sum_deg"] <= 2, f"Depth-1 sum_deg cap violated! {snf['sum_deg']} > 2"
            assert snf["tor_e"] <= 2 and snf["tor_1pe"] <= 2
            max_rk_e = max(max_rk_e, snf["rk_e"])
            max_tor_e = max(max_tor_e, snf["tor_e"])
            max_tor_1pe = max(max_tor_1pe, snf["tor_1pe"])
            max_sdeg = max(max_sdeg, snf["sum_deg"])
            max_amax = max(max_amax, snf["a_max"])
            max_bmax = max(max_bmax, snf["b_max"])
        row = {
            "n": n, "m": m, "trials": trials,
            "cap_rk": 2 * m + 2, "obs_max_rk_e": max_rk_e,
            "obs_max_tor_e": max_tor_e, "obs_max_tor_1pe": max_tor_1pe,
            "obs_max_a_max": max_amax, "obs_max_b_max": max_bmax,
            "obs_max_sum_deg": max_sdeg,
        }
        depth1_checks.append(row)
        print(f"  [DEPTH-1 CAP PASS] n={n:2d}, m={m:2d} ({trials} rand): "
              f"obs_max rk_e={max_rk_e:2d} (cap {2*m+2:2d}), tor_e={max_tor_e} (cap 2), "
              f"tor_1pe={max_tor_1pe} (cap 2), sum_deg={max_sdeg} (cap 2)!", flush=True)

    # 2. Survey (m, max_depth) landscape on n=8 (4|4 cut, max matrix 16x16) and n=10 (5|5 cut, max 32x32)
    #    Measuring empirical distributions AND adversarial maxima of rk_e, tor_e, tor_1pe, a_max, b_max, sum_deg, deg_eps!
    print(f"\n  {'(n, m, d)':12s} | {'trials':>6s} | {'max_degE':>8s} | {'rk_e (mean/max)':>15s} | "
          f"{'tor_e (m/M)':>11s} | {'tor1e (m/M)':>11s} | {'aMax':>4s} {'bMax':>4s} {'sDeg':>4s} {'phU%':>5s}", flush=True)
    print("  " + "-" * 96, flush=True)
    sweep_rows = []
    configs = [
        (8, 1, 1, 60),
        (8, 2, 1, 60), (8, 2, 2, 80),
        (8, 3, 1, 60), (8, 3, 2, 80), (8, 3, 3, 80),
        (8, 4, 2, 60), (8, 4, 3, 60), (8, 4, 4, 40),
        (10, 3, 2, 50), (10, 3, 3, 50),
        (10, 4, 2, 40), (10, 4, 3, 30),
        (9, 7, 3, 25),   # Matched to Prism_6 ExistsHC (9 vars, 7 ANDs!)
        (9, 10, 3, 20),  # Matched to Prism_6 Exists2F (9 vars, 10 ANDs!)
    ]
    for n, m, md, trials in configs:
        X_v = list(range(n // 2))
        Y_v = list(range(n // 2, n))
        rk_es, tor_es, tor_1s, amaxs, bmaxs, sdegs, deges, ph_hits = [], [], [], [], [], [], [], 0
        for _ in range(trials):
            poly, dep = eval_random_circuit_reps(n, m, max_depth=md, rng=rng)
            de = max((c.bit_length() - 1 for c in poly.values()), default=0)
            assert de <= (1 << dep) - 1, f"deg_eps cap violated: {de} > {(1<<dep)-1}"
            snf = summarize_snf_compact(f2eps_snf(reps_cut_matrix(poly, X_v, Y_v)))
            # Verify universal parity-evaluation cap: rk_e <= 2^{2m} + 2!
            assert snf["rk_e"] <= (1 << min(2 * m, n)) + 2
            rk_es.append(snf["rk_e"])
            tor_es.append(snf["tor_e"])
            tor_1s.append(snf["tor_1pe"])
            amaxs.append(snf["a_max"])
            bmaxs.append(snf["b_max"])
            sdegs.append(snf["sum_deg"])
            deges.append(de)
            if snf["n_phantom"] > 0:
                ph_hits += 1
        entry = {
            "n": n, "m": m, "max_depth": md, "trials": trials,
            "cap_deg_eps": (1 << md) - 1,
            "max_deg_eps": max(deges),
            "rk_e_mean": round(sum(rk_es) / trials, 2), "rk_e_max": max(rk_es),
            "tor_e_mean": round(sum(tor_es) / trials, 2), "tor_e_max": max(tor_es),
            "tor_1pe_mean": round(sum(tor_1s) / trials, 2), "tor_1pe_max": max(tor_1s),
            "a_max_max": max(amaxs), "b_max_max": max(bmaxs),
            "sum_deg_max": max(sdegs),
            "phantom_rate": round(ph_hits / trials, 3),
        }
        sweep_rows.append(entry)
        print(f"  ({n:2d},{m:2d},{md:1d})     | {trials:6d} | {max(deges):3d}/{((1<<md)-1):<4d} | "
              f"{entry['rk_e_mean']:6.2f} / {entry['rk_e_max']:4d}   | "
              f"{entry['tor_e_mean']:4.2f} / {entry['tor_e_max']:4d} | "
              f"{entry['tor_1pe_mean']:4.2f} / {entry['tor_1pe_max']:4d} | "
              f"{entry['a_max_max']:4d} {entry['b_max_max']:4d} {entry['sum_deg_max']:4d} {entry['phantom_rate']*100:4.0f}%",
              flush=True)

    # 3. Sharpness witness for Depth-1 sum_deg == 2 (can a depth-1 circuit actually HIT tor_e=2, a_max=2, or sum_deg=2?!)
    #    Test explicit depth-1 witness: C = x0^2 + y0^2 + x0*y1 + x1*y0?
    #    Matrix on {1, x0, x1} x {1, y0, y1}:
    #      [0, eps, 0; eps, 0, 1; 0, 1, 0] -> det = 0? Wait: on {1, x0} x {1, y0}:
    #      C = x0^2 + y0^2 + x0*y0 = eps*x0 + eps*y0 + x0*y0!
    #      Matrix on {1, x0} x {1, y0}: [[0, eps], [eps, 1]] -> det = eps^2 -> SNF = diag(1, eps^2)!! (a_max = 2, sum_deg = 2!)
    #      AND C2 = (x0+y0)(x0+y0) + (x1+y1)(x1+y1)? No, (x0+y0)^2 = eps*x0 + eps*y0 (rank 2, SNF = diag(eps, eps) -> tor_e = 2, sum_deg = 2!!)!
    #    Check BOTH sharpness witnesses right now!
    c_d1_a2 = reps_add(reps_mul({1 << 0: 1}, {1 << 0: 1}),
                       reps_add(reps_mul({1 << 1: 1}, {1 << 1: 1}),
                                reps_mul({1 << 0: 1}, {1 << 1: 1})))  # x0^2 + y0^2 + x0*y0 (3 ANDs depth 1)
    c_d1_t2 = reps_mul(reps_lin(0b11), reps_lin(0b11))  # (x0 + y0)^2 = eps*x0 + eps*y0 (1 AND depth 1!)
    snf_a2 = summarize_snf_compact(f2eps_snf(reps_cut_matrix(c_d1_a2, [0], [1])))
    snf_t2 = summarize_snf_compact(f2eps_snf(reps_cut_matrix(c_d1_t2, [0], [1])))
    assert snf_a2["non_unit_factors"] == ["e^2"] and snf_a2["a_max"] == 2 and snf_a2["sum_deg"] == 2
    assert snf_t2["non_unit_factors"] == ["e", "e"] and snf_t2["tor_e"] == 2 and snf_t2["sum_deg"] == 2
    print(f"\n  [DEPTH-1 SHARPNESS WITNESSES VERIFIED!]", flush=True)
    print(f"    1-AND (x0+y0)^2 = e*x0 + e*y0       -> SNF = [e, e]   (tor_e = 2, sum_deg = 2 — EXACT CAP!)", flush=True)
    print(f"    3-AND x0^2 + y0^2 + x0*y0           -> SNF = [1, e^2] (a_max = 2, sum_deg = 2 — EXACT CAP!)", flush=True)

    # 4. Also verify a Depth-1 circuit achieving tor_1pe = 2 (sum_deg = 2): (x0+y0)^2 + (x0+y0) = (1+e)*x0 + (1+e)*y0!
    c_d1_b2 = reps_add(c_d1_t2, reps_lin(0b11))
    snf_b2 = summarize_snf_compact(f2eps_snf(reps_cut_matrix(c_d1_b2, [0], [1])))
    assert snf_b2["non_unit_factors"] == ["(1+e)", "(1+e)"] and snf_b2["tor_1pe"] == 2
    print(f"    1-AND (x0+y0)^2+(x0+y0) = (1+e)(x+y)-> SNF = [1+e, 1+e] (tor_1pe = 2, sum_deg = 2 — EXACT CAP!)", flush=True)

    # 5. Check Depth-2 sharp rank test: for m=2, d=2, what is the true max rk_e on n=12?
    #    Try adversarial construction: g1 = (x0+y0)(x1+y1) [rk=4], g2 = (g1 + x2+y2)(g1 + x3+y3) or (g1+x2+y2)(x3+y3)!
    #    Let's test BOTH random hill-climb on n=10 (5|5) and explicit formulas for m=2, d=2!
    g1 = reps_mul(reps_lin((1 << 0) | (1 << 5)), reps_lin((1 << 1) | (1 << 6)))
    g2_a = reps_mul(reps_add(g1, reps_lin((1 << 2) | (1 << 7))), reps_lin((1 << 3) | (1 << 8)))
    g2_b = reps_mul(reps_add(g1, reps_lin((1 << 2) | (1 << 7))), reps_add(g1, reps_lin((1 << 3) | (1 << 8))))
    snf_g2a = summarize_snf_compact(f2eps_snf(reps_cut_matrix(g2_a, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9])))
    snf_g2b = summarize_snf_compact(f2eps_snf(reps_cut_matrix(g2_b, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9])))
    print(f"    m=2, d=2 explicit (g1+L2)*L3        -> rk_e = {snf_g2a['rk_e']} (rk0={snf_g2a['rk0']}, rk1={snf_g2a['rk1']})", flush=True)
    print(f"    m=2, d=2 explicit (g1+L2)*(g1+L3)   -> rk_e = {snf_g2b['rk_e']} (rk0={snf_g2b['rk0']}, rk1={snf_g2b['rk1']}, non_unit={snf_g2b['non_unit_factors']})", flush=True)

    return {
        "depth1_cap_verification": depth1_checks,
        "depth1_sharpness_witnesses": {
            "tor_e_2": snf_t2,
            "a_max_2": snf_a2,
            "tor_1pe_2": snf_b2,
        },
        "m2_d2_explicit": {"g2_a": snf_g2a, "g2_b": snf_g2b},
        "random_circuit_sweep": sweep_rows,
    }


def main() -> None:
    t0 = time.time()
    print("=" * 92, flush=True)
    print("WAVE 32D / SKETCH 37 — EXPERIMENT 2: F_2[eps]-SNF TORSION, TRIPLE LOOPHOLE, SPD & CAPS", flush=True)
    print("=" * 92, flush=True)
    res = {
        "part2a_triple_loophole_ie": run_part2a_triple_loophole_ie(),
        "part2b_eps_spd": run_part2b_eps_spd(),
        "part2cd_rand_and_caps": run_part2cd_rand_and_caps(),
        "elapsed_sec": round(time.time() - t0, 3),
    }
    out_path = "/content/exp2_results.json"
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(res, f, indent=2)
    print(f"\n[DONE] Exp 2 completed in {res['elapsed_sec']:.2f}s -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
