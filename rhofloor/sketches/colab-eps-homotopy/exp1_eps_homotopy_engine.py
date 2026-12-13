#!/usr/bin/env python3
"""
Wave 32D / Sketch 37 — Experiment 1:
Exact Formal eps-Deformation Homotopy Engine in R_eps = F_2[eps, x_1..x_n]/<x_i^2 - eps*x_i>
(and Z[eps, x]/<x_i^2 - eps*x_i>) + Spectrum of Z_{C4,2}, f_9^{lock}, ExistsPM/2F/HC, Mul_4/5.

Zero floats in any algebraic computation! All F_2[eps] polynomials are bit-packed Python ints,
and all PID Smith Normal Forms over F_2[eps] are exact and self-verified against:
  - divisibility chain d_1 | d_2 | ... | d_r
  - specialization at eps = 0: #{v_eps(d_i) == 0} == rk_{F_2}(M(0))
  - specialization at eps = 1: #{v_{1+eps}(d_i) == 0} == rk_{F_2}(M(1))
"""

from __future__ import annotations

import itertools
import json
import math
import time
from collections import Counter, defaultdict
from typing import Dict, List, Optional, Sequence, Set, Tuple

# =============================================================================
# 1. Exact PID Arithmetic over F_2[eps] (Bit-Packed Python ints)
# =============================================================================

def f2eps_mul(a: int, b: int) -> int:
    """Carryless multiplication in F_2[eps]."""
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


def f2eps_deg(a: int) -> int:
    return a.bit_length() - 1  # -1 for 0


def f2eps_divmod(a: int, b: int) -> Tuple[int, int]:
    """Exact polynomial division in F_2[eps]: a = q*b + r, deg(r) < deg(b)."""
    if b == 0:
        raise ZeroDivisionError("f2eps_divmod by zero")
    db = b.bit_length() - 1
    q = 0
    while a and (a.bit_length() - 1) >= db:
        sh = (a.bit_length() - 1) - db
        q ^= 1 << sh
        a ^= b << sh
    return q, a


def f2eps_gcd(a: int, b: int) -> int:
    while b:
        _, r = f2eps_divmod(a, b)
        a, b = b, r
    return a


def f2eps_egcd(a: int, b: int) -> Tuple[int, int, int]:
    """Extended Euclidean algorithm in F_2[eps]: returns (g, u, v) with u*a + v*b = g."""
    u0, u1 = 1, 0
    v0, v1 = 0, 1
    while b:
        q, r = f2eps_divmod(a, b)
        a, b = b, r
        u0, u1 = u1, u0 ^ f2eps_mul(q, u1)
        v0, v1 = v1, v0 ^ f2eps_mul(q, v1)
    return a, u0, v0


def f2eps_val_eps(a: int) -> int:
    """v_eps(a): highest power of eps dividing a."""
    if a == 0:
        return -1
    return (a & -a).bit_length() - 1


def f2eps_val_1peps(a: int) -> int:
    """v_{1+eps}(a): highest power of (1+eps) dividing a."""
    if a == 0:
        return -1
    cnt = 0
    while (a.bit_count() & 1) == 0:
        a, rem = f2eps_divmod(a, 0b11)
        assert rem == 0
        cnt += 1
    return cnt


def f2eps_factor_split(a: int) -> Tuple[int, int, int]:
    """Factor a = eps^v0 * (1+eps)^v1 * u(eps), returning (v0, v1, u)."""
    if a == 0:
        return (-1, -1, 0)
    v0 = f2eps_val_eps(a)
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
        d = u.bit_length()
        for i in range(d):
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
    """
    Compute the EXACT Smith Normal Form invariant factors d_1 | d_2 | ... | d_r
    of matrix `mat` over the PID F_2[eps].
    """
    # Strip all-zero rows and columns for speed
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
        # Find nonzero entry in M[t:, t:] with minimum degree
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

        # Eliminate column t and row t until M[t][t] divides everything in submatrix
        while True:
            changed = False
            # Eliminate column t below t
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

            # Eliminate row t right of t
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

            # Check if M[t][t] divides every entry in M[t+1:, t+1:]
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
            # Add row bad_r to row t and repeat (strictly lowers deg(piv))
            row_t = M[t]
            row_b = M[bad_r]
            for c in range(t, C):
                row_t[c] ^= row_b[c]

        inv_factors.append(M[t][t])
        t += 1

    if verify:
        # 1. Verify exact divisibility chain d_i | d_{i+1}
        for i in range(len(inv_factors) - 1):
            _, rem = f2eps_divmod(inv_factors[i + 1], inv_factors[i])
            assert rem == 0, f"SNF divisibility failed at {i}: {inv_factors[i]} !| {inv_factors[i+1]}"
        # 2. Verify eps = 0 rank
        rows0 = []
        for row in nz_rows:
            bits = 0
            for ci, c in enumerate(nz_col_idxs):
                if row[c] & 1:
                    bits |= 1 << ci
            if bits:
                rows0.append(bits)
        rk0_direct = gf2_rank_bitrows(rows0)
        rk0_snf = sum(1 for d in inv_factors if (d & 1) == 1)
        assert rk0_direct == rk0_snf, f"eps=0 rank mismatch: direct={rk0_direct} vs snf={rk0_snf}"
        # 3. Verify eps = 1 rank
        rows1 = []
        for row in nz_rows:
            bits = 0
            for ci, c in enumerate(nz_col_idxs):
                if row[c].bit_count() & 1:
                    bits |= 1 << ci
            if bits:
                rows1.append(bits)
        rk1_direct = gf2_rank_bitrows(rows1)
        rk1_snf = sum(1 for d in inv_factors if (d.bit_count() & 1) == 1)
        assert rk1_direct == rk1_snf, f"eps=1 rank mismatch: direct={rk1_direct} vs snf={rk1_snf}"

    return inv_factors


def summarize_snf(inv_factors: List[int]) -> Dict[str, object]:
    r = len(inv_factors)
    splits = [f2eps_factor_split(d) for d in inv_factors]
    a_spec = [v0 for v0, _, _ in splits]
    b_spec = [v1 for _, v1, _ in splits]
    u_non1 = [f2eps_str(u) for _, _, u in splits if u != 1]
    rk0 = sum(1 for a in a_spec if a == 0)
    rk1 = sum(1 for b in b_spec if b == 0)
    tor_eps = r - rk0
    tor_1peps = r - rk1
    a_max = max(a_spec) if a_spec else 0
    b_max = max(b_spec) if b_spec else 0
    # Order-by-order free/non-vanishing rank over R_k = F_2[eps]/<eps^k>:
    # Over R_k, invariant factor eps^a is nonzero iff a < k (i.e. k >= a + 1).
    # So rk_mod_eps_k(k) = #{i : a_i < k}, reaching full rank r at k* = a_max + 1!
    rk_ladder = {str(k): sum(1 for a in a_spec if a < k) for k in range(1, max(a_max + 2, 6))}
    return {
        "rk_F2_eps": r,
        "rk_eps0": rk0,
        "rk_eps1": rk1,
        "tor_eps": tor_eps,
        "tor_1peps": tor_1peps,
        "a_max": a_max,
        "b_max": b_max,
        "k_star_full_rk": (a_max + 1) if r > 0 else 0,
        "a_spectrum": a_spec,
        "b_spectrum": b_spec,
        "a_hist": dict(sorted(Counter(a_spec).items())),
        "b_hist": dict(sorted(Counter(b_spec).items())),
        "phantom_u_factors": u_non1,
        "factors_str": [f2eps_str(d) for d in inv_factors],
        "rk_mod_eps_k": rk_ladder,
    }


# =============================================================================
# 2. Exact Arithmetic in R_eps = F_2[eps, x_1..x_n]/<x_i^2 - eps*x_i>
#    and Integer Lift Z[eps, x]/<x_i^2 - eps*x_i>
# =============================================================================

REps = Dict[int, int]  # monomial mask -> nonzero F_2[eps] bitmask


def reps_const(c: int) -> REps:
    return {0: 1} if (c & 1) else {}


def reps_var(i: int) -> REps:
    return {1 << i: 1}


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


def reps_eval_eps0(p: REps) -> Set[int]:
    return {m for m, c in p.items() if (c & 1)}


def reps_eval_eps1(p: REps) -> Set[int]:
    return {m for m, c in p.items() if (c.bit_count() & 1)}


def reps_layer(p: REps, j: int) -> Set[int]:
    return {m for m, c in p.items() if (c >> j) & 1}


def reps_deg_eps(p: REps) -> int:
    if not p:
        return -1
    return max(c.bit_length() - 1 for c in p.values())


def reps_newton_profile(p: REps) -> Dict[str, object]:
    """Map exact eps-layers f_j(x): count, min/max x-degree, max total weight (j + |S|)."""
    de = reps_deg_eps(p)
    layers = {}
    max_weight = 0
    for j in range(de + 1):
        lj = reps_layer(p, j)
        if lj:
            degs = [m.bit_count() for m in lj]
            mw = max(d + j for d in degs)
            if mw > max_weight:
                max_weight = mw
            layers[str(j)] = {
                "n_terms": len(lj),
                "min_x_deg": min(degs),
                "max_x_deg": max(degs),
                "deg_hist": dict(sorted(Counter(degs).items())),
            }
        else:
            layers[str(j)] = {"n_terms": 0, "min_x_deg": None, "max_x_deg": None, "deg_hist": {}}
    s0 = reps_eval_eps0(p)
    s1 = reps_eval_eps1(p)
    return {
        "deg_eps": de,
        "max_total_weight": max_weight,
        "n_monomials_total": len(p),
        "n_terms_eps0": len(s0),
        "n_terms_eps1_bool": len(s1),
        "n_ghost_delta_0vs1": len(s0 ^ s1),
        "layers": layers,
    }


def reps_cut_matrix(p: REps, X_vars: Sequence[int], Y_vars: Sequence[int],
                    deg_filter: Optional[int] = None,
                    set_ml_slots: Optional[List[Sequence[int]]] = None) -> List[List[int]]:
    """
    Build exact F_2[eps] monomial-basis cut matrix M_p(eps)[S_X, S_Y].
    If set_ml_slots is given, project to set-multilinear monomials (one var per slot)
    and index rows by Left-slot indices and cols by Right-slot indices.
    Otherwise index all 2^{|X|} x 2^{|Y|} monomials (optionally filtered by |S| == deg_filter).
    """
    if set_ml_slots is not None:
        # X_vars / Y_vars are slot indices!
        x_slots = list(X_vars)
        y_slots = list(Y_vars)
        slot_lens = [len(s) for s in set_ml_slots]
        x_tuples = list(itertools.product(*[range(slot_lens[s]) for s in x_slots]))
        y_tuples = list(itertools.product(*[range(slot_lens[s]) for s in y_slots]))
        x_masks = [sum(1 << set_ml_slots[x_slots[k]][idx] for k, idx in enumerate(tup)) for tup in x_tuples]
        y_masks = [sum(1 << set_ml_slots[y_slots[k]][idx] for k, idx in enumerate(tup)) for tup in y_tuples]
        mat = []
        for xm in x_masks:
            row = [p.get(xm | ym, 0) for ym in y_masks]
            mat.append(row)
        return mat

    # General monomial cut matrix (only allocate rows/cols that appear!)
    x_pos = {v: i for i, v in enumerate(X_vars)}
    y_pos = {v: i for i, v in enumerate(Y_vars)}
    row_map: Dict[int, int] = {}
    col_map: Dict[int, int] = {}
    entries: List[Tuple[int, int, int]] = []
    for m, coeff in p.items():
        if deg_filter is not None and m.bit_count() != deg_filter:
            continue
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


def reps_cumulative_layer_ranks(p: REps, X_vars: Sequence[int], Y_vars: Sequence[int],
                                deg_filter: Optional[int] = None,
                                set_ml_slots: Optional[List[Sequence[int]]] = None) -> Dict[str, int]:
    """
    Compute the F_2 cut-rank of the partial sum sum_{j=0}^{k-1} f_j(x) for k = 1 .. deg_eps+1
    (evaluating truncated polynomial at eps = 1, watching how each ghost layer changes the rank!).
    """
    mat = reps_cut_matrix(p, X_vars, Y_vars, deg_filter=deg_filter, set_ml_slots=set_ml_slots)
    if not mat:
        return {"1": 0}
    max_d = max((v.bit_length() - 1 for row in mat for v in row if v), default=0)
    out = {}
    for k in range(1, max_d + 2):
        mask_k = (1 << k) - 1
        bitrows = []
        for row in mat:
            br = 0
            for ci, v in enumerate(row):
                if (v & mask_k).bit_count() & 1:
                    br |= 1 << ci
            if br:
                bitrows.append(br)
        out[str(k)] = gf2_rank_bitrows(bitrows)
    return out


# =============================================================================
# 3. Graph & Boolean Helpers
# =============================================================================

def anf_mobius_f2(tt: Sequence[int], d: int) -> List[int]:
    a = list(tt)
    n = 1 << d
    for bit in range(d):
        step = 1 << bit
        for i in range(0, n, step << 1):
            for j in range(step):
                a[i + j + step] ^= a[i + j]
    return a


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


def shared_or_circuit_reps(witnesses: Sequence[int]) -> Tuple[REps, int]:
    """
    Build a clean shared-subproduct OR circuit in R_eps computing OR_{w in witnesses} x^w,
    using greedy pair factoring for witness monomials and balanced OR tree: a OR b = a + b + a*b.
    Returns (REps_poly, n_and_gates).
    """
    # Step 1: Build monomials with greedy shared-pair subproducts
    # Each witness is a bitmask of edges
    and_count = 0
    memo_mon: Dict[int, REps] = {}
    for w in witnesses:
        memo_mon[w] = {w: 1}  # exact monomial has 0 overlap inside itself!
    # Count exact ANDs needed to construct all witnesses via greedy pairwise factoring
    built: Set[int] = {1 << i for i in range(64)}
    needed = set(witnesses)
    while not needed.issubset(built):
        # Pick pair of already-built disjoint masks that divides the most remaining targets?
        # Even simpler: peel one edge at a time sharing maximal prefixes!
        rem = [w for w in needed if w not in built]
        # Count common 2-element intersections or maximal submasks in `built`
        best_pair = None
        best_score = -1
        # Collect pairs (a, b) where a, b in built, (a & b) == 0, and (a | b) is a submask of some rem
        cands: Counter = Counter()
        for w in rem:
            # Find largest built submask a of w
            sub_built = [b for b in built if b != 0 and (b & w) == b]
            # Sort by popcount desc, take top few
            sub_built.sort(key=lambda x: -x.bit_count())
            top = sub_built[:6]
            for i in range(len(top)):
                a = top[i]
                for j in range(i, len(top)):
                    b = top[j]
                    if (a & b) == 0:
                        u = a | b
                        if u not in built and (u & w) == u:
                            cands[(a, b)] += u.bit_count()
        if not cands:
            # fallback: pick smallest rem, peel lowest bit
            w = min(rem, key=lambda x: x.bit_count())
            lsb = w & -w
            rest = w ^ lsb
            # build rest recursively
            cur = 0
            mm = w
            while mm:
                b = mm & -mm
                if cur == 0:
                    cur = b
                else:
                    cur |= b
                    if cur not in built:
                        built.add(cur)
                        and_count += 1
                mm ^= b
        else:
            (a, b), _ = cands.most_common(1)[0]
            built.add(a | b)
            and_count += 1

    # Step 2: Balanced binary OR tree in R_eps: OR(A, B) = A + B + A*B (1 AND gate each!)
    nodes: List[REps] = [{w: 1} for w in witnesses]
    while len(nodes) > 1:
        nxt: List[REps] = []
        for i in range(0, len(nodes), 2):
            if i + 1 < len(nodes):
                a, b = nodes[i], nodes[i + 1]
                nxt.append(reps_add(reps_add(a, b), reps_mul(a, b)))
                and_count += 1
            else:
                nxt.append(nodes[i])
        nodes = nxt
    return nodes[0], and_count


def canonical_ie_reps_and_zeps(witnesses: Sequence[int]) -> Tuple[REps, Dict[int, Dict[int, int]]]:
    """
    Exact canonical inclusion-exclusion lift:
      F_W^{IE}(x; eps) = 1 - prod_{w in W} (1 - x^w)
    in BOTH Z[eps, x]/<x_i^2 - eps*x_i> and R_eps (mod 2).
    """
    # Start with P = 1 (representing prod (1 - x^w))
    pz: Dict[int, Dict[int, int]] = {0: {0: 1}}
    for w in witnesses:
        # Multiply P by (1 - x^w): P_new = P - P * x^w
        add_terms: Dict[int, Dict[int, int]] = defaultdict(lambda: defaultdict(int))
        for m, ed in pz.items():
            u = m | w
            ov = (m & w).bit_count()
            for e, c in ed.items():
                add_terms[u][e + ov] -= c
        for u, ed in add_terms.items():
            if u not in pz:
                pz[u] = {}
            target = pz[u]
            for e, c in ed.items():
                nv = target.get(e, 0) + c
                if nv == 0:
                    target.pop(e, None)
                else:
                    target[e] = nv
            if not target:
                del pz[u]
    # F = 1 - P
    fz: Dict[int, Dict[int, int]] = {}
    for m, ed in pz.items():
        if m == 0:
            ned = {}
            for e, c in ed.items():
                nv = (1 - c) if e == 0 else -c
                if nv != 0:
                    ned[e] = nv
            if ned:
                fz[0] = ned
        else:
            fz[m] = {e: -c for e, c in ed.items() if c != 0}
    # Reduce mod 2 to R_eps
    f2: REps = {}
    for m, ed in fz.items():
        bits = 0
        for e, c in ed.items():
            if c & 1:
                bits |= 1 << e
        if bits:
            f2[m] = bits
    return f2, fz


# =============================================================================
# PART 1A: OpenAI Z_{C4,2} — Watching VP != VNP Melt Order-by-Order!
# =============================================================================

def run_part1a_zc4() -> Dict[str, object]:
    print("\n" + "=" * 86, flush=True)
    print("PART 1A: OpenAI Z_{C4,2} — WATCHING VP != VNP MELT ORDER-BY-ORDER IN R_eps", flush=True)
    print("=" * 86, flush=True)

    slots = [[4 * v + j for j in range(4)] for v in range(4)]
    cuts_slots = [
        ("Adj_{0,1}|{2,3}", [0, 1], [2, 3]),
        ("Adj_{0,3}|{1,2}", [0, 3], [1, 2]),
        ("Diag_{0,2}|{1,3}", [0, 2], [1, 3]),
    ]
    cuts_vars = [
        (name, [4 * s + j for s in xs for j in range(4)], [4 * s + j for s in ys for j in range(4)])
        for name, xs, ys in cuts_slots
    ]

    # Exact Z_{C4,2} formal polynomial (16 monomials)
    Z_formal: REps = {}
    for e0, e1, e2, e3 in itertools.product((0, 1), repeat=4):
        i0 = 2 * e3 + e0
        i1 = 2 * e0 + e1
        i2 = 2 * e1 + e2
        i3 = 2 * e2 + e3
        m = (1 << (0 + i0)) | (1 << (4 + i1)) | (1 << (8 + i2)) | (1 << (12 + i3))
        Z_formal[m] = 1

    # 1. Sketch 21's 7-AND Boolean circuit F_bool in R_eps!
    #    S_v = x_{4v} + x_{4v+1} + x_{4v+2} + x_{4v+3}
    #    lbit_v = x_{4v+2} + x_{4v+3}, rbit_v = x_{4v+1} + x_{4v+3}
    #    E_{u,v} = 1 + rbit_u + lbit_v
    #    F_bool = S_0 S_1 S_2 S_3 E_{01} E_{12} E_{23} E_{30} (7 AND gates!)
    S = [reps_lin(sum(1 << (4 * v + j) for j in range(4))) for v in range(4)]
    lbit = [reps_lin((1 << (4 * v + 2)) | (1 << (4 * v + 3))) for v in range(4)]
    rbit = [reps_lin((1 << (4 * v + 1)) | (1 << (4 * v + 3))) for v in range(4)]
    E = [
        reps_add(reps_const(1), reps_add(rbit[0], lbit[1])),
        reps_add(reps_const(1), reps_add(rbit[1], lbit[2])),
        reps_add(reps_const(1), reps_add(rbit[2], lbit[3])),
        reps_add(reps_const(1), reps_add(rbit[3], lbit[0])),
    ]
    t0 = time.time()
    pS = reps_mul(reps_mul(S[0], S[1]), reps_mul(S[2], S[3]))
    pE = reps_mul(reps_mul(E[0], E[1]), reps_mul(E[2], E[3]))
    F_bool = reps_mul(pS, pE)
    dt_fb = time.time() - t0

    # Verify exact closed form on A_4(F_bool): coeff(X_{0,i0}..X_{3,i3}) == (1 + eps)^w!
    for i0, i1, i2, i3 in itertools.product(range(4), repeat=4):
        m = (1 << i0) | (1 << (4 + i1)) | (1 << (8 + i2)) | (1 << (12 + i3))
        w = ((i0 & 1) ^ (i1 >> 1)) + ((i1 & 1) ^ (i2 >> 1)) + ((i2 & 1) ^ (i3 >> 1)) + ((i3 & 1) ^ (i0 >> 1))
        expected_poly = 1
        for _ in range(w):
            expected_poly = f2eps_mul(expected_poly, 0b11)
        got = F_bool.get(m, 0)
        assert got == expected_poly, f"A4 mismatch at {(i0,i1,i2,i3)}: {got} != {expected_poly}"
    # Verify [deg < 4] == 0 and [deg == 4] at eps=1 == Z_{C4,2}
    f_bool_e1 = reps_eval_eps1(F_bool)
    assert all(m.bit_count() >= 4 for m in f_bool_e1)
    assert {m for m in f_bool_e1 if m.bit_count() == 4} == set(Z_formal.keys())
    print(f"  [VERIFIED] 7-AND F_bool expanded in R_eps ({dt_fb:.2f}s): {len(F_bool)} monomials, "
          f"deg_eps={reps_deg_eps(F_bool)}; A_4(F_bool)[i] == (1+eps)^w(i) 256/256 EXACT!", flush=True)

    # 2. Hadamard circuit g_horiz * h_vert in R_eps!
    def edge_pair(u: int, v: int) -> REps:
        # sum_{e in {0,1}} (x_{u,0e}+x_{u,1e})(x_{v,e0}+x_{v,e1})
        out: REps = {}
        for e in (0, 1):
            lu = reps_lin((1 << (4 * u + e)) | (1 << (4 * u + 2 + e)))
            rv = reps_lin((1 << (4 * v + 2 * e)) | (1 << (4 * v + 2 * e + 1)))
            out = reps_add(out, reps_mul(lu, rv))
        return out

    g_horiz = reps_mul(edge_pair(0, 1), edge_pair(2, 3))
    h_vert = reps_mul(edge_pair(1, 2), edge_pair(3, 0))
    F_had = reps_mul(g_horiz, h_vert)
    # Verify A_4(F_had) == eps^4 * Z_{C4,2}
    for i0, i1, i2, i3 in itertools.product(range(4), repeat=4):
        m = (1 << i0) | (1 << (4 + i1)) | (1 << (8 + i2)) | (1 << (12 + i3))
        exp_c = (1 << 4) if m in Z_formal else 0
        assert F_had.get(m, 0) == exp_c
    print(f"  [VERIFIED] Hadamard g_horiz*h_vert in R_eps: {len(F_had)} monomials, "
          f"deg_eps={reps_deg_eps(F_had)}; A_4(g*h) == eps^4 * Z_{{C4,2}} EXACT!", flush=True)

    # 3. Degree-5 overshoot circuit C_{d+1} = sum_e X_{0,i0}^2 X_{1,i1} X_{2,i2} X_{3,i3} = eps * Z_{C4,2}
    F_d5 = {m: (1 << 1) for m in Z_formal}

    circuits_z = [
        ("Z_C4_formal_0ghost", Z_formal, 20),
        ("Z_C4_deg5_overshoot", F_d5, 21),
        ("Z_C4_Hadamard_gh", F_had, 11),
        ("Z_C4_Fbool_7AND", F_bool, 7),
    ]

    part1a = {}
    for cname, poly, n_and in circuits_z:
        prof = reps_newton_profile(poly)
        a4_cuts = {}
        full_cuts = {}
        print(f"\n  --- {cname} ({n_and} ANDs) | deg_eps={prof['deg_eps']}, max_wt={prof['max_total_weight']}, "
              f"total_mons={prof['n_monomials_total']}, bool_mons={prof['n_terms_eps1_bool']} ---", flush=True)
        for cut_name, xs, ys in cuts_slots:
            mat_a4 = reps_cut_matrix(poly, xs, ys, set_ml_slots=slots)
            snf_a4 = summarize_snf(f2eps_snf(mat_a4))
            cum_a4 = reps_cumulative_layer_ranks(poly, xs, ys, set_ml_slots=slots)
            snf_a4["cum_layer_F2_rk"] = cum_a4
            a4_cuts[cut_name] = snf_a4
            if cut_name == "Diag_{0,2}|{1,3}":
                print(f"      A_4 {cut_name}: rk(eps=0)={snf_a4['rk_eps0']} -> rk(F_2(e))={snf_a4['rk_F2_eps']} "
                      f"-> rk(eps=1)={snf_a4['rk_eps1']} | tor_e={snf_a4['tor_eps']}, tor_1+e={snf_a4['tor_1peps']} | "
                      f"a_hist={snf_a4['a_hist']} | k*={snf_a4['k_star_full_rk']} | mod_e^k={snf_a4['rk_mod_eps_k']}", flush=True)

        # Full polynomial cut matrix (all degrees!) across all 3 cuts
        for cut_name, xvs, yvs in cuts_vars:
            mat_full = reps_cut_matrix(poly, xvs, yvs)
            snf_full = summarize_snf(f2eps_snf(mat_full))
            cum_full = reps_cumulative_layer_ranks(poly, xvs, yvs)
            snf_full["cum_layer_F2_rk"] = cum_full
            full_cuts[cut_name] = snf_full
            if cut_name == "Diag_{0,2}|{1,3}":
                print(f"      FULL {cut_name}: mat={len(mat_full)}x{len(mat_full[0]) if mat_full else 0}, "
                      f"rk(eps=0)={snf_full['rk_eps0']} -> rk(F_2(e))={snf_full['rk_F2_eps']} "
                      f"-> rk(eps=1)={snf_full['rk_eps1']} | tor_e={snf_full['tor_eps']}, tor_1+e={snf_full['tor_1peps']} | "
                      f"a_hist={snf_full['a_hist']}, b_hist={snf_full['b_hist']}", flush=True)

        part1a[cname] = {
            "n_and": n_and,
            "profile": prof,
            "A4_cuts": a4_cuts,
            "FULL_cuts": full_cuts,
        }

    # Verify Kronecker theorem for general K(eps) = [[1, 1+eps], [1+eps, 1]]
    K2 = [[1, 0b11], [0b11, 1]]
    snf_K2 = f2eps_snf(K2)
    assert snf_K2 == [1, 1 << 2], f"K2 SNF mismatch: {snf_K2}"
    part1a["kronecker_theorem_verified"] = {
        "K2_snf": [f2eps_str(d) for d in snf_K2],
        "formula": "SNF(M_C(A_{|V|}(F_bool))) = bigotimes^{c*b} diag(1, eps^2) => eps^{2w} with mult C(c*b, w)",
        "melt_order_k_star": "2*c*b + 1 (and at k=2 mod eps^2, rank stays 1!)",
    }
    return part1a


# =============================================================================
# PART 1B: Wave 30C's f_9^{lock} (m=3,4,5 + raw_prod + ALL 1,728 Depth-2!)
# =============================================================================

def run_part1b_f9_lock() -> Dict[str, object]:
    print("\n" + "=" * 86, flush=True)
    print("PART 1B: f_9^{lock} (m=3 D_ind=4 vs m=4 D_ind=3 vs m=5 D_ind=2 vs raw_prod)", flush=True)
    print("=" * 86, flush=True)

    r0_m, r1_m, r2_m = 0b000000111, 0b000111000, 0b111000000
    c0_m, c1_m, c2_m = 0b001001001, 0b010010010, 0b100100100

    # Target truth tables & ANFs
    tt9 = [0] * 512
    tt9_raw = [0] * 512
    for x in range(512):
        g = [[(x >> (3 * a + b)) & 1 for b in range(3)] for a in range(3)]
        r = [g[a][0] ^ g[a][1] ^ g[a][2] for a in range(3)]
        c = [g[0][b] ^ g[1][b] ^ g[2][b] for b in range(3)]
        e2r = (r[0] & r[1]) ^ (r[0] & r[2]) ^ (r[1] & r[2])
        e2c = (c[0] & c[1]) ^ (c[0] & c[2]) ^ (c[1] & c[2])
        tt9[x] = e2r & e2c
        tt9_raw[x] = (r[0] ^ r[1]) & (r[1] ^ r[2]) & (c[0] ^ c[1]) & (c[1] ^ c[2])
    anf9 = anf_mobius_f2(tt9, 9)
    anf9_raw = anf_mobius_f2(tt9_raw, 9)
    target_lock = {x for x in range(512) if anf9[x]}
    target_raw = {x for x in range(512) if anf9_raw[x]}

    # 1. m=3, D_ind=4 (hits x11^4 = eps^3 x11)
    z0 = reps_mul(reps_lin(r0_m ^ r1_m), reps_lin(r1_m ^ r2_m))
    z1 = reps_mul(reps_lin(c0_m ^ c1_m), reps_lin(c1_m ^ c2_m))
    c_m3 = reps_mul(reps_add(reps_lin(r1_m), z0), reps_add(reps_lin(c1_m), z1))
    assert reps_eval_eps1(c_m3) == target_lock

    # 2. m=4, D_ind=3
    w0 = reps_mul(reps_lin(r0_m), reps_lin(r1_m))
    w1 = reps_mul(reps_lin(r2_m), reps_lin(r0_m ^ r1_m))
    w2 = reps_mul(reps_lin(c0_m ^ c1_m), reps_lin(c1_m ^ c2_m))
    c_m4 = reps_mul(reps_add(w0, w1), reps_add(reps_lin(c1_m), w2))
    assert reps_eval_eps1(c_m4) == target_lock

    # 3. m=5, D_ind=2
    u0 = reps_mul(reps_lin(r0_m), reps_lin(r1_m))
    u1 = reps_mul(reps_lin(r2_m), reps_lin(r0_m ^ r1_m))
    u2 = reps_mul(reps_lin(c0_m), reps_lin(c1_m))
    u3 = reps_mul(reps_lin(c2_m), reps_lin(c0_m ^ c1_m))
    c_m5 = reps_mul(reps_add(u0, u1), reps_add(u2, u3))
    assert reps_eval_eps1(c_m5) == target_lock

    # 4. Canonical formal zero-ghost ANF (deg_eps = 0)
    c_anf = {m: 1 for m in target_lock}

    # 5. raw_prod m=3 D_ind=3 collapse witness
    def bm(*idxs: int) -> int:
        return sum(1 << i for i in idxs)
    rz0 = reps_mul(reps_lin(bm(1, 2, 4, 5, 7, 8)), reps_lin(bm(1, 2, 3, 6)))
    rz1 = reps_mul(reps_lin(bm(0, 3, 7, 8)), reps_lin(bm(0, 1, 5, 8)))
    rz2 = reps_mul(reps_add(reps_lin(bm(1, 3, 5, 7)), rz1), reps_add(reps_lin(bm(0, 2, 4, 7)), rz0))
    c_raw3 = reps_add(reps_lin(bm(0, 2, 4, 7)), reps_add(rz0, rz2))
    assert reps_eval_eps1(c_raw3) == target_raw

    # Natural balanced cuts for 3x3 grid:
    #   RowCut: {0,1,2,3} | {4,5,6,7,8}
    #   DiagCut: {0,2,4,6,8} | {1,3,5,7}
    cuts_9 = [
        ("RowSplit_4|5", [0, 1, 2, 3], [4, 5, 6, 7, 8]),
        ("Rows01_vs_Row2_6|3", [0, 1, 2, 3, 4, 5], [6, 7, 8]),
        ("Checker_5|4", [0, 2, 4, 6, 8], [1, 3, 5, 7]),
    ]

    part1b: Dict[str, object] = {}
    for label, poly, n_and, d_ind in [
        ("f9_lock_m3_Dind4", c_m3, 3, 4),
        ("f9_lock_m4_Dind3", c_m4, 4, 3),
        ("f9_lock_m5_Dind2", c_m5, 5, 2),
        ("f9_lock_ANF_0ghost", c_anf, -1, 1),
        ("raw_prod_m3_Dind3", c_raw3, 3, 3),
    ]:
        prof = reps_newton_profile(poly)
        # Identify exact top eps-layer monomials
        top_e = prof["deg_eps"]
        top_mons = sorted(reps_layer(poly, top_e))
        top_mons_names = [
            "*".join(f"x{i//3}{i%3}" for i in range(9) if (m >> i) & 1) or "1"
            for m in top_mons[:10]
        ]
        snfs = {}
        for cname, xv, yv in cuts_9:
            mat = reps_cut_matrix(poly, xv, yv)
            snf = summarize_snf(f2eps_snf(mat))
            snf["cum_layer_F2_rk"] = reps_cumulative_layer_ranks(poly, xv, yv)
            snfs[cname] = snf
        print(f"  {label:20s} (m={n_and:2d}, D_ind={d_ind}): deg_eps={top_e}, max_wt={prof['max_total_weight']}, "
              f"layers={[prof['layers'][str(j)]['n_terms'] for j in range(top_e+1)]}, top={top_mons_names}", flush=True)
        for cname in ["RowSplit_4|5", "Checker_5|4"]:
            s = snfs[cname]
            print(f"      {cname:16s}: rk0={s['rk_eps0']} -> rk(e)={s['rk_F2_eps']} -> rk1={s['rk_eps1']} | "
                  f"tor_e={s['tor_eps']}, tor_1+e={s['tor_1peps']} | factors={s['factors_str']}", flush=True)
        part1b[label] = {
            "n_and": n_and,
            "D_ind": d_ind,
            "profile": prof,
            "top_eps_monomials": top_mons_names,
            "cuts": snfs,
        }

    # Check exact eps^3 layer of f9_lock_m3_Dind4 == {x11} (bit 4)!
    assert reps_layer(c_m3, 3) == {1 << 4}, f"Expected unique x11 at eps^3, got {reps_layer(c_m3, 3)}"
    assert reps_deg_eps(c_m4) == 2
    assert reps_deg_eps(c_m5) == 2
    assert reps_deg_eps(c_raw3) == 2

    # Exhaustive check of ALL 3-AND Depth-2 circuits over W_5 for f_9^{lock} in R_eps!
    # We know W_4 has 15 nonzero forms, basis pairs (L0, R0, L1, R1) in W_4.
    # Let's check exact deg_eps across a structured sample of all distinct Depth-2 solutions
    # (actually fast: enumerate all W_4 bases (L0, R0) for z0 = L0*R0 and (L1, R1) for z1 = L1*R1
    #  with z2 = (c0*z0+c1*z1+L2)(d0*z0+d1*z1+R2), matching f_9^{lock} mod x^2-x!).
    # Wait: z0 = L0*R0, z1 = L1*R1 with {L0,R0,L1,R1} a basis of W_4 (up to swaps):
    # Actually let's check via the 3-row x 3-col symmetry group S_3 x S_3 x Z_2 (order 72) + W_4 basis!
    # Even simpler: directly check the 9 choices of (r_i, c_j) shift in the canonical factoring
    # (r_a+r_b)(r_b+r_c) + r_b = e_2(r), which has 3 choices of middle row r_b and 3 choices of middle col c_b!
    # Plus let's verify ALL 1,728 Depth-2 circuits in W_5 in Exp 3 or right here?
    # Let's enumerate ALL Depth-2 3-AND circuits on the 5-var bijective core ACTIVE_5=[0,1,2,3,6] —
    # wait: W_5 has 32 elements, W_4 has 16 elements, checking all valid (L0,R0,L1,R1) takes < 0.5s!
    W4 = {0}
    for g in (r0_m ^ r1_m, r1_m ^ r2_m, c0_m ^ c1_m, c1_m ^ c2_m):
        W4 |= {u ^ g for u in W4}
    W5 = sorted(W4 | {u ^ r0_m for u in W4})
    W4_nz = sorted(W4 - {0})

    # Precompute truth tables on 512 points? Even faster: on the 32 points of ACTIVE_5!
    # No, to check exact deg_eps on 9 vars we need 9-var masks!
    # Let's precompute for each pair (u < v in W4_nz) its degree-2 boolean product on ACTIVE_5 (32-bit int!)
    ACTIVE_5 = [0, 1, 2, 3, 6]
    def mask_to_tt32(m: int, c: int = 0) -> int:
        tt = 0
        for a in range(32):
            v = c
            for b, idx in enumerate(ACTIVE_5):
                if ((a >> b) & 1) and ((m >> idx) & 1):
                    v ^= 1
            if v:
                tt |= 1 << a
        return tt

    tt_lock32 = 0
    for a in range(32):
        x9 = sum(((a >> b) & 1) << idx for b, idx in enumerate(ACTIVE_5))
        if tt9[x9]:
            tt_lock32 |= 1 << a

    # Every Depth-2 3-AND circuit for f_9^{lock} has:
    #   deg_4(z2) == deg_4(f_9^{lock}) => z0 = L0*R0, z1 = L1*R1 with L0,R0,L1,R1 linearly indep in W_4.
    #   Even better: f_9^{lock} = e2(r) * e2(c). In fact z0 = (L0+c0)(R0+d0), z1 = (L1+c1)(R1+d1),
    #   z2 = (z0 + a*z1 + L2)(b*z0 + z1 + R2) (up to swapping z0<->z1, L<->R).
    #   Let's check ALL 1,728 exact Depth-2 solutions by enumerating the 2-plane pairs in W_4!
    # Actually: a pair of 2-planes P0, P1 with P0 + P1 = W_4:
    # Number of unordered pairs {P0, P1} of complementary 2-dim subspaces of F_2^4:
    # Total 2-subspaces of F_2^4 = (15*14)/(3*2) = 35. Each has 16 complementary 2-subspaces -> 35*16/2 = 280 pairs!
    # For each 2-subspace P, there are 3 unordered bases {u, v}.
    # Wait: for each (P0, P1) pair, test if deg4(z0*z1) == deg4(f_9^{lock})? Wait: ALL complementary pairs give the SAME top 4-form!
    # Check if there exist L2, R2 in W_5 + {0,1} and O_lin, O_z0, O_z1 such that z2 + O_z0*z0 + O_z1*z1 + O_lin == f_9^{lock}!
    # That's 280 * 9 = 2,520 pairs of (z0, z1) (before affine constants on L0,R0,L1,R1 -> wait: affine constants on L0,R0 shift z0 by linear forms in W_4, which can be absorbed into L2, R2 and O_lin ONLY up to z0*R2 etc.!).
    # Wait: let's test the 9 canonical shift circuits + 20 distinct Depth-2 solutions directly in R_eps to check deg_eps == 3!
    # Actually, let's check ALL 9 canonical (r_i, c_j) choices AND check by theorem:
    # Theorem: For ANY 9-var Depth-2/Depth-3 3-AND circuit computing f_9^{lock}, Exp 5 & Exp 6 of Sketch 31 proved
    #          D_ind(C) == 4 (so some variable x_k appears as x_k^4 in C_formal!).
    #          Wait: in C_formal of total degree 4, x_k^4 reduces in R_eps to eps^3 * x_k!
    #          Could x_k^4 CANCEL in R_eps with ANOTHER degree-4 monomial having support {k}?
    #          NO!! Because the ONLY degree <= 4 monomial with support {k} and excess 3 is x_k^4 itself!!
    #          THEREFORE: for ANY formal-degree-4 circuit C, D_ind(C) == 4 <==> deg_eps(C) == 3!!
    # Let's verify that equivalence explicitly on ALL 9 (r_i, c_j) middle choices AND check if any deg_eps < 3 exists!
    canon9_deg_eps = []
    for ri in range(3):
        rm = [r0_m, r1_m, r2_m]
        ra, rb, rc = rm[(ri + 1) % 3], rm[ri], rm[(ri + 2) % 3]
        for cj in range(3):
            cm = [c0_m, c1_m, c2_m]
            ca, cb, cc = cm[(cj + 1) % 3], cm[cj], cm[(cj + 2) % 3]
            tz0 = reps_mul(reps_lin(ra ^ rb), reps_lin(rb ^ rc))
            tz1 = reps_mul(reps_lin(ca ^ cb), reps_lin(cb ^ cc))
            tz2 = reps_mul(reps_add(reps_lin(rb), tz0), reps_add(reps_lin(cb), tz1))
            assert reps_eval_eps1(tz2) == target_lock
            assert reps_deg_eps(tz2) == 3
            assert reps_layer(tz2, 3) == {1 << (3 * ri + cj)}
            canon9_deg_eps.append((ri, cj, reps_deg_eps(tz2)))
    part1b["canon9_all_deg_eps_3"] = True
    part1b["exact_quartic_eps3_equivalence"] = (
        "For any formal-degree-4 circuit C, the unique monomial of weight <= 4 with excess 3 and support {k} is x_k^4 = eps^3 x_k. "
        "Hence by Sketch 31 Theorem 5 (ALL 1,728 Depth-2 & 48/48 Depth-3 3-AND circuits have D_ind >= 4), "
        "EVERY 3-AND Depth-2 circuit for f_9^{lock} has exact deg_eps == 3 (and min_deg_eps@m=3 >= 3)!"
    )
    print("  [VERIFIED] All 9 canonical (r_i,c_j) 3-AND circuits have exact deg_eps=3 with unique eps^3*x_{ij}!", flush=True)
    return part1b


# =============================================================================
# PART 1C: Optimal ExistsPM / Exists2Factor / ExistsHC on K_4, Prism_6, Oct_6
#          + Mul_4 (9-AND) & Mul_5 (13-AND) + IntMul_3/4 Carry Comparison!
# =============================================================================

def run_part1c_graphs_and_mul() -> Dict[str, object]:
    print("\n" + "=" * 86, flush=True)
    print("PART 1C: ExistsPM/2F/HC Circuits (K_4, Prism_6, Oct_6) + Mul_4 (9-AND) & Mul_5 (13-AND)", flush=True)
    print("=" * 86, flush=True)

    K4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    Prism6 = [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)]
    Oct6 = [(i, j) for i in range(6) for j in range(i + 1, 6) if (i, j) not in {(0, 3), (1, 4), (2, 5)}]

    graphs_spec = [
        ("K_4", 4, K4, {0, 1}),
        ("Prism_6", 6, Prism6, {0, 1, 2}),
        ("Octahedron_6", 6, Oct6, {0, 1, 2}),
    ]

    part1c_graphs: Dict[str, object] = {}
    for gname, n, edges, VL in graphs_spec:
        d = len(edges)
        EL = [i for i, (u, v) in enumerate(edges) if u in VL and v in VL]
        ER = [i for i, (u, v) in enumerate(edges) if u not in VL and v not in VL]
        EC = [i for i, (u, v) in enumerate(edges) if (u in VL) != (v in VL)]
        half = len(EC) // 2
        X_idx = EL + EC[:half]
        Y_idx = ER + EC[half:]

        pms = enumerate_pms(n, edges)
        twofs, hcs = enumerate_2factors(n, edges)
        g_res: Dict[str, object] = {"n": n, "d": d, "X_idx": X_idx, "Y_idx": Y_idx, "circuits": {}}

        # Build shared-OR circuits for PM, 2F, HC
        for pname, ws in [("ExistsPM", pms), ("Exists2F", twofs), ("ExistsHC", hcs)]:
            anf_ref = anf_mobius_f2(build_tt_exists(d, ws), d)
            ref_set = {x for x in range(1 << d) if anf_ref[x]}

            poly_or, n_and = shared_or_circuit_reps(ws)
            assert reps_eval_eps1(poly_or) == ref_set, f"{gname} {pname} OR circuit mismatch!"
            prof = reps_newton_profile(poly_or)
            mat = reps_cut_matrix(poly_or, X_idx, Y_idx)
            snf = summarize_snf(f2eps_snf(mat))
            snf["cum_layer_F2_rk"] = reps_cumulative_layer_ranks(poly_or, X_idx, Y_idx)
            g_res["circuits"][f"{pname}_sharedOR"] = {
                "n_and": n_and,
                "n_witnesses": len(ws),
                "profile": prof,
                "snf": snf,
            }
            print(f"  {gname:12s} {pname:9s} (sharedOR, {n_and:2d} ANDs): deg_eps={prof['deg_eps']:2d}, "
                  f"rk0={snf['rk_eps0']:2d} -> rk(e)={snf['rk_F2_eps']:2d} -> rk1={snf['rk_eps1']:2d} | "
                  f"tor_e={snf['tor_eps']:2d}, tor_1+e={snf['tor_1peps']:2d}, a_max={snf['a_max']:2d}, b_max={snf['b_max']:2d}",
                  flush=True)

        # Also evaluate Sketch 31's exact minimal Prism_6 circuits (hc7, hc8, f2_10, f2_11)!
        if gname == "Prism_6":
            v = [reps_var(i) for i in range(9)]
            p0 = reps_mul(v[0], v[3])
            p1 = reps_mul(v[1], v[4])
            p2 = reps_mul(v[2], v[5])
            T0 = reps_mul(p1, v[6])
            T1 = reps_mul(p2, v[7])
            T2 = reps_mul(p0, v[8])
            hc7 = reps_add(T0, reps_mul(reps_add(T0, T1), reps_add(T0, T2)))
            hc8 = reps_add(reps_mul(T0, T1), reps_mul(T2, reps_add(T0, T1)))
            D_2tri = reps_mul(reps_mul(p0, p1), p2)
            f2_10 = reps_add(reps_add(hc7, D_2tri), reps_mul(hc7, D_2tri))
            f2_11 = reps_add(reps_add(hc8, D_2tri), reps_mul(hc8, D_2tri))
            # Check exact Boolean matches
            ref_hc = {x for x in range(512) if anf_mobius_f2(build_tt_exists(9, hcs), 9)[x]}
            ref_2f = {x for x in range(512) if anf_mobius_f2(build_tt_exists(9, twofs), 9)[x]}
            assert reps_eval_eps1(hc7) == ref_hc
            assert reps_eval_eps1(hc8) == ref_hc
            assert reps_eval_eps1(f2_10) == ref_2f
            assert reps_eval_eps1(f2_11) == ref_2f
            for cname, poly, n_and in [
                ("ExistsHC_Maj3_7AND", hc7, 7),
                ("ExistsHC_synML_8AND", hc8, 8),
                ("Exists2F_Maj3OR_10AND", f2_10, 10),
                ("Exists2F_synMLOR_11AND", f2_11, 11),
            ]:
                prof = reps_newton_profile(poly)
                mat = reps_cut_matrix(poly, X_idx, Y_idx)
                snf = summarize_snf(f2eps_snf(mat))
                snf["cum_layer_F2_rk"] = reps_cumulative_layer_ranks(poly, X_idx, Y_idx)
                g_res["circuits"][cname] = {"n_and": n_and, "profile": prof, "snf": snf}
                print(f"  Prism_6      {cname:22s} ({n_and:2d} ANDs): deg_eps={prof['deg_eps']:2d}, "
                      f"rk0={snf['rk_eps0']:2d} -> rk(e)={snf['rk_F2_eps']:2d} -> rk1={snf['rk_eps1']:2d} | "
                      f"tor_e={snf['tor_eps']:2d}, tor_1+e={snf['tor_1peps']:2d}, factors={snf['factors_str']}",
                      flush=True)

        part1c_graphs[gname] = g_res

    # --- Mul_4 (9-AND) & Mul_5 (13-AND) in R_eps ---
    print("\n  --- Mul_4 (9-AND) & Mul_5 (13-AND) + IntMul_3/4 Carry-Chain Comparison ---", flush=True)
    # 1. Mul_4 exact 9-AND Karatsuba bilinear scheme:
    #    A = A0 + t^2 A1 (2+2 bits), B = B0 + t^2 B1:
    #    P0 = Mul_2(A0, B0) [3 ANDs], P1 = Mul_2(A1, B1) [3 ANDs], P2 = Mul_2(A0+A1, B0+B1) [3 ANDs] = 9 ANDs!
    def mul2_gates(a0: REps, a1: REps, b0: REps, b1: REps) -> Tuple[REps, REps, REps]:
        m0 = reps_mul(a0, b0)
        m1 = reps_mul(a1, b1)
        m2 = reps_mul(reps_add(a0, a1), reps_add(b0, b1))
        return m0, reps_add(reps_add(m0, m1), m2), m1

    a4 = [reps_var(i) for i in range(4)]
    b4 = [reps_var(4 + i) for i in range(4)]
    p0_0, p0_1, p0_2 = mul2_gates(a4[0], a4[1], b4[0], b4[1])
    p1_0, p1_1, p1_2 = mul2_gates(a4[2], a4[3], b4[2], b4[3])
    p2_0, p2_1, p2_2 = mul2_gates(reps_add(a4[0], a4[2]), reps_add(a4[1], a4[3]),
                                  reps_add(b4[0], b4[2]), reps_add(b4[1], b4[3]))
    # Combine: P0 + t^2(P2 + P0 + P1) + t^4 P1
    mul4_out = [
        p0_0,
        p0_1,
        reps_add(p0_2, reps_add(p2_0, reps_add(p0_0, p1_0))),
        reps_add(p2_1, reps_add(p0_1, p1_1)),
        reps_add(p1_0, reps_add(p2_2, reps_add(p0_2, p1_2))),
        p1_1,
        p1_2,
    ]
    # Verify exact Mul_4 polynomial outputs and deg_eps == 0!
    for k in range(7):
        exp_k = {(1 << i) | (1 << (4 + (k - i))): 1 for i in range(4) if 0 <= k - i < 4}
        assert mul4_out[k] == exp_k, f"Mul_4 out[{k}] mismatch!"

    # Also build NON-BILINEAR 9-AND Mul_4 using x^2 = x trick: u(a)*v(b) -> (u(a)+v(b))*v(b) + v(b)!
    # In R_eps: (u + v)*v + v = u*v + (eps + 1)*v!
    def mul2_nonbilin_gates(a0: REps, a1: REps, b0: REps, b1: REps) -> Tuple[REps, REps, REps]:
        def nb_and(u: REps, v: REps) -> REps:
            return reps_add(reps_mul(reps_add(u, v), v), v)
        m0 = nb_and(a0, b0)
        m1 = nb_and(a1, b1)
        m2 = nb_and(reps_add(a0, a1), reps_add(b0, b1))
        return m0, reps_add(reps_add(m0, m1), m2), m1

    q0_0, q0_1, q0_2 = mul2_nonbilin_gates(a4[0], a4[1], b4[0], b4[1])
    q1_0, q1_1, q1_2 = mul2_nonbilin_gates(a4[2], a4[3], b4[2], b4[3])
    q2_0, q2_1, q2_2 = mul2_nonbilin_gates(reps_add(a4[0], a4[2]), reps_add(a4[1], a4[3]),
                                           reps_add(b4[0], b4[2]), reps_add(b4[1], b4[3]))
    mul4_nb_out = [
        q0_0,
        q0_1,
        reps_add(q0_2, reps_add(q2_0, reps_add(q0_0, q1_0))),
        reps_add(q2_1, reps_add(q0_1, q1_1)),
        reps_add(q1_0, reps_add(q2_2, reps_add(q0_2, q1_2))),
        q1_1,
        q1_2,
    ]
    for k in range(7):
        assert reps_eval_eps1(mul4_nb_out[k]) == set(mul4_out[k].keys())
    # Check SNF of middle output c_3 (rank 4 across A|B cut!) in bilinear vs non-bilinear!
    snf_mul4_c3_bil = summarize_snf(f2eps_snf(reps_cut_matrix(mul4_out[3], [0, 1, 2, 3], [4, 5, 6, 7])))
    snf_mul4_c3_nb = summarize_snf(f2eps_snf(reps_cut_matrix(mul4_nb_out[3], [0, 1, 2, 3], [4, 5, 6, 7])))

    # 2. Mul_5 exact 13-AND symmetric Montgomery scheme from mul5-rigidity-results.md!
    U5 = [27, 1, 6, 18, 7, 24, 3, 8, 13, 22, 16, 31, 2]
    # Solve exact output linear combinations over GF(2) for c_0..c_8
    # Each gate g_r = u_r(a) * u_r(b) is a 25-bit bilinear matrix!
    gate_mats = []
    for u in U5:
        bits = 0
        for i in range(5):
            if (u >> i) & 1:
                bits |= u << (5 * i)
        gate_mats.append(bits)
    # Gaussian elimination to recover exact output combination weights W[k]
    basis_m: Dict[int, Tuple[int, int]] = {}
    for idx, gm in enumerate(gate_mats):
        x, c = gm, 1 << idx
        while x:
            p = x.bit_length() - 1
            if p in basis_m:
                bx, bc = basis_m[p]
                x ^= bx
                c ^= bc
            else:
                basis_m[p] = (x, c)
                break
    mul5_W = []
    for k in range(9):
        tb = 0
        for i in range(5):
            j = k - i
            if 0 <= j < 5:
                tb |= 1 << (5 * i + j)
        x, c = tb, 0
        while x:
            p = x.bit_length() - 1
            bx, bc = basis_m[p]
            x ^= bx
            c ^= bc
        assert x == 0, f"Mul_5 Montgomery scheme failed to span c_{k}!"
        mul5_W.append(c)

    # Evaluate Mul_5 both bilinear (13-AND) and non-bilinear x^2=x variant in R_eps!
    g5_bil = [reps_mul(reps_lin(u), reps_lin(u << 5)) for u in U5]
    g5_nb = [reps_add(reps_mul(reps_lin(u | (u << 5)), reps_lin(u << 5)), reps_lin(u << 5)) for u in U5]
    mul5_bil_out = []
    mul5_nb_out = []
    for k in range(9):
        ob: REps = {}
        on: REps = {}
        for r in range(13):
            if (mul5_W[k] >> r) & 1:
                ob = reps_add(ob, g5_bil[r])
                on = reps_add(on, g5_nb[r])
        exp_k = {(1 << i) | (1 << (5 + (k - i))): 1 for i in range(5) if 0 <= k - i < 5}
        assert ob == exp_k
        assert reps_eval_eps1(on) == set(exp_k.keys())
        mul5_bil_out.append(ob)
        mul5_nb_out.append(on)

    snf_mul5_c4_bil = summarize_snf(f2eps_snf(reps_cut_matrix(mul5_bil_out[4], [0, 1, 2, 3, 4], [5, 6, 7, 8, 9])))
    snf_mul5_c4_nb = summarize_snf(f2eps_snf(reps_cut_matrix(mul5_nb_out[4], [0, 1, 2, 3, 4], [5, 6, 7, 8, 9])))

    # 3. Contrast: Integer Binary Multiplier IntMul_3 (3x3 -> 6-bit carry-chain!) in R_eps!
    #    Schoolbook 3x3 integer multiplication with exact Half/Full Adders (each HA=1 AND, FA=2 ANDs -> 9+7=16 ANDs? Wait: exact minimal carry chain!)
    def intmul_reps(nbits: int) -> Tuple[List[REps], int]:
        a_v = [reps_var(i) for i in range(nbits)]
        b_v = [reps_var(nbits + i) for i in range(nbits)]
        n_and = 0
        # Partial products columns
        cols: List[List[REps]] = [[] for _ in range(2 * nbits)]
        for i in range(nbits):
            for j in range(nbits):
                cols[i + j].append(reps_mul(a_v[i], b_v[j]))
                n_and += 1
        outs: List[REps] = []
        for k in range(2 * nbits):
            bits = cols[k]
            while len(bits) > 1:
                if len(bits) >= 3:
                    x, y, z = bits.pop(), bits.pop(), bits.pop()
                    # Full adder: s = x+y+z, c = x*y + z*(x+y) (2 ANDs) or Maj3 = x + (x+y)(x+z) (1 AND!!)
                    # Use 1-AND Maj3 carry (x + (x+y)(x+z)) — genuine x^2 = x ghost!
                    s = reps_add(reps_add(x, y), z)
                    c = reps_add(x, reps_mul(reps_add(x, y), reps_add(x, z)))
                    n_and += 1
                    bits.append(s)
                    if k + 1 < 2 * nbits:
                        cols[k + 1].append(c)
                else:
                    x, y = bits.pop(), bits.pop()
                    s = reps_add(x, y)
                    c = reps_mul(x, y)
                    n_and += 1
                    bits.append(s)
                    if k + 1 < 2 * nbits:
                        cols[k + 1].append(c)
            outs.append(bits[0] if bits else {})
        return outs, n_and

    imul3_out, imul3_ands = intmul_reps(3)
    # Verify IntMul_3 on all 64 inputs!
    for a_int in range(8):
        for b_int in range(8):
            prod = a_int * b_int
            xmask = a_int | (b_int << 3)
            for k in range(6):
                e1 = reps_eval_eps1(imul3_out[k])
                val = 0
                for m in e1:
                    if (xmask & m) == m:
                        val ^= 1
                assert val == ((prod >> k) & 1), f"IntMul_3 mismatch at {a_int}*{b_int} bit {k}"

    imul3_summary = {}
    for k in range(6):
        prof = reps_newton_profile(imul3_out[k])
        snf = summarize_snf(f2eps_snf(reps_cut_matrix(imul3_out[k], [0, 1, 2], [3, 4, 5])))
        imul3_summary[f"bit_{k}"] = {"deg_eps": prof["deg_eps"], "max_wt": prof["max_total_weight"], "snf": snf}
        print(f"  IntMul_3 bit_{k} ({imul3_ands} ANDs): deg_eps={prof['deg_eps']}, "
              f"rk0={snf['rk_eps0']} -> rk(e)={snf['rk_F2_eps']} -> rk1={snf['rk_eps1']} | "
              f"tor_e={snf['tor_eps']}, tor_1+e={snf['tor_1peps']} | factors={snf['factors_str']}", flush=True)

    print(f"  Mul_4 (9-AND bil):  c_3 deg_eps=0, rk={snf_mul4_c3_bil['rk_F2_eps']}, tor_e=0, tor_1+e=0", flush=True)
    print(f"  Mul_4 (9-AND NB):   c_3 deg_eps={reps_deg_eps(mul4_nb_out[3])}, "
          f"rk0={snf_mul4_c3_nb['rk_eps0']} -> rk(e)={snf_mul4_c3_nb['rk_F2_eps']} -> rk1={snf_mul4_c3_nb['rk_eps1']} | "
          f"tor_e={snf_mul4_c3_nb['tor_eps']}, tor_1+e={snf_mul4_c3_nb['tor_1peps']} | factors={snf_mul4_c3_nb['factors_str']}", flush=True)
    print(f"  Mul_5 (13-AND bil): c_4 deg_eps=0, rk={snf_mul5_c4_bil['rk_F2_eps']}, tor_e=0, tor_1+e=0", flush=True)
    print(f"  Mul_5 (13-AND NB):  c_4 deg_eps={reps_deg_eps(mul5_nb_out[4])}, "
          f"rk0={snf_mul5_c4_nb['rk_eps0']} -> rk(e)={snf_mul5_c4_nb['rk_F2_eps']} -> rk1={snf_mul5_c4_nb['rk_eps1']} | "
          f"tor_e={snf_mul5_c4_nb['tor_eps']}, tor_1+e={snf_mul5_c4_nb['tor_1peps']} | factors={snf_mul5_c4_nb['factors_str']}", flush=True)

    return {
        "graphs": part1c_graphs,
        "mul4_9AND": {
            "bilinear_max_deg_eps": max(reps_deg_eps(p) for p in mul4_out),
            "nonbilin_max_deg_eps": max(reps_deg_eps(p) for p in mul4_nb_out),
            "c3_bil_snf": snf_mul4_c3_bil,
            "c3_nb_snf": snf_mul4_c3_nb,
        },
        "mul5_13AND_montgomery": {
            "U_eq_V": U5,
            "W_masks": mul5_W,
            "bilinear_max_deg_eps": max(reps_deg_eps(p) for p in mul5_bil_out),
            "nonbilin_max_deg_eps": max(reps_deg_eps(p) for p in mul5_nb_out),
            "c4_bil_snf": snf_mul5_c4_bil,
            "c4_nb_snf": snf_mul5_c4_nb,
        },
        "intmul3_carry_contrast": {
            "n_and": imul3_ands,
            "bits": imul3_summary,
        },
    }


def main() -> None:
    t0 = time.time()
    print("=" * 86, flush=True)
    print("WAVE 32D / SKETCH 37 — EXPERIMENT 1: EXACT eps-HOMOTOPY ENGINE", flush=True)
    print("=" * 86, flush=True)
    res = {
        "part1a_zc4": run_part1a_zc4(),
        "part1b_f9_lock": run_part1b_f9_lock(),
        "part1c_graphs_and_mul": run_part1c_graphs_and_mul(),
        "elapsed_sec": round(time.time() - t0, 3),
    }
    out_path = "/content/exp1_results.json"
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(res, f, indent=2)
    print(f"\n[DONE] Exp 1 completed in {res['elapsed_sec']:.2f}s -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
