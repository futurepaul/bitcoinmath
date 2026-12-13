#!/usr/bin/env python3
r"""
Wave 26C — Sketch 18, Experiment 2:
Smuggler #1 (Bounty #1A): Global Elimination & x-Only y-Negation Symmetry
for Varying Per-Strip Linear Combiners Above sqrt(n)!

Runs across exact curves on p in {103, 199, 307, 439, 619} (n != p prime-order
and j=0 subgroups, plus matched real anomalous n = p curves on the EXACT SAME p
in BOTH Smart p-adic lift phi(P) and raw affine (x, y), plus j=0 anomalous GLV
controls at p in {61, 127, 271} and small calibration curve p=43):

  Test 2.1 — x-Only y-Negation Symmetry Discovery (P=(x,y) <-> -P=(x,-y)):
    (a) Exact k(x,y) + k(x,-y) = n (zero wrap-around) & 100% Offset Erasure for
        PooledOffsetStripCircuit all the way to B = (n-1)/2 (1 x-value/strip!).
    (b) Nuanced per-strip capacity M_max & interpolation threshold B_lin* on
        x-only vs general (x,y) routers across 3 wire families:
          * mixed monomials [x, y], [x, y, x^2, xy] (kills even wires, M_max: 3->2!)
          * generic dense A_r(x) + y B_r(x) (M_max = 2*floor((S+1)/2))
          * pure y-odd wires [y, xy], [y, xy, x^2 y] (HONEST SURPRISE: M_max = 2*S > S+1!)
    (c) Adding x*lambda GLV on j=0 curves: k + lambda*k + lambda^2*k in {n, 2n} (2 distinct
        nonzero values mod p when n != p) vs {0} identically on j=0 anomalous n = p!

  Test 2.2 — Fixed Low-Degree Wires (S = 2: [x,y], S = 3: [x,y,xy]) in sqrt(n) < B < (n-1)/(S+2):
    Exact single-strip overdetermination across p in {103, 199, 307, 439, 619}
    (n != p vs raw (x,y) n = p vs Smart phi(P) n = p).

  Test 2.3 — THE OPTIMIZED-WIRE ERASER (D_min(p, B, S) via Exact Global Exterior Plucker
    Linearization on Lambda^S(V_D / 1) + Constructive Random-C Linear Solver):
    Computes exact D_min (for S=1), 100%-rigorous unconditional lower bound D_plucker (for S=2,3),
    exact Schubert/Grassmannian threshold D_grass, and 100%-constructive upper bound D_linC
    at B = ceil(n^0.6) and across a B-sweep in [ceil(sqrt(n)), floor((n-1)/(S+2))],
    comparing n != p vs anomalous n = p (Smart phi(P) -> D_min = 1 vs raw (x,y))!
"""

import os

os.environ["OMP_NUM_THREADS"] = "16"
os.environ["OPENBLAS_NUM_THREADS"] = "16"
os.environ["MKL_NUM_THREADS"] = "16"

import json
import math
import random
import subprocess
import time
from collections import defaultdict


# ---------------------------------------------------------------------------
# Number theory, elliptic curves & Smart p-adic lift over Z/p^2Z
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def mod_inv(a: int, p: int) -> int:
    return pow(a % p, p - 2, p)


def curve_order(p: int, a: int, b: int) -> int:
    s = 0
    for x in range(p):
        r = (x * x * x + a * x + b) % p
        if r == 0:
            continue
        s += 1 if pow(r, (p - 1) // 2, p) == 1 else -1
    return p + 1 + s


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * mod_inv(2 * y1, p)) % p
    else:
        lam = ((y2 - y1) * mod_inv(x2 - x1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_smul(k: int, P, a: int, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def enumerate_subgroup(p: int, a: int, b: int, n_sub: int):
    """Find generator G of exact prime order n_sub on y^2 = x^3 + ax + b (mod p)."""
    order = curve_order(p, a, b)
    assert order % n_sub == 0 and is_prime(n_sub)
    cof = order // n_sub
    sq = defaultdict(list)
    for y in range(p):
        sq[(y * y) % p].append(y)
    G = None
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        for y in sq.get(rhs, []):
            Q = ec_smul(cof, (x, y), a, p)
            if Q is not None and ec_smul(n_sub, Q, a, p) is None:
                G = Q
                break
        if G is not None:
            break
    assert G is not None
    pts = []
    pt_to_k = {}
    cur = G
    for k in range(1, n_sub):
        assert cur is not None
        pts.append(cur)
        pt_to_k[cur] = k
        cur = ec_add(cur, G, a, p)
    assert cur is None
    assert len(pts) == n_sub - 1
    return G, pts, pt_to_k


def smart_lift_phi(p: int, a: int, b: int, G, pts):
    """Exact Bosma-Lenstra / Smart p-adic lift over Z/p^2Z returning phi_by_pt[P] == k(P) mod p."""
    p2 = p * p

    def inv_p2(val):
        val %= p2
        v0 = mod_inv(val % p, p)
        return (v0 * (2 - val * v0)) % p2

    def norm_p2(X, Y, Z):
        X %= p2
        Y %= p2
        Z %= p2
        if Z % p != 0:
            zi = inv_p2(Z)
            return ((X * zi) % p2, (Y * zi) % p2, 1)
        yi = inv_p2(Y)
        return ((X * yi) % p2, 1, 0)

    def add_p2(P1, P2, a_l, b_l):
        x1, y1, z1 = P1
        x2, y2, z2 = P2
        b3 = (3 * b_l) % p2
        t0 = (x1 * x2) % p2
        t1 = (y1 * y2) % p2
        t2 = (z1 * z2) % p2
        t3 = (x1 * y2 + x2 * y1) % p2
        t4 = (y1 * z2 + y2 * z1) % p2
        t5 = (x1 * z2 + x2 * z1) % p2
        a_t5 = (a_l * t5) % p2
        b3_t2 = (b3 * t2) % p2
        um = (t1 - a_t5 - b3_t2) % p2
        up = (t1 + a_t5 + b3_t2) % p2
        asq = (a_l * a_l) % p2
        v = (a_l * t0 + b3 * t5 - asq * t2) % p2
        w = (3 * t0 + a_l * t2) % p2
        return norm_p2(t3 * um - t4 * v, w * v + up * um, t4 * up + t3 * w)

    def smul_p2(k, base, a_l, b_l):
        acc = (0, 1, 0)
        cur = base
        while k > 0:
            if k & 1:
                acc = add_p2(acc, cur, a_l, b_l)
            cur = add_p2(cur, cur, a_l, b_l)
            k >>= 1
        return acc

    def lift_pt(P, a_l, b_l):
        x, y = P
        rhs = (x * x * x + a_l * x + b_l) % p2
        diff = (rhs - y * y) % p2
        assert diff % p == 0
        k = ((diff // p) * mod_inv((2 * y) % p, p)) % p
        return (x % p2, (y + k * p) % p2, 1)

    def phi_raw(P, a_l, b_l):
        X, Y, Z = smul_p2(p, lift_pt(P, a_l, b_l), a_l, b_l)
        assert Z % p == 0 and Y % p != 0
        ratio = ((-X) * inv_p2(Y)) % p2
        assert ratio % p == 0
        return (ratio // p) % p

    for sa in [0, 1]:
        for sb in range(5):
            a_l = (a + sa * p) % p2
            b_l = (b + sb * p) % p2
            pg = phi_raw(G, a_l, b_l)
            if pg != 0:
                inv_pg = mod_inv(pg, p)
                phi_map = {}
                for idx, P in enumerate(pts):
                    val = (phi_raw(P, a_l, b_l) * inv_pg) % p
                    assert val == (idx + 1) % p
                    phi_map[P] = val
                return phi_map, (a_l, b_l)
    raise RuntimeError(f"Smart lift failed for p={p}")


# ---------------------------------------------------------------------------
# Exact F_p linear algebra in Python (for small strip tests 2.1 & 2.2)
# ---------------------------------------------------------------------------

def solve_linear_mod_p(A, b_vec, p):
    m = len(A)
    if m == 0:
        return True, 0, []
    n = len(A[0])
    aug = [[v % p for v in A[i]] + [b_vec[i] % p] for i in range(m)]
    piv_cols = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if aug[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        aug[r], aug[piv] = aug[piv], aug[r]
        inv = mod_inv(aug[r][c], p)
        aug[r] = [(v * inv) % p for v in aug[r]]
        for i in range(m):
            if i != r and aug[i][c] != 0:
                fac = aug[i][c]
                aug[i] = [(aug[i][j] - fac * aug[r][j]) % p for j in range(n + 1)]
        piv_cols.append(c)
        r += 1
    solvable = all(aug[i][n] == 0 for i in range(r, m))
    if not solvable:
        return False, r, None
    x = [0] * n
    for idx, c in enumerate(piv_cols):
        x[c] = aug[idx][n]
    return True, r, x


# ---------------------------------------------------------------------------
# Polynomial basis V_D / 1 on y^2 = x^3 + a*x + b (exact dim = 3*D - 1)
# ---------------------------------------------------------------------------

def eval_basis_VD_mod_const(pts, p: int, D: int, smart_phi=None):
    """
    If smart_phi is None: evaluate the exact basis {X^i Y^j : i in {0,1,2}, 1 <= i+j <= D}
    of V_D / span(1) on E (exact dimension d = 3*D - 1 for D >= 1).
    If smart_phi is provided (dict pt -> phi(P)): evaluate polynomial basis in Smart
    coordinate z = phi(P) (monomials {z, z^2, ..., z^D}, dim = D), AND also we can test
    raw (x, y) by passing smart_phi=None on the anomalous curve!
    """
    if smart_phi is not None:
        # Univariate degree-D polynomials in phi(P): [z, z^2, ..., z^D]
        rows = []
        for P in pts:
            z = smart_phi[P] % p
            row = []
            zp = 1
            for _ in range(D):
                zp = (zp * z) % p
                row.append(zp)
            rows.append(row)
        return rows, D

    monoms = []
    for deg in range(1, D + 1):
        for i in range(min(2, deg) + 1):
            j = deg - i
            monoms.append((i, j))
    d = len(monoms)
    assert d == 3 * D - 1
    rows = []
    for x, y in pts:
        xp = [1, x % p, (x * x) % p]
        yp = [1]
        for _ in range(D):
            yp.append((yp[-1] * y) % p)
        rows.append([(xp[i] * yp[j]) % p for i, j in monoms])
    return rows, d


def eval_odd_basis_xonly(pts, p: int, D: int):
    """
    Pure y-odd polynomial basis {y, x*y, x^2*y, ..., x^(D-1)*y} of total degree <= D
    (exact dimension d = D!). On an x-only router, f_j(x, y) - f_j(x, -y) = 2*y*B_j(x)
    depends ONLY on this D-dimensional odd subspace!
    """
    rows = []
    for x, y in pts:
        cur = y % p
        row = []
        for _ in range(D):
            row.append(cur)
            cur = (cur * x) % p
        rows.append(row)
    return rows, D


# ---------------------------------------------------------------------------
# C Accelerator Wrapper (/tmp/exp2_plucker_c)
# ---------------------------------------------------------------------------

C_BIN = "/tmp/exp2_plucker_c"


def ensure_c_bin():
    src = os.path.join(os.path.dirname(__file__), "exp2_plucker_c.c")
    subprocess.run(
        ["gcc", "-O3", "-Wall", "-Wextra", "-fopenmp", src, "-o", C_BIN],
        check=True,
    )


def run_plucker_c(p: int, S: int, d: int, strips_data, mode="plucker", trials=200, seed=42):
    """
    strips_data: list of (ks_list, phis_list) per strip j.
    """
    B = len(strips_data)
    lines = [f"{mode} {p} {S} {d} {B}"]
    for ks_j, phis_j in strips_data:
        lines.append(str(len(ks_j)))
        for k_val, phi_vec in zip(ks_j, phis_j):
            lines.append(f"{k_val} " + " ".join(map(str, phi_vec)))
    if mode == "randc":
        lines.append(f"{trials} {seed}")
    payload = "\n".join(lines) + "\n"
    proc = subprocess.run(
        [C_BIN],
        input=payload,
        text=True,
        capture_output=True,
        check=True,
    )
    out = proc.stdout.strip()
    kv = {}
    for tok in out.split()[1:]:
        k, v = tok.split("=")
        kv[k] = int(v)
    return kv


# ---------------------------------------------------------------------------
# Routers (x-only LSB, x-only MSB, general balanced, general hash)
# ---------------------------------------------------------------------------

def route_x_lsb(pt, B: int) -> int:
    return pt[0] % B


def route_x_balanced(pts, B: int):
    """Partition distinct x-values into B balanced strips (each strip has ~U/B distinct x's, M_j = 2*U_j)."""
    xs = sorted(set(P[0] for P in pts))
    x_to_strip = {}
    for idx, x in enumerate(xs):
        x_to_strip[x] = idx % B
    return [x_to_strip[P[0]] for P in pts]


def route_general_balanced(pts, B: int, seed: int = 12345):
    """Balanced pseudo-random (x, y) router: each strip has floor((n-1)/B) or ceil((n-1)/B) points."""
    m = len(pts)
    idxs = list(range(m))
    rng = random.Random(seed)
    rng.shuffle(idxs)
    routes = [0] * m
    for pos, i in enumerate(idxs):
        routes[i] = pos % B
    return routes


# ---------------------------------------------------------------------------
# Test 2.1 — x-Only y-Negation Symmetry Eraser & GLV Orbit Test
# ---------------------------------------------------------------------------

def run_test_2_1(curve_suite, anom_suite, j0_anom_suite):
    print("\n" + "=" * 96)
    print("TEST 2.1 — x-ONLY y-NEGATION SYMMETRY (P=(x,y) <-> -P=(x,-y)), OFFSET ERASURE & GLV")
    print("=" * 96)
    res_2_1 = {"negation_checks": [], "wire_family_thresholds": [], "glv_orbit_test": []}

    # 2.1A: Verify k(x,y) + k(x,-y) = n (0 wrap) and 100% Pooled-Offset erasure at B = (n-1)/2!
    for label, p, a, b, n, G, pts, pt_to_k in curve_suite:
        ok_neg = 0
        for P in pts:
            x, y = P
            negP = (x, (-y) % p)
            if pt_to_k[P] + pt_to_k[negP] == n:
                ok_neg += 1
        assert ok_neg == n - 1
        # Verify x-only Pooled-Offset Erasure at B = (n-1)/2 (1 x-value per strip!):
        # Given ANY formula w(x, y) and ANY B = (n-1)/2 arbitrary offsets c_j,
        # u(x, y) = (w(x, y) - w(x, -y) + n)/2 reproduces k(x, y) identically if w + c_j == k!
        # Verify on synthetic witness w(x, y) = k(x, y) - c_{route_x(x)} for arbitrary random c_j!
        rng = random.Random(2100 + p)
        xs_uniq = sorted(set(P[0] for P in pts))
        B_max = len(xs_uniq)
        assert B_max == (n - 1) // 2
        c_offs = {x: rng.randrange(p) for x in xs_uniq}
        w_vals = {P: (pt_to_k[P] - c_offs[P[0]]) % p for P in pts}
        inv2 = mod_inv(2, p)
        erased_ok = 0
        for P in pts:
            x, y = P
            negP = (x, (-y) % p)
            u_val = ((w_vals[P] - w_vals[negP] + n) * inv2) % p
            if u_val == pt_to_k[P] % p:
                erased_ok += 1
        assert erased_ok == n - 1
        res_2_1["negation_checks"].append({
            "label": label, "p": p, "n": n, "B_max_xonly": B_max,
            "neg_identity_exact": True, "offset_erasure_exact_at_Bmax": True,
        })
        print(f"  [{label:<22}] p={p:3d} n={n:3d}: k(P)+k(-P)=n EXACT ({n-1}/{n-1}); "
              f"x-only offset erasure at B=(n-1)/2={B_max} -> 100% EXACT!")

    # 2.1B: Compare exact single-strip capacity M_max on x-only vs general (x,y) routers across 3 wire families!
    print("\n  [Single-Strip Capacity M_max & Interpolation Threshold B_lin*: x-Only vs General Router]")
    print(f"  {'Wire Family (S)':<26} {'S':>2} {'S_od':>4} | {'Gen M_max':>9} {'x-Only M_max':>12} "
          f"{'c0=n/2 forced?':>15} {'Even killed?':>13}")
    # Test on p = 103 (n = 97, j=0 b=5) and p = 199 (a=1, b=3, n=197)
    _, p0, _, _, n0, _, pts0, pt_to_k0 = curve_suite[0]  # p=103, n=97
    rng = random.Random(2199)
    # Build random dense mixed wires w_r = A_r(x) + y B_r(x) of deg 2
    dense_coeffs = [[rng.randrange(1, p0) for _ in range(5)] for _ in range(4)]

    def wire_families_eval(P, fam):
        x, y = P
        if fam == "mixed_monom_[x,y]":
            return [x % p0, y % p0]
        elif fam == "mixed_monom_[x,y,xy]":
            return [x % p0, y % p0, (x * y) % p0]
        elif fam == "mixed_monom_[x,y,x2,xy]":
            return [x % p0, y % p0, (x * x) % p0, (x * y) % p0]
        elif fam == "pure_odd_[y,xy]":
            return [y % p0, (x * y) % p0]
        elif fam == "pure_odd_[y,xy,x2y]":
            return [y % p0, (x * y) % p0, (x * x * y) % p0]
        elif fam == "dense_S2":
            out = []
            for c in dense_coeffs[:2]:
                out.append((c[0] * x + c[1] * x * x + c[2] * y + c[3] * x * y) % p0)
            return out
        elif fam == "dense_S3":
            out = []
            for c in dense_coeffs[:3]:
                out.append((c[0] * x + c[1] * x * x + c[2] * y + c[3] * x * y) % p0)
            return out
        elif fam == "dense_S4":
            out = []
            for c in dense_coeffs[:4]:
                out.append((c[0] * x + c[1] * x * x + c[2] * y + c[3] * x * y) % p0)
            return out
        raise ValueError(fam)

    xs_list = sorted(set(P[0] for P in pts0))
    pts_by_x = defaultdict(list)
    for P in pts0:
        pts_by_x[P[0]].append(P)

    fam_specs = [
        ("mixed_monom_[x,y]", 2, 1, [0]),
        ("mixed_monom_[x,y,xy]", 3, 2, [0]),
        ("mixed_monom_[x,y,x2,xy]", 4, 2, [0, 2]),
        ("pure_odd_[y,xy]", 2, 2, []),
        ("pure_odd_[y,xy,x2y]", 3, 3, []),
        ("dense_S2", 2, 2, []),
        ("dense_S3", 3, 3, []),
        ("dense_S4", 4, 4, []),
    ]
    n_half = (n0 * mod_inv(2, p0)) % p0

    for fam, S, S_odd, even_idxs in fam_specs:
        # Find max general strip size M_gen solvable on random M-subsets
        m_gen = 0
        for M in range(1, 2 * S + 3):
            sub = pts0[:M]
            A = [[1] + wire_families_eval(P, fam) for P in sub]
            bvec = [pt_to_k0[P] for P in sub]
            ok, _, _ = solve_linear_mod_p(A, bvec, p0)
            if ok:
                m_gen = M
        # Find max x-only strip size M_xonly = 2 * U solvable on U distinct x-values
        m_xonly = 0
        c0_forced = None
        even_killed = None
        for U in range(1, S + 3):
            sub_pts = []
            for x in xs_list[:U]:
                sub_pts.extend(pts_by_x[x])
            A = [[1] + wire_families_eval(P, fam) for P in sub_pts]
            bvec = [pt_to_k0[P] for P in sub_pts]
            ok, _, sol = solve_linear_mod_p(A, bvec, p0)
            if ok:
                m_xonly = 2 * U
                c0_forced = (sol[0] == n_half)
                if even_idxs:
                    even_killed = all(sol[1 + idx] == 0 for idx in even_idxs)
                else:
                    even_killed = None
        ek_str = "N/A" if even_killed is None else ("YES" if even_killed else "NO (U<=S_ev)")
        # Also verify even-wire killing when U > S_even if solvable:
        if fam == "mixed_monom_[x,y,xy]":
            # U=2 > S_even=1 -> c_x MUST be 0!
            sub_pts = pts_by_x[xs_list[0]] + pts_by_x[xs_list[1]]
            ok2, _, sol2 = solve_linear_mod_p([[1] + wire_families_eval(P, fam) for P in sub_pts],
                                              [pt_to_k0[P] for P in sub_pts], p0)
            assert ok2 and sol2[0] == n_half and sol2[1] == 0
            ek_str = "YES (at U=2)"
        print(f"  {fam:<26} {S:2d} {S_odd:4d} | {m_gen:9d} {m_xonly:12d} "
              f"{('YES' if c0_forced else 'NO'):>15} {ek_str:>13}")
        res_2_1["wire_family_thresholds"].append({
            "family": fam, "S": S, "S_odd": S_odd,
            "M_max_general": m_gen, "M_max_xonly": m_xonly,
            "c0_eq_n_half": c0_forced, "even_killed": ek_str,
        })

    # 2.1C: x*lambda GLV 6-point orbit test (n != p vs j=0 anomalous n = p!)
    print("\n  [x*lambda GLV 6-Point Orbit Sum k + lambda*k + lambda^2*k mod p: n != p vs j=0 Anomalous n = p]")
    glv_cases = []
    for label, p, a, b, n, G, pts, pt_to_k in curve_suite:
        if a == 0 and p % 3 == 1 and n < p:
            glv_cases.append((f"non-anom {label}", p, b, n, G, pts, pt_to_k))
    for label, p, b, n, G, pts, pt_to_k in j0_anom_suite:
        glv_cases.append((f"j=0 ANOM {label}", p, b, n, G, pts, pt_to_k))

    for label, p, b, n, G, pts, pt_to_k in glv_cases:
        beta = next(pow(g, (p - 1) // 3, p) for g in range(2, p) if pow(g, (p - 1) // 3, p) != 1)
        # Check if beta*G is in the subgroup (true when n = #E or n | #E with 3 | n-1)
        glv_G = ((beta * G[0]) % p, G[1])
        if glv_G not in pt_to_k:
            continue
        lam = pt_to_k[glv_G]
        assert (lam * lam + lam + 1) % n == 0
        orbit_sums_mod_p = set()
        for k in range(1, n):
            s = (k + (lam * k) % n + (lam * lam * k) % n) % p
            orbit_sums_mod_p.add(s)
        # Also test if pure-odd [y, xy] fits a single 6-point GLV orbit {(beta^i x, +-y)}!
        x0 = pts[0][0]
        orb_xs = [x0, (beta * x0) % p, (beta * beta * x0) % p]
        orb_pts = [P for P in pts if P[0] in orb_xs]
        A_odd = [[1, P[1], (P[0] * P[1]) % p] for P in orb_pts]
        b_odd = [pt_to_k[P] for P in orb_pts]
        ok_odd_6, _, _ = solve_linear_mod_p(A_odd, b_odd, p)
        print(f"  {label:<28} p={p:3d} n={n:3d}: distinct (k+lk+l^2k mod p) = {sorted(orbit_sums_mod_p)} "
              f"(count={len(orbit_sums_mod_p)}); [y,xy] fits 6-pt orbit? {ok_odd_6}")
        res_2_1["glv_orbit_test"].append({
            "label": label, "p": p, "n": n, "orbit_sums_mod_p": sorted(orbit_sums_mod_p),
            "pure_odd_S2_fits_6pt_orbit": ok_odd_6,
        })

    return res_2_1


# ---------------------------------------------------------------------------
# Test 2.2 — Fixed Low-Degree Wires in sqrt(n) < B < (n-1)/(S+2)
# ---------------------------------------------------------------------------

def run_test_2_2(curve_suite, anom_suite):
    print("\n" + "=" * 96)
    print("TEST 2.2 — FIXED LOW-DEGREE WIRES (S=2:[x,y], S=3:[x,y,xy]) IN sqrt(n) < B < (n-1)/(S+2)")
    print("=" * 96)
    rows_out = []
    print(f"  {'Curve':<24} {'p':>4} {'n':>4} {'B':>4} {'S':>2} {'M_min':>5} | "
          f"{'n!=p Solv':>10} {'AnomRaw':>8} {'Smart phi':>10}")

    anom_by_p = {rec[1]: rec for rec in anom_suite}
    for label, p, a, b, n, G, pts, pt_to_k in curve_suite:
        _, _, aa, ba, na, Ga, apts, apt_to_k, smart_phi = anom_by_p[p]
        for S in [2, 3]:
            B = max(math.isqrt(n) + 1, int(math.ceil(n ** 0.6)))
            if B > (n - 1) // (S + 2):
                B = (n - 1) // (S + 2)
            # Build strips via balanced general router
            routes = route_general_balanced(pts, B, seed=2200 + p + S)
            aroutes = route_general_balanced(apts, B, seed=2200 + p + S)

            def check_strips(plist, pkmap, rlist, use_smart=None):
                by_j = defaultdict(list)
                for P, j in zip(plist, rlist):
                    by_j[j].append(P)
                solv_cnt = 0
                tot_ge = 0
                min_m = min(len(v) for v in by_j.values())
                for j, sp in by_j.items():
                    if len(sp) < S + 2:
                        continue
                    tot_ge += 1
                    A = []
                    bv = []
                    for P in sp:
                        if use_smart is not None:
                            z = use_smart[P]
                            w = [z, (z * z) % p, (z * z * z) % p][:S]
                        else:
                            x, y = P
                            w = [x, y, (x * y) % p][:S]
                        A.append([1] + w)
                        bv.append(pkmap[P] % p)
                    ok, _, _ = solve_linear_mod_p(A, bv, p)
                    if ok:
                        solv_cnt += 1
                return solv_cnt, tot_ge, min_m

            s_n, t_n, mm = check_strips(pts, pt_to_k, routes)
            s_ar, t_ar, _ = check_strips(apts, apt_to_k, aroutes)
            s_sm, t_sm, _ = check_strips(apts, apt_to_k, aroutes, use_smart=smart_phi)
            print(f"  {label:<24} {p:4d} {n:4d} {B:4d} {S:2d} {mm:5d} | "
                  f"{s_n:>4d}/{t_n:<5d} {s_ar:>3d}/{t_ar:<4d} {s_sm:>4d}/{t_sm:<5d}")
            rows_out.append({
                "label": label, "p": p, "n": n, "B": B, "S": S, "M_min": mm,
                "non_anom_solvable": f"{s_n}/{t_n}",
                "anom_raw_solvable": f"{s_ar}/{t_ar}",
                "anom_smart_solvable": f"{s_sm}/{t_sm}",
            })
    return rows_out


# ---------------------------------------------------------------------------
# Test 2.3 — THE OPTIMIZED-WIRE ERASER: Exact D_min(p, B, S) Scaling Law!
# ---------------------------------------------------------------------------

def build_strips_data(pts, pt_to_k, routes, B: int, phi_rows):
    by_j = [[] for _ in range(B)]
    for idx, j in enumerate(routes):
        by_j[j].append(idx)
    strips = []
    for j in range(B):
        ks_j = [pt_to_k[pts[i]] for i in by_j[j]]
        phis_j = [phi_rows[i] for i in by_j[j]]
        strips.append((ks_j, phis_j))
    return strips


def find_plucker_and_linC_bounds(p: int, n: int, pts, pt_to_k, routes, B: int, S: int,
                                 smart_phi=None, odd_xonly=False, max_D=40):
    """
    Sweep D = 1..max_D:
      - D_plucker_lb: largest D where Plucker system on Lambda^S has nullity == 0
        (or for S=2, nullity in {1,2} with min_skew_rank > 2!), so D_min >= D_plucker_lb + 1
        is a 100% RIGOROUS UNCONDITIONAL PROOF!
        We report D_plucker_min = D_plucker_lb + 1 (the minimum D NOT ruled out by Plucker!).
      - For S = 1: D_min == D_plucker_min EXACTLY (zero relaxation gap!).
      - D_linC: smallest D where a random-C 1-shot linear solve succeeds (100% CONSTRUCTIVE UPPER BOUND!).
      - D_grass: theoretical Schubert/Grassmannian intersection threshold!
    """
    # Compute exact single-strip & Grassmannian formulas
    M_counts = [0] * B
    for j in routes:
        M_counts[j] += 1
    M_max = max(M_counts)

    if smart_phi is not None:
        # In Smart phi-coordinate, dim = D (univariate)
        D_grass = 1
    elif odd_xonly:
        # Pure y-odd B(x) has dim = D, each strip has U_j = M_j / 2 distinct x-values (U_j - S eqs)
        # Wait: let's track dim(D) = D directly
        U_tot = (n - 1) // 2
        # Parameters: S*(D - S) + B*S >= U_tot -> D >= S + (U_tot - B*S)/S
        D_grass = max(S, int(math.ceil(S + (U_tot - B * S) / S)))
    else:
        # Full V_D / 1 has d = 3*D - 1.
        # Free params: S*(d - S) + B*(S + 1) >= n - 1 -> d >= S + (n - 1 - B*(S+1))/S
        d_req = S + (n - 1 - B * (S + 1)) / S
        D_grass = max(1, int(math.ceil((d_req + 1) / 3.0)))

    # 1. Exact Plucker binary/linear scan for D_plucker_min
    D_plucker_min = None
    plucker_trace = []
    for D in range(1, max_D + 1):
        if odd_xonly:
            # Keep only 1 point per x (y_even) since y-odd handles -P identically!
            seen_x = set()
            sub_pts = []
            sub_routes = []
            for P, j in zip(pts, routes):
                if P[0] not in seen_x:
                    seen_x.add(P[0])
                    sub_pts.append(P)
                    sub_routes.append(j)
            # For x-only odd part, c_{j,0} = n/2 is ALREADY KNOWN, so equation is
            # sum c_{j,r} (y B_r(x)) = k(x,y) - n/2 (NO constant shift c_{j,0}!)
            # To reuse the same Plucker code cleanly, add a dummy anchor point with phi=0, k=n/2!
            phi_rows, d = eval_odd_basis_xonly(sub_pts, p, D)
            n_half = (n * mod_inv(2, p)) % p
            by_j = [[] for _ in range(B)]
            for idx, j in enumerate(sub_routes):
                by_j[j].append(idx)
            strips = []
            for j in range(B):
                ks_j = [n_half] + [pt_to_k[sub_pts[i]] % p for i in by_j[j]]
                phis_j = [[0] * d] + [phi_rows[i] for i in by_j[j]]
                strips.append((ks_j, phis_j))
        else:
            phi_rows, d = eval_basis_VD_mod_const(pts, p, D, smart_phi=smart_phi)
            strips = build_strips_data(pts, pt_to_k, routes, B, phi_rows)

        if d < S:
            continue
        # Cap huge Plucker matrices (C(d, S) <= 6000)
        ncols = math.comb(d, S)
        if ncols > 6000:
            break
        res = run_plucker_c(p, S, d, strips, mode="plucker")
        plucker_trace.append({
            "D": D, "d": d, "nrows": res["nrows"], "ncols": res["ncols"],
            "rank": res["rank"], "nullity": res["nullity"],
            "min_skew_rank": res["min_skew_rank"],
        })
        ruled_out = (res["nullity"] == 0) or (
            S == 2 and res["nullity"] in (1, 2) and res["min_skew_rank"] > 2
        )
        if not ruled_out:
            D_plucker_min = D
            break

    # 2. Constructive Random-C Linear Upper Bound D_linC
    D_linC = None
    D_linC_start = max(1, (D_plucker_min or 1))
    if smart_phi is not None:
        D_linC = 1
    else:
        for D in range(D_linC_start, max_D + 5):
            if odd_xonly:
                seen_x = set()
                sub_pts = []
                sub_routes = []
                for P, j in zip(pts, routes):
                    if P[0] not in seen_x:
                        seen_x.add(P[0])
                        sub_pts.append(P)
                        sub_routes.append(j)
                phi_rows, d = eval_odd_basis_xonly(sub_pts, p, D)
                n_half = (n * mod_inv(2, p)) % p
                by_j = [[] for _ in range(B)]
                for idx, j in enumerate(sub_routes):
                    by_j[j].append(idx)
                strips = []
                for j in range(B):
                    ks_j = [n_half] + [pt_to_k[sub_pts[i]] % p for i in by_j[j]]
                    phis_j = [[0] * d] + [phi_rows[i] for i in by_j[j]]
                    strips.append((ks_j, phis_j))
                total_eqs = (n - 1) // 2
            else:
                phi_rows, d = eval_basis_VD_mod_const(pts, p, D)
                strips = build_strips_data(pts, pt_to_k, routes, B, phi_rows)
                total_eqs = (n - 1) - B
            # Wait: check both below and at S*d >= total_eqs!
            # Below S*d == total_eqs (when deficit = total_eqs - S*d <= 2), try 400 random C's!
            deficit = total_eqs - S * d
            if deficit > 3:
                continue
            trials = 20 if deficit <= 0 else (400 if deficit == 1 else 800)
            rc = run_plucker_c(p, S, d, strips, mode="randc", trials=trials, seed=9000 + p + D)
            if rc["solved"] == 1:
                D_linC = D
                break

    return {
        "M_max": M_max,
        "D_single_strip": max(1, int(math.ceil(M_max / 3.0))) if not odd_xonly else max(1, M_max // 2),
        "D_plucker_min": D_plucker_min,
        "D_grass": D_grass,
        "D_linC": D_linC,
        "plucker_boundary": plucker_trace[-2:] if len(plucker_trace) >= 2 else plucker_trace,
    }


def run_test_2_3(opt_curves, anom_by_p):
    print("\n" + "=" * 96)
    print("TEST 2.3 — OPTIMIZED SHARED WIRES D_min(p, B, S): EXACT PLUCKER LB vs GRASSMANNIAN vs CONSTRUCTIVE UB")
    print("=" * 96)
    results = {"S1_exact": [], "S2_main": [], "S2_Bsweep": [], "S3_probe": [], "xonly_odd_S1_S2": []}

    # ------------------------------------------------------------------
    # 2.3A: S = 1 EXACT D_min (ZERO relaxation gap!) across p = 43..619
    # ------------------------------------------------------------------
    print("\n  [2.3A] EXACT S = 1 (Varying Slope c_{j,1} + Offset c_{j,0} on B = ceil(n^0.6) Strips — ZERO GAP!)")
    print(f"  {'Curve':<22} {'p':>4} {'n':>4} {'B':>3} | {'D_single':>8} {'EXACT D_min':>11} "
          f"{'(n-2B)/3':>9} {'AnomRaw D':>10} {'Smart D':>8}")
    for label, p, a, b, n, G, pts, pt_to_k in opt_curves:
        B = int(math.ceil(n ** 0.6))
        routes = route_general_balanced(pts, B, seed=2301 + p)
        max_D = (n // 3) + 5
        st = find_plucker_and_linC_bounds(p, n, pts, pt_to_k, routes, B, S=1, max_D=max_D)
        # Matched anomalous curve on exact same p (if available)
        d_anom_raw = None
        d_smart = None
        if p in anom_by_p:
            _, _, _, _, na, _, apts, apt_to_k, sphi = anom_by_p[p]
            Ba = int(math.ceil(na ** 0.6))
            aroutes = route_general_balanced(apts, Ba, seed=2301 + p)
            st_ar = find_plucker_and_linC_bounds(p, na, apts, apt_to_k, aroutes, Ba, S=1, max_D=(na // 3) + 5)
            st_sm = find_plucker_and_linC_bounds(p, na, apts, apt_to_k, aroutes, Ba, S=1, smart_phi=sphi, max_D=5)
            d_anom_raw = st_ar["D_plucker_min"]
            d_smart = st_sm["D_plucker_min"]
        pred = (n - 2 * B) / 3.0
        print(f"  {label:<22} {p:4d} {n:4d} {B:3d} | {st['D_single_strip']:8d} {st['D_plucker_min']:11d} "
              f"{pred:9.2f} {str(d_anom_raw):>10} {str(d_smart):>8}")
        results["S1_exact"].append({
            "label": label, "p": p, "n": n, "B": B,
            "D_single": st["D_single_strip"],
            "D_min_exact": st["D_plucker_min"],
            "D_linC": st["D_linC"],
            "pred_n_sub_2B_div3": pred,
            "anom_raw_D_min": d_anom_raw,
            "anom_smart_D_min": d_smart,
        })

    # ------------------------------------------------------------------
    # 2.3B: S = 2 Optimized Wires w_1, w_2 at B = ceil(n^0.6) across p = 43, 103, 199, 307!
    # ------------------------------------------------------------------
    print("\n  [2.3B] OPTIMIZED S = 2 SHARED WIRES at B = ceil(n^0.6): Rigorous Plucker LB vs Grassmannian vs Constructive UB")
    print(f"  {'Curve':<22} {'p':>4} {'n':>4} {'B':>3} | {'D_sng':>5} {'D_plk>=':>7} {'n/(3√B)':>8} "
          f"{'D_grass':>7} {'D_linC<=':>8} {'n/(3BS)':>8} | {'Smart':>5}")
    s2_curves = [c for c in opt_curves if c[1] in (43, 103, 199, 307)]
    for label, p, a, b, n, G, pts, pt_to_k in s2_curves:
        B = int(math.ceil(n ** 0.6))
        routes = route_general_balanced(pts, B, seed=2302 + p)
        max_D = (n // 5) + 8
        st = find_plucker_and_linC_bounds(p, n, pts, pt_to_k, routes, B, S=2, max_D=max_D)
        d_smart = None
        d_anom_plk = None
        if p in anom_by_p:
            _, _, _, _, na, _, apts, apt_to_k, sphi = anom_by_p[p]
            Ba = int(math.ceil(na ** 0.6))
            aroutes = route_general_balanced(apts, Ba, seed=2302 + p)
            st_sm = find_plucker_and_linC_bounds(p, na, apts, apt_to_k, aroutes, Ba, S=2, smart_phi=sphi, max_D=4)
            d_smart = st_sm["D_plucker_min"]
            if p <= 199:
                st_ar = find_plucker_and_linC_bounds(p, na, apts, apt_to_k, aroutes, Ba, S=2, max_D=(na // 5) + 6)
                d_anom_plk = st_ar["D_plucker_min"]
        pred_plk = n / (3.0 * math.sqrt(B))
        pred_nbs = n / (3.0 * B * 2.0)
        print(f"  {label:<22} {p:4d} {n:4d} {B:3d} | {st['D_single_strip']:5d} {str(st['D_plucker_min']):>7} "
              f"{pred_plk:8.2f} {st['D_grass']:7d} {str(st['D_linC']):>8} {pred_nbs:8.2f} | {str(d_smart):>5}")
        results["S2_main"].append({
            "label": label, "p": p, "n": n, "B": B,
            **st,
            "pred_plucker_n_div_3sqrtB": pred_plk,
            "pred_n_div_3BS": pred_nbs,
            "anom_raw_D_plucker": d_anom_plk,
            "anom_smart_D_plucker": d_smart,
        })

    # ------------------------------------------------------------------
    # 2.3C: B-Sweep at p = 103 (n = 97) and p = 199 (n = 197) for S = 2!
    # ------------------------------------------------------------------
    print("\n  [2.3C] S = 2 B-SWEEP FROM B = ceil(sqrt(n)) TO B = floor((n-1)/4): Scaling Law of D_min(n, B, S=2)")
    print(f"  {'Curve':<18} {'B':>3} {'M_avg':>6} | {'D_sng':>5} {'D_plk>=':>7} {'n/(3√B)':>8} "
          f"{'D_grass':>7} {'D_linC<=':>8} {'B*S*D_plk/n':>11}")
    for target_p, target_n, B_list in [
        (103, 97, [10, 12, 14, 16, 19, 22, 24]),
        (199, 197, [15, 18, 22, 24, 30, 36, 44]),
    ]:
        rec_c = next(c for c in opt_curves if c[1] == target_p and c[4] == target_n)
        label, p, a, b, n, G, pts, pt_to_k = rec_c
        for B in B_list:
            routes = route_general_balanced(pts, B, seed=2303 + p + B)
            st = find_plucker_and_linC_bounds(p, n, pts, pt_to_k, routes, B, S=2, max_D=(n // 5) + 8)
            dplk = st["D_plucker_min"]
            bsd = (B * 2 * dplk) / n if dplk is not None else 0.0
            print(f"  {label:<18} {B:3d} {(n-1)/B:6.2f} | {st['D_single_strip']:5d} {str(dplk):>7} "
                  f"{n/(3*math.sqrt(B)):8.2f} {st['D_grass']:7d} {str(st['D_linC']):>8} {bsd:11.3f}")
            results["S2_Bsweep"].append({
                "label": label, "p": p, "n": n, "B": B, "M_avg": (n - 1) / B,
                **st, "B_S_Dplk_over_n": bsd,
            })

    # ------------------------------------------------------------------
    # 2.3D: S = 3 Optimized Wires Probe on p = 103 (n = 97) & p = 43 (n = 31)
    # ------------------------------------------------------------------
    print("\n  [2.3D] S = 3 OPTIMIZED WIRES PROBE (Lambda^3 Plucker LB vs Grassmannian vs Constructive UB)")
    print(f"  {'Curve':<18} {'B':>3} {'M_avg':>6} | {'D_sng':>5} {'D_plk>=':>7} {'n/(3B^(2/3))':>12} "
          f"{'D_grass':>7} {'D_linC<=':>8}")
    for target_p, target_n, B_list in [(43, 31, [4, 5]), (103, 97, [10, 12, 15])]:
        rec_c = next(c for c in opt_curves if c[1] == target_p and c[4] == target_n)
        label, p, a, b, n, G, pts, pt_to_k = rec_c
        for B in B_list:
            routes = route_general_balanced(pts, B, seed=2304 + p + B)
            st = find_plucker_and_linC_bounds(p, n, pts, pt_to_k, routes, B, S=3, max_D=15)
            pred3 = n / (3.0 * (B ** (2.0 / 3.0)))
            print(f"  {label:<18} {B:3d} {(n-1)/B:6.2f} | {st['D_single_strip']:5d} {str(st['D_plucker_min']):>7} "
                  f"{pred3:12.2f} {st['D_grass']:7d} {str(st['D_linC']):>8}")
            results["S3_probe"].append({
                "label": label, "p": p, "n": n, "B": B, **st, "pred_plucker_S3": pred3,
            })

    # ------------------------------------------------------------------
    # 2.3E: x-Only Router Pure-Odd Odd-Part Amplification (3x Higher D_min!)
    # ------------------------------------------------------------------
    print("\n  [2.3E] x-ONLY ROUTER PURE-ODD B(x) AMPLIFICATION (dim=D instead of 3D-1 -> ~2.5-3x HIGHER D_min!)")
    print(f"  {'Curve':<18} {'S':>2} {'B':>3} | {'Gen D_plk>=':>11} {'xOnlyOdd D_plk>=':>16} "
          f"{'xOnlyOdd D_grass':>16} {'xOnlyOdd D_linC<=':>18}")
    for target_p, target_n in [(103, 97), (199, 197)]:
        rec_c = next(c for c in opt_curves if c[1] == target_p and c[4] == target_n)
        label, p, a, b, n, G, pts, pt_to_k = rec_c
        B = int(math.ceil(n ** 0.6))
        routes_gen = route_general_balanced(pts, B, seed=2305 + p)
        routes_x = route_x_balanced(pts, B)
        for S in [1, 2]:
            st_g = find_plucker_and_linC_bounds(p, n, pts, pt_to_k, routes_gen, B, S=S, max_D=(n // 2) + 5)
            st_x = find_plucker_and_linC_bounds(
                p, n, pts, pt_to_k, routes_x, B, S=S, odd_xonly=True, max_D=(n // 2) + 5
            )
            print(f"  {label:<18} {S:2d} {B:3d} | {str(st_g['D_plucker_min']):>11} "
                  f"{str(st_x['D_plucker_min']):>16} {st_x['D_grass']:16d} {str(st_x['D_linC']):>18}")
            results["xonly_odd_S1_S2"].append({
                "label": label, "p": p, "n": n, "S": S, "B": B,
                "gen_D_plk": st_g["D_plucker_min"],
                "xonly_odd_D_plk": st_x["D_plucker_min"],
                "xonly_odd_D_grass": st_x["D_grass"],
                "xonly_odd_D_linC": st_x["D_linC"],
            })

    return results


def main():
    t0 = time.time()
    ensure_c_bin()

    # Build exact curve suites on p in {103, 199, 307, 439, 619} + p=43 calibration
    curve_specs = [
        ("p103_j0_n97", 103, 0, 5, 97),
        ("p199_gen_n197", 199, 1, 3, 197),
        ("p199_j0_n211", 199, 0, 3, 211),
        ("p307_j0_sub109", 307, 0, 7, 109),
        ("p307_gen_n283", 307, 1, 22, 283),
        ("p439_j0_sub151", 439, 0, 11, 151),
        ("p439_gen_n431", 439, 1, 9, 431),
        ("p619_j0_n571", 619, 0, 10, 571),
    ]
    curve_suite = []
    for label, p, a, b, n in curve_specs:
        G, pts, pt_to_k = enumerate_subgroup(p, a, b, n)
        curve_suite.append((label, p, a, b, n, G, pts, pt_to_k))

    # Add p=43 calibration curve for Test 2.3
    G43, pts43, pk43 = enumerate_subgroup(43, 0, 7, 31)
    opt_curves = [("p43_j0_n31", 43, 0, 7, 31, G43, pts43, pk43)] + [
        c for c in curve_suite if c[4] < c[1]  # strictly n < p (zero mod-p k wrap!)
    ]

    # Matched real anomalous n = p curves on EXACT SAME p in {103, 199, 307, 439, 619} + p=43
    anom_specs = [
        ("anom_p43", 43, 1, 21),   # let's find dynamically for p=43 if needed
        ("anom_p103", 103, 1, 4),
        ("anom_p199", 199, 1, 101),
        ("anom_p307", 307, 2, 27),
        ("anom_p439", 439, 1, 114),
        ("anom_p619", 619, 1, 97),
    ]
    # Find p=43 anomalous cleanly
    for aa in range(0, 10):
        found = False
        for bb in range(1, 43):
            if (4 * aa**3 + 27 * bb**2) % 43 != 0 and curve_order(43, aa, bb) == 43:
                anom_specs[0] = ("anom_p43", 43, aa, bb)
                found = True
                break
        if found:
            break

    anom_suite = []
    anom_by_p = {}
    for label, p, a, b in anom_specs:
        assert curve_order(p, a, b) == p
        G, pts, pt_to_k = enumerate_subgroup(p, a, b, p)
        sphi, _ = smart_lift_phi(p, a, b, G, pts)
        rec = (label, p, a, b, p, G, pts, pt_to_k, sphi)
        if p >= 103:
            anom_suite.append(rec)
        anom_by_p[p] = rec

    # j=0 anomalous GLV controls
    j0_anom_suite = []
    for p, b in [(61, 2), (127, 3), (271, 12)]:
        assert curve_order(p, 0, b) == p
        G, pts, pt_to_k = enumerate_subgroup(p, 0, b, p)
        j0_anom_suite.append((f"p{p}_b{b}", p, b, p, G, pts, pt_to_k))

    r21 = run_test_2_1(curve_suite, anom_suite, j0_anom_suite)
    r22 = run_test_2_2(curve_suite, anom_suite)
    r23 = run_test_2_3(opt_curves, anom_by_p)

    out = {
        "test_2_1": r21,
        "test_2_2": r22,
        "test_2_3": r23,
        "elapsed_s": time.time() - t0,
    }
    out_path = os.path.join(os.path.dirname(__file__), "exp2_results.json")
    with open(out_path, "w") as fp:
        json.dump(out, fp, indent=2)
    print(f"\nSaved {out_path} in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
