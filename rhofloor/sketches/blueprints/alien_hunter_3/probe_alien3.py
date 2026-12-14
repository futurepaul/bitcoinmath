"""Alien Hunter #3 ("STEAL FIRE FROM THE GODS") — Pure-Stdlib Python 3 Testbed.

Tests five completely foreign pure-mathematics / mathematical-physics engines
translated literally onto Boolean functions f : F_2^n -> F_2 and fan-out circuits:

  Pantheon 1: Operator Algebras & Popa Deformation-Rigidity (II_1 Factors)
  Pantheon 2: Symplectic Topology, Gromov Nonsqueezing & Marsden-Weinstein Reduction
  Pantheon 3: Knot Theory, Khovanov-Frobenius Homology & Clifford-Flat Buildings
  Pantheon 4: Quantum Many-Body Physics (Magic, Kitaev-Preskill I_3, Nielsen Curvature)
  Pantheon 5: Voiculescu Free Probability & Random Matrix Floquet Chaos

Run pinned to Core 3 with warnings as errors:
    taskset -c 3 python3 -W error -B probe_alien3.py
"""
from itertools import combinations
import math
import random
import time


# =============================================================================
# Core Pure-Stdlib Linear Algebra & Boolean Primitives
# =============================================================================

def sym_eigvals(mat):
    """Exact eigenvalues of a real symmetric matrix (Householder + implicit QL)."""
    n = len(mat)
    if n == 0:
        return []
    if n == 1:
        return [float(mat[0][0])]
    a = [[float(mat[i][j]) for j in range(n)] for i in range(n)]
    d = [0.0] * n
    e = [0.0] * n

    for i in range(n - 1, 0, -1):
        l_idx = i - 1
        h = 0.0
        scale = 0.0
        if l_idx > 0:
            for k in range(l_idx + 1):
                scale += abs(a[i][k])
            if scale == 0.0:
                e[i] = a[i][l_idx]
            else:
                for k in range(l_idx + 1):
                    a[i][k] /= scale
                    h += a[i][k] * a[i][k]
                f = a[i][l_idx]
                g = -math.sqrt(h) if f >= 0.0 else math.sqrt(h)
                e[i] = scale * g
                h -= f * g
                a[i][l_idx] = f - g
                f = 0.0
                for j in range(l_idx + 1):
                    g = 0.0
                    for k in range(j + 1):
                        g += a[j][k] * a[i][k]
                    for k in range(j + 1, l_idx + 1):
                        g += a[k][j] * a[i][k]
                    e[j] = g / h
                    f += e[j] * a[i][j]
                hh = f / (h + h)
                for j in range(l_idx + 1):
                    f = a[i][j]
                    g = e[j] - hh * f
                    e[j] = g
                    for k in range(j + 1):
                        a[j][k] -= f * e[k] + g * a[i][k]
        else:
            e[i] = a[i][l_idx]
        d[i] = h

    e[0] = 0.0
    for i in range(n):
        d[i] = a[i][i]
    for i in range(1, n):
        e[i - 1] = e[i]
    e[n - 1] = 0.0

    norm_scale = (
        max((abs(x) for x in d), default=0.0)
        + max((abs(x) for x in e), default=0.0)
        + 1e-30
    )

    for l_idx in range(n):
        iters = 0
        while True:
            m = l_idx
            while m < n - 1:
                dd = abs(d[m]) + abs(d[m + 1])
                if abs(e[m]) <= 1e-14 * (dd + 1e-3 * norm_scale):
                    e[m] = 0.0
                    break
                m += 1
            if m == l_idx:
                break
            iters += 1
            if iters > 200:
                raise RuntimeError("Implicit QL did not converge")
            g = (d[l_idx + 1] - d[l_idx]) / (2.0 * e[l_idx])
            r = math.hypot(g, 1.0)
            g = d[m] - d[l_idx] + e[l_idx] / (g + math.copysign(r, g))
            s = 1.0
            c = 1.0
            p = 0.0
            for i in range(m - 1, l_idx - 1, -1):
                f = s * e[i]
                b = c * e[i]
                r = math.hypot(f, g)
                e[i + 1] = r
                if r == 0.0:
                    d[i + 1] -= p
                    e[m] = 0.0
                    break
                s = f / r
                c = g / r
                g = d[i + 1] - p
                r = (d[i] - g) * s + 2.0 * c * b
                p = s * r
                d[i + 1] = g + p
                g = c * r - b
            else:
                d[l_idx] -= p
                e[l_idx] = g
                e[m] = 0.0
    d.sort()
    return d


def fwht(vec):
    """Unnormalized Fast Walsh-Hadamard Transform."""
    a = list(vec)
    n = len(a)
    h = 1
    while h < n:
        step = h << 1
        for i in range(0, n, step):
            for j in range(i, i + h):
                u = a[j]
                v = a[j + h]
                a[j] = u + v
                a[j + h] = u - v
        h = step
    return a


def anf_degree(tt, n):
    """Exact algebraic degree over GF(2) via Mobius transform."""
    a = list(tt)
    size = 1 << n
    for bit in range(n):
        step = 1 << bit
        for i in range(size):
            if i & step:
                a[i] ^= a[i ^ step]
    deg = 0
    for mask, coeff in enumerate(a):
        if coeff:
            w = mask.bit_count()
            if w > deg:
                deg = w
    return deg


def gf2_rank_int(rows):
    """Exact GF(2) rank of a list of Python integer bitmasks."""
    basis = {}
    for r in rows:
        x = r
        while x:
            msb = x.bit_length() - 1
            b = basis.get(msb)
            if b is None:
                basis[msb] = x
                break
            x ^= b
    return len(basis)


def random_gln(n, rng):
    """Sample a uniformly random invertible n x n binary matrix as row masks."""
    while True:
        rows = [rng.randrange(1, 1 << n) for _ in range(n)]
        if gf2_rank_int(rows) == n:
            return rows


def apply_gln_tt(tt, n, mat_rows):
    """Evaluate f(M x) for an invertible binary matrix M."""
    size = 1 << n
    out = [0] * size
    for x in range(size):
        y = 0
        for i in range(n):
            if (x & mat_rows[i]).bit_count() & 1:
                y |= 1 << i
        out[x] = tt[y]
    return out


# =============================================================================
# Boolean Function Benchmarks & Unrestricted Fan-Out DAG Generators
# =============================================================================

def gf_pow_table(n, exp):
    """LSB of x^exp over GF(2^n) (0 -> 0) with standard primitive polynomial."""
    polys = {4: 0b10011, 5: 0b100101, 6: 0b1000011, 7: 0b10000011}
    poly = polys[n]
    size = 1 << n

    def mul(a, b):
        res = 0
        for _ in range(n):
            if b & 1:
                res ^= a
            b >>= 1
            a <<= 1
            if a & size:
                a ^= poly
        return res

    def pow_gf(a, e):
        res = 1
        base = a
        while e:
            if e & 1:
                res = mul(res, base)
            base = mul(base, base)
            e >>= 1
        return res

    tt = [0] * size
    for x in range(1, size):
        tt[x] = pow_gf(x, exp) & 1
    return tt


def gf_inv_table(n):
    """LSB of x^{-1} = x^{2^n - 2} in GF(2^n)."""
    return gf_pow_table(n, (1 << n) - 2)


def make_fanout_mc_circuit(n, num_ands, seed):
    """Explicit heavy-fan-out DAG with <= num_ands AND gates and dense XOR mixing."""
    rng = random.Random(seed)
    size = 1 << n
    wires = [[(x >> i) & 1 for x in range(size)] for i in range(n)]
    const1 = [1] * size

    def random_lin(wlist, force_last=False):
        out = list(const1) if rng.random() < 0.3 else [0] * size
        k = len(wlist)
        chosen = False
        for idx, w in enumerate(wlist):
            use = True if (force_last and idx == k - 1) else (rng.random() < 0.55)
            if use:
                chosen = True
                for x in range(size):
                    out[x] ^= w[x]
        if not chosen:
            w = wlist[rng.randrange(k)]
            for x in range(size):
                out[x] ^= w[x]
        return out

    for g in range(num_ands):
        u = random_lin(wires, force_last=(g > 0))
        v = random_lin(wires, force_last=(g >= 2))
        wires.append([u[x] & v[x] for x in range(size)])

    out = list(wires[-1])
    for w in wires[:-1]:
        if rng.random() < 0.4:
            for x in range(size):
                out[x] ^= w[x]
    return out


def make_unrestricted_mc_dag(n, num_ands, rng):
    """Unrestricted multiplicative-complexity DAG with <= num_ands AND gates."""
    size = 1 << n
    wires = [[(x >> i) & 1 for x in range(size)] for i in range(n)]
    for _ in range(num_ands):
        k = len(wires)
        m1 = rng.randrange(1, 1 << k)
        m2 = rng.randrange(1, 1 << k)
        c1 = rng.randrange(2)
        c2 = rng.randrange(2)
        u = [c1] * size
        v = [c2] * size
        for idx in range(k):
            if (m1 >> idx) & 1:
                w = wires[idx]
                for x in range(size):
                    u[x] ^= w[x]
            if (m2 >> idx) & 1:
                w = wires[idx]
                for x in range(size):
                    v[x] ^= w[x]
        wires.append([u[x] & v[x] for x in range(size)])
    k = len(wires)
    mo = rng.randrange(1 << n, 1 << k) if num_ands > 0 else rng.randrange(1, 1 << k)
    out = [0] * size
    for idx in range(k):
        if (mo >> idx) & 1:
            w = wires[idx]
            for x in range(size):
                out[x] ^= w[x]
    return out


def make_benchmark(n):
    """Build standard suite of easy, adversarial fan-out, and hard functions."""
    size = 1 << n
    funcs = {}
    funcs["LIN_PARITY"] = [x.bit_count() & 1 for x in range(size)]
    funcs["AND_2"] = [1 if (x & 3) == 3 else 0 for x in range(size)]
    funcs["QUAD_MAX"] = [
        sum(((x >> (2 * i)) & 1) & ((x >> (2 * i + 1)) & 1) for i in range(n // 2)) & 1
        for x in range(size)
    ]
    funcs["AND_N"] = [1 if x == size - 1 else 0 for x in range(size)]
    for s in (2, 3, 4):
        best_tt = None
        best_deg = -1
        for seed in range(100 * s, 100 * s + 30):
            cand = make_fanout_mc_circuit(n, s, seed)
            d = anf_degree(cand, n)
            wt = sum(cand)
            if d > best_deg and size // 6 <= wt <= 5 * size // 6:
                best_deg = d
                best_tt = cand
        funcs[f"FANOUT_MC{s}"] = best_tt
    funcs["MAJ_N"] = [1 if x.bit_count() * 2 >= n else 0 for x in range(size)]
    funcs["MOD3_N"] = [1 if (x.bit_count() % 3) == 0 else 0 for x in range(size)]
    funcs["EXACT_2"] = [1 if x.bit_count() == 2 else 0 for x in range(size)]
    if n == 6:
        edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
        tris = [(0, 1, 3), (0, 2, 4), (1, 2, 5), (3, 4, 5)]
        funcs["TRI_K4"] = [
            1 if any(((x >> a) & 1) and ((x >> b) & 1) and ((x >> c) & 1) for a, b, c in tris) else 0
            for x in range(size)
        ]
        conn = []
        for x in range(size):
            adj = [0, 0, 0, 0]
            for idx, (u, v) in enumerate(edges):
                if (x >> idx) & 1:
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
            vis = 1
            stack = [0]
            while stack:
                u = stack.pop()
                for v in range(4):
                    if (adj[u] & (1 << v)) and not (vis & (1 << v)):
                        vis |= 1 << v
                        stack.append(v)
            conn.append(1 if vis == 15 else 0)
        funcs["CONN_K4"] = conn
    funcs["GF_INV"] = gf_inv_table(n)
    rng = random.Random(20261214 + n)
    funcs["RAND_1"] = [rng.randint(0, 1) for _ in range(size)]
    funcs["RAND_2"] = [rng.randint(0, 1) for _ in range(size)]
    return funcs


# =============================================================================
# PANTHEON 1: Operator Algebras & Popa Deformation-Rigidity
# =============================================================================

def popa_bimodule_spectral_gap(tt, n):
    """Mean ground-state energy E_0(d) of Popa's commutator Schrodinger operator
    L_Q + 2 * 1_{Delta_d f = 1} across shift fibers d != 0."""
    size = 1 << n
    base = [[0.0] * size for _ in range(size)]
    for x in range(size):
        base[x][x] = float(n)
        for i in range(n):
            base[x][x ^ (1 << i)] = -1.0

    if n <= 5:
        ds = list(range(1, size))
    elif n == 6:
        ds = [1 << i for i in range(n)]
        rng = random.Random(101 + n)
        rest = [d for d in range(1, size) if d not in ds]
        ds.extend(rng.sample(rest, 12))
    else:
        ds = [1 << i for i in range(n)]
        rng = random.Random(101 + n)
        rest = [d for d in range(1, size) if d not in ds]
        ds.extend(rng.sample(rest, 5))

    energies = []
    for d in ds:
        mat = [row[:] for row in base]
        for x in range(size):
            if tt[x] ^ tt[x ^ d]:
                mat[x][x] += 2.0
        energies.append(sym_eigvals(mat)[0])
    return sum(energies) / len(energies)


def reduced_purity(tt, n, subset_mask):
    """Exact subsystem purity Tr(rho_S^2) = 2^{|bar{S}|} * Popa Int(B_f < M_S x I)."""
    size = 1 << n
    s_bits = [i for i in range(n) if (subset_mask >> i) & 1]
    c_bits = [i for i in range(n) if not ((subset_mask >> i) & 1)]
    dim_s = 1 << len(s_bits)
    dim_c = 1 << len(c_bits)
    if dim_s <= dim_c:
        mat = [[0] * dim_c for _ in range(dim_s)]
        for x in range(size):
            si = 0
            for k, b in enumerate(s_bits):
                if (x >> b) & 1:
                    si |= 1 << k
            ci = 0
            for k, b in enumerate(c_bits):
                if (x >> b) & 1:
                    ci |= 1 << k
            mat[si][ci] = -1 if tt[x] else 1
        d1, d2 = dim_s, dim_c
    else:
        mat = [[0] * dim_s for _ in range(dim_c)]
        for x in range(size):
            si = 0
            for k, b in enumerate(s_bits):
                if (x >> b) & 1:
                    si |= 1 << k
            ci = 0
            for k, b in enumerate(c_bits):
                if (x >> b) & 1:
                    ci |= 1 << k
            mat[ci][si] = -1 if tt[x] else 1
        d1, d2 = dim_c, dim_s

    rho = [[0.0] * d1 for _ in range(d1)]
    inv_n = 1.0 / size
    purity = 0.0
    for i in range(d1):
        row_i = mat[i]
        for j in range(i, d1):
            row_j = mat[j]
            dot = 0
            for k in range(d2):
                dot += row_i[k] * row_j[k]
            val = dot * inv_n
            rho[i][j] = val
            rho[j][i] = val
            purity += val * val if i == j else 2.0 * val * val
    return purity, rho


def popa_primeness_sampled(tt, n, trials=35):
    """Popa Primeness over nontrivial bipartitions 2 <= |S| <= floor(n/2) under GL_n."""
    rng = random.Random(777 + n)
    best_p = 0.0
    for mask in range(1, 1 << n):
        w = mask.bit_count()
        if 2 <= w <= n // 2:
            p, _ = reduced_purity(tt, n, mask)
            if p > best_p:
                best_p = p
    cuts = [((1 << k) - 1) for k in range(2, n // 2 + 1)]
    for _ in range(trials):
        mat = random_gln(n, rng)
        tt_m = apply_gln_tt(tt, n, mat)
        for cm in cuts:
            p, _ = reduced_purity(tt_m, n, cm)
            if p > best_p:
                best_p = p
    return 1.0 - best_p


def greedy_gln_popa_primeness(tt, n, restarts=6):
    """Hill-climbed GL_n-optimized Popa Primeness on balanced cut |S| = floor(n/2)."""
    rng = random.Random(888 + n)
    cut_mask = (1 << (n // 2)) - 1
    best_p = 0.0
    for _ in range(restarts):
        mat = random_gln(n, rng)
        cur_p, _ = reduced_purity(apply_gln_tt(tt, n, mat), n, cut_mask)
        improved = True
        steps = 0
        while improved and steps < 20:
            improved = False
            steps += 1
            for i in range(n):
                for j in range(n):
                    if i == j:
                        continue
                    mat2 = list(mat)
                    mat2[i] ^= mat2[j]
                    p2, _ = reduced_purity(apply_gln_tt(tt, n, mat2), n, cut_mask)
                    if p2 > cur_p + 1e-9:
                        mat = mat2
                        cur_p = p2
                        improved = True
                        break
                if improved:
                    break
        if cur_p > best_p:
            best_p = cur_p
    return 1.0 - best_p


# =============================================================================
# PANTHEON 2: Symplectic Topology, Gromov Nonsqueezing & Marsden-Weinstein
# =============================================================================

def pauli_ambiguity_sq(tt, n):
    """Exact |Xi_f(a, b)|^2 for all (a, b) in F_2^{2n} via FWHT."""
    size = 1 << n
    inv_sq = 1.0 / (size * size)
    table = []
    for a in range(size):
        vec = [-1 if (tt[x] ^ tt[x ^ a]) else 1 for x in range(size)]
        w = fwht(vec)
        table.append([v * v * inv_sq for v in w])
    return table


def gromov_symplectic_suite(tt, n, compute_q4=True):
    """Compute:
      - c_gromov_mw: Marsden-Weinstein symplectic-quotient Gromov Nonsqueezing capacity
      - c_gromov_raw: raw (unreduced) Gromov Nonsqueezing capacity
      - q4_symp: 4-point symplectic quadrilateral curvature
      - d3_symp: 3-point symplectic triangle holonomy (proved == 0 for all real states)
      - m2: 2-Stabilizer Renyi Entropy
      - red_n: reduced symplectic qubit dimension n - dim(Stab)
    """
    size = 1 << n
    tab = pauli_ambiguity_sq(tt, n)
    stab = set()
    pts_all = []
    sum4 = 0.0
    for a in range(size):
        row = tab[a]
        for b in range(size):
            val = row[b]
            sum4 += val * val
            if a == 0 and b == 0:
                continue
            if val > 1.0 - 1e-9:
                stab.add((a, b))
            if val > 1e-12:
                pts_all.append((val, a, b))

    m2 = -math.log2(max(sum4 / size, 1e-30))
    stab_dim = round(math.log2(len(stab) + 1))
    red_n = n - stab_dim
    pts_all.sort(reverse=True)
    pts_mw = [(v, a, b) for (v, a, b) in pts_all if (a, b) not in stab]

    def max_bloch_cap(pts_list):
        if not pts_list:
            return 0.0
        best = pts_list[0][0]
        k_lim = min(len(pts_list), 500)
        top = pts_list[:k_lim]
        for i in range(k_lim):
            vi, ai, bi = top[i]
            if vi + vi <= best + 1e-12:
                break
            for j in range(i + 1, k_lim):
                vj, aj, bj = top[j]
                if vi + vj <= best + 1e-12:
                    break
                if ((ai & bj).bit_count() ^ (bi & aj).bit_count()) & 1:
                    vk = tab[ai ^ aj][bi ^ bj]
                    s = vi + vj + vk
                    if s > best:
                        best = s
        return max(0.0, 1.0 - best)

    c_raw = max_bloch_cap(pts_all)
    c_mw = 0.0 if red_n <= 0 else max_bloch_cap(pts_mw)

    d3_symp = 0.0
    q4_symp = 0.0
    if compute_q4:
        m3_lim = min(len(pts_all), 60)
        sub3 = pts_all[:m3_lim]
        vol3 = 0.0
        symp3 = 0.0
        for i in range(m3_lim):
            vi, ai, bi = sub3[i]
            for j in range(m3_lim):
                vj, aj, bj = sub3[j]
                vk = tab[ai ^ aj][bi ^ bj]
                if vk == 0.0:
                    continue
                term = vi * vj * vk
                vol3 += term
                omega = ((ai & bj).bit_count() ^ (bi & aj).bit_count()) & 1
                symp3 += -term if omega else term
        d3_symp = 1.0 - (symp3 / vol3) if vol3 > 1e-15 else 0.0

        m4_lim = min(len(pts_all), 34)
        sub4 = pts_all[:m4_lim]
        vol4 = 0.0
        twist4 = 0.0
        for i in range(m4_lim):
            vi, ai, bi = sub4[i]
            for j in range(m4_lim):
                vj, aj, bj = sub4[j]
                om_ij = ((ai & bj).bit_count() ^ (bi & aj).bit_count()) & 1
                aij = ai ^ aj
                bij = bi ^ bj
                for k in range(m4_lim):
                    vk, ak, bk = sub4[k]
                    vl = tab[aij ^ ak][bij ^ bk]
                    if vl == 0.0:
                        continue
                    term = vi * vj * vk * vl
                    vol4 += term
                    om_jk = ((aj & bk).bit_count() ^ (bj & ak).bit_count()) & 1
                    om_ik = ((ai & bk).bit_count() ^ (bi & ak).bit_count()) & 1
                    if om_ij or om_jk or om_ik:
                        twist4 += term
        q4_symp = twist4 / vol4 if vol4 > 1e-18 else 0.0

    return c_mw, c_raw, q4_symp, d3_symp, m2, red_n


# =============================================================================
# PANTHEON 3: Knot Theory, Khovanov-Frobenius & Clifford-Flat Buildings
# =============================================================================

def affine_flatness_betti1(tt, n):
    """Exact GF(2) Betti_1 of Sigma_flat(f) and Sigma_nonflat(f) (AGL_n + XOR invariant)."""
    size = 1 << n
    pair_idx = {}
    idx = 0
    for x in range(size):
        for y in range(x + 1, size):
            pair_idx[(x, y)] = idx
            idx += 1
    cycle_dim = idx - (size - 1)
    flat_rows = []
    nonflat_rows = []
    for x in range(size):
        fx = tt[x]
        for y in range(x + 1, size):
            fxy = fx ^ tt[y]
            xy = x ^ y
            e_xy = 1 << pair_idx[(x, y)]
            for z in range(y + 1, size):
                w = xy ^ z
                if w <= z:
                    continue
                is_flat = (fxy ^ tt[z] ^ tt[w]) == 0
                e_xz = 1 << pair_idx[(x, z)]
                e_xw = 1 << pair_idx[(x, w)]
                e_yz = 1 << pair_idx[(y, z)]
                e_yw = 1 << pair_idx[(y, w)]
                e_zw = 1 << pair_idx[(z, w)]
                r1 = e_xy ^ e_yz ^ e_xz
                r2 = e_xy ^ e_yw ^ e_xw
                r3 = e_xz ^ e_zw ^ e_xw
                if is_flat:
                    flat_rows.extend((r1, r2, r3))
                else:
                    nonflat_rows.extend((r1, r2, r3))
    return cycle_dim - gf2_rank_int(flat_rows), cycle_dim - gf2_rank_int(nonflat_rows)


def full_flatness_homology_n4(tt):
    """Exact GF(2) Betti numbers [b0, b1, b2, b3] of Sigma_flat(f) on n = 4."""
    size = 16
    flat_planes = set()
    for x in range(size):
        for y in range(x + 1, size):
            for z in range(y + 1, size):
                w = x ^ y ^ z
                if w > z and (tt[x] ^ tt[y] ^ tt[z] ^ tt[w]) == 0:
                    flat_planes.add((x, y, z, w))

    def is_flat_span(pts):
        base = pts[0]
        span = {base}
        for p in pts[1:]:
            d = p ^ base
            span |= {u ^ d for u in span}
        sp = sorted(span)
        k = len(sp)
        for i in range(k):
            for j in range(i + 1, k):
                for l_idx in range(j + 1, k):
                    w = sp[i] ^ sp[j] ^ sp[l_idx]
                    if w > sp[l_idx] and (sp[i], sp[j], sp[l_idx], w) not in flat_planes:
                        return False
        return True

    simps = [[(x,) for x in range(size)], list(combinations(range(size), 2))]
    s2 = []
    for tri in combinations(range(size), 3):
        w = tri[0] ^ tri[1] ^ tri[2]
        if tuple(sorted(tri + (w,))) in flat_planes:
            s2.append(tri)
    simps.append(s2)
    s2_set = set(s2)

    s3 = [
        tet for tet in combinations(range(size), 4)
        if ((tet[0], tet[1], tet[2]) in s2_set
            and (tet[0], tet[1], tet[3]) in s2_set
            and (tet[0], tet[2], tet[3]) in s2_set
            and (tet[1], tet[2], tet[3]) in s2_set
            and is_flat_span(tet))
    ]
    simps.append(s3)
    s3_set = set(s3)

    s4 = [
        pent for pent in combinations(range(size), 5)
        if all(tuple(pent[:i] + pent[i + 1:]) in s3_set for i in range(5))
        and is_flat_span(pent)
    ]
    simps.append(s4)

    ranks = [0, 0, 0, 0, 0]
    for k in range(1, 5):
        idx_map = {s: i for i, s in enumerate(simps[k - 1])}
        rows = []
        for s in simps[k]:
            mask = 0
            for i in range(k + 1):
                mask |= 1 << idx_map[s[:i] + s[i + 1:]]
            rows.append(mask)
        ranks[k] = gf2_rank_int(rows)

    return [len(simps[k]) - ranks[k] - ranks[k + 1] for k in range(4)]


def enumerate_affine_subspaces(n, k):
    """Return bitmasks of all k-dimensional affine subspaces of F_2^n."""
    piv_tuples = list(combinations(range(n - 1, -1, -1), k))
    subspaces = []
    for pivs in piv_tuples:
        piv_set = set(pivs)
        free_lists = [[b for b in range(p) if b not in piv_set] for p in pivs]
        basis_choices = [[]]
        for p, fl in zip(pivs, free_lists):
            new_choices = []
            for m in range(1 << len(fl)):
                v = 1 << p
                for idx, b in enumerate(fl):
                    if (m >> idx) & 1:
                        v |= 1 << b
                for ch in basis_choices:
                    new_choices.append(ch + [v])
            basis_choices = new_choices
        other_bits = [b for b in range(n) if b not in piv_set]
        for basis in basis_choices:
            span = [0]
            for v in basis:
                span = span + [u ^ v for u in span]
            for cm in range(1 << len(other_bits)):
                x0 = 0
                for idx, b in enumerate(other_bits):
                    if (cm >> idx) & 1:
                        x0 |= 1 << b
                mask = 0
                for u in span:
                    mask |= 1 << (x0 ^ u)
                subspaces.append(mask)
    return subspaces


def clifford_nerve_homology_n4(tt):
    """Exact GF(2) Betti numbers [b0..b3] of the Clifford-flat (deg<=2) hyperplane nerve."""
    if anf_degree(tt, 4) <= 2:
        return [1, 0, 0, 0], 1
    p3 = []
    for mask in enumerate_affine_subspaces(4, 3):
        # On a 3-plane W (8 points), deg(f|_W) <= 2 iff XOR_{x in W} f(x) == 0!
        m = mask
        parity = 0
        while m:
            lsb = m & -m
            parity ^= tt[lsb.bit_length() - 1]
            m ^= lsb
        if parity == 0:
            p3.append(mask)
    r = len(p3)
    simps = [[(i,) for i in range(r)]]
    for dim in range(1, 5):
        cur = []
        for comb in combinations(range(r), dim + 1):
            inter = 0xFFFF
            for idx in comb:
                inter &= p3[idx]
                if inter == 0:
                    break
            if inter != 0:
                cur.append(comb)
        simps.append(cur)
        if not cur:
            while len(simps) < 5:
                simps.append([])
            break
    ranks = [0, 0, 0, 0, 0]
    for k in range(1, 5):
        if not simps[k]:
            continue
        idx_map = {s: i for i, s in enumerate(simps[k - 1])}
        rows = []
        for s in simps[k]:
            mask = 0
            for i in range(k + 1):
                mask |= 1 << idx_map[s[:i] + s[i + 1:]]
            rows.append(mask)
        ranks[k] = gf2_rank_int(rows)
    return [len(simps[k]) - ranks[k] - ranks[k + 1] for k in range(4)], r


def khovanov_boolean_homology(tt, n):
    """Exact q=1 slice of the Boolean Khovanov-Chromatic Frobenius chain complex."""
    size = 1 << n
    num_subsets = 1 << n
    comp_ids = [None] * num_subsets
    num_comps = [0] * num_subsets

    for s in range(num_subsets):
        parent = list(range(size))

        def find(u):
            while parent[u] != u:
                parent[u] = parent[parent[u]]
                u = parent[u]
            return u

        for i in range(n):
            if (s >> i) & 1:
                bit = 1 << i
                for x in range(size):
                    if not (x & bit):
                        y = x | bit
                        if tt[x] == tt[y]:
                            rx, ry = find(x), find(y)
                            if rx != ry:
                                parent[ry] = rx
        remap = {}
        cids = [0] * size
        for x in range(size):
            r = find(x)
            cid = remap.get(r)
            if cid is None:
                cid = len(remap)
                remap[r] = cid
            cids[x] = cid
        comp_ids[s] = cids
        num_comps[s] = len(remap)

    levels = [[] for _ in range(n + 1)]
    offsets = [0] * num_subsets
    level_dims = [0] * (n + 1)
    for s in range(num_subsets):
        k = s.bit_count()
        offsets[s] = level_dims[k]
        levels[k].append(s)
        level_dims[k] += num_comps[s]

    ranks = [0] * (n + 1)
    for k in range(n):
        rows = []
        for s in levels[k]:
            cids_s = comp_ids[s]
            nc = num_comps[s]
            reps = [-1] * nc
            for x in range(size):
                c = cids_s[x]
                if reps[c] == -1:
                    reps[c] = x
            for c in range(nc):
                x_rep = reps[c]
                img = 0
                for i in range(n):
                    if not ((s >> i) & 1):
                        s2 = s | (1 << i)
                        c2 = comp_ids[s2][x_rep]
                        img |= 1 << (offsets[s2] + c2)
                rows.append(img)
        ranks[k] = gf2_rank_int(rows)

    return [
        (level_dims[k] - ranks[k]) - (ranks[k - 1] if k > 0 else 0)
        for k in range(n + 1)
    ]


# =============================================================================
# PANTHEON 4: Quantum Many-Body (Kitaev-Preskill I_3 & Nielsen Curvature)
# =============================================================================

def vn_entropy(tt, n, mask):
    """Exact von Neumann entanglement entropy S(rho_A) in bits."""
    if mask == 0 or mask == (1 << n) - 1:
        return 0.0
    _, rho = reduced_purity(tt, n, mask)
    eigs = sym_eigvals(rho)
    ent = 0.0
    for lam in eigs:
        if lam > 1e-12:
            ent -= lam * math.log2(lam)
    return ent


def kitaev_preskill_i3(tt, n):
    """Kitaev-Preskill tripartite mutual information I_3(A:B:C) across balanced
    4-partitions A | B | C | D of [n]."""
    full = (1 << n) - 1
    ent = [0.0] * (1 << n)
    for m in range(1, full):
        comp = full ^ m
        if m < comp:
            e = vn_entropy(tt, n, m)
            ent[m] = e
            ent[comp] = e

    rng = random.Random(404 + n)
    vals = []
    if n == 4:
        vals.append(ent[1] + ent[2] + ent[4] - ent[3] - ent[5] - ent[6] + ent[7])
    else:
        bits = list(range(n))
        s1 = n // 4
        s2 = (n - s1) // 3
        s3 = (n - s1 - s2) // 2
        seen = set()
        for _ in range(80):
            perm = bits[:]
            rng.shuffle(perm)
            m_a = sum(1 << b for b in perm[:s1])
            m_b = sum(1 << b for b in perm[s1:s1 + s2])
            m_c = sum(1 << b for b in perm[s1 + s2:s1 + s2 + s3])
            key = tuple(sorted((m_a, m_b, m_c)))
            if key in seen:
                continue
            seen.add(key)
            i3 = (
                ent[m_a] + ent[m_b] + ent[m_c]
                - ent[m_a | m_b] - ent[m_b | m_c] - ent[m_a | m_c]
                + ent[m_a | m_b | m_c]
            )
            vals.append(i3)
    return min(vals), sum(vals) / len(vals), max(vals)


def nielsen_curvature(tt, n, q=100.0):
    """Exact Nielsen-Milnor 2-local Ricci curvature along H_f and flat-desert fraction."""
    size = 1 << n
    w = fwht([1 if b else 0 for b in tt])
    ca_sq = [(w[a] / size) ** 2 for a in range(size)]
    ca_sq[0] = 0.0
    norm_q = sum(ca_sq[a] * (1.0 if a.bit_count() <= 2 else q) for a in range(1, size))
    if norm_q < 1e-15:
        return 0.0, 0.0, 0.0

    def milnor_k(lp, lq, lr):
        return (-0.75 * lr + 0.5 * (lp + lq) + 0.25 * ((lp - lq) ** 2) / lr) / (lp * lq)

    neg_curv = 0.0
    pos_curv = 0.0
    for i in range(n):
        bi = 1 << i
        for j in range(i + 1, n):
            bj = 1 << j
            k_sum = 0.0
            for a in range(1, size):
                wc = ca_sq[a]
                if wc == 0.0:
                    continue
                if ((a & bi) != 0) ^ ((a & bj) != 0):
                    wa = a.bit_count()
                    lp = 1.0 if wa <= 2 else q
                    lr = 1.0 if (wa + 1) <= 2 else q
                    k_sum += (wc * lp / norm_q) * milnor_k(lp, 1.0, lr)
            c4 = 4.0 * k_sum
            if c4 < 0.0:
                neg_curv += c4
            else:
                pos_curv += c4

            for p_act, p_z in ((bi, bj), (bj, bi)):
                k_sum = 0.0
                for a in range(1, size):
                    wc = ca_sq[a]
                    if wc == 0.0:
                        continue
                    if a & p_act:
                        wa = a.bit_count()
                        wr = wa - 1 if (a & p_z) else wa + 1
                        lp = 1.0 if wa <= 2 else q
                        lr = 1.0 if wr <= 2 else q
                        k_sum += (wc * lp / norm_q) * milnor_k(lp, 1.0, lr)
                c2 = 2.0 * k_sum
                if c2 < 0.0:
                    neg_curv += c2
                else:
                    pos_curv += c2

    desert_frac = sum(ca_sq[a] * q for a in range(1, size) if a.bit_count() >= 4) / norm_q
    return neg_curv, pos_curv, desert_frac


# =============================================================================
# PANTHEON 5: Voiculescu Free Probability & Random Matrix Floquet Chaos
# =============================================================================

def free_prob_and_rmt(tt, n):
    """Compute:
      5A (Floquet Free-Pair U_f = D_f H_n D_f H_n):
        free_ent (Voiculescu log-gas), free_defect (sum_{k=1}^6 |tau(U^k)|^2),
        r_ratio (RMT <r>), uniq_frac (fraction of distinct nontrivial eigenangles).
      5B (GL_n-invariant commutator C_f = (i/2)[D_f, H_tilde_f]):
        free_k4 (kappa_4^free / kappa_2^2 = m4/m2^2 - 2; 0 = Wigner semicircle),
        spec_rank (effective participation rank of C_f^2).
    """
    size = 1 << n
    d = [-1.0 if b else 1.0 for b in tt]
    wd = fwht(d)
    inv_n = 1.0 / size
    b_row = [v * inv_n for v in wd]

    s_mat = [[0.5 * (d[x] + d[y]) * b_row[x ^ y] for y in range(size)] for x in range(size)]
    cos_eigs = sym_eigvals(s_mat)
    thetas_half = [math.acos(max(-1.0, min(1.0, c))) for c in cos_eigs]

    angles = []
    idx = 0
    while idx < size:
        th = thetas_half[idx]
        if th < 1e-7:
            angles.append(0.0)
            idx += 1
        elif abs(th - math.pi) < 1e-7:
            angles.append(math.pi)
            idx += 1
        elif idx + 1 < size and abs(thetas_half[idx + 1] - th) < 1e-5:
            angles.append(th)
            angles.append(-th)
            idx += 2
        else:
            angles.append(th)
            idx += 1
    angles.sort()

    eps2 = (1.0 / size) ** 2
    chi_sum = 0.0
    for a in range(size):
        ea_c, ea_s = math.cos(angles[a]), math.sin(angles[a])
        for b in range(a + 1, size):
            dx = ea_c - math.cos(angles[b])
            dy = ea_s - math.sin(angles[b])
            chi_sum += 0.5 * math.log(dx * dx + dy * dy + eps2)
    free_ent = (2.0 * chi_sum) / (size * (size - 1))

    free_defect = 0.0
    for k in range(1, 7):
        tr_re = sum(math.cos(k * th) for th in angles) / size
        tr_im = sum(math.sin(k * th) for th in angles) / size
        free_defect += tr_re * tr_re + tr_im * tr_im

    distinct = []
    for th in sorted(thetas_half):
        if th < 1e-6 or abs(th - math.pi) < 1e-6:
            continue
        if not distinct or abs(th - distinct[-1]) > 1e-5:
            distinct.append(th)
    uniq_frac = len(distinct) / (size / 2.0)
    if len(distinct) >= 3:
        gaps = [distinct[j + 1] - distinct[j] for j in range(len(distinct) - 1)]
        rs = [min(gaps[j], gaps[j + 1]) / max(gaps[j], gaps[j + 1])
              for j in range(len(gaps) - 1) if max(gaps[j], gaps[j + 1]) > 1e-12]
        r_ratio = sum(rs) / len(rs) if rs else 0.0
    else:
        r_ratio = 0.0

    inv_sqrt = 1.0 / math.sqrt(size)
    k_mat = [[0.5 * (d[x] - d[y]) * d[x ^ y] * inv_sqrt for y in range(size)] for x in range(size)]
    ktk = [[0.0] * size for _ in range(size)]
    for i in range(size):
        for j in range(i, size):
            s_val = 0.0
            for k in range(size):
                s_val += k_mat[k][i] * k_mat[k][j]
            ktk[i][j] = s_val
            ktk[j][i] = s_val
    sig_sq = [max(0.0, v) for v in sym_eigvals(ktk)]
    m2_c = sum(sig_sq) / size
    m4_c = sum(v * v for v in sig_sq) / size
    free_k4 = (m4_c / (m2_c * m2_c) - 2.0) if m2_c > 1e-12 else 0.0
    spec_rank = (sum(sig_sq) ** 2 / sum(v * v for v in sig_sq)) if m4_c > 1e-15 else 0.0
    return free_ent, free_defect, r_ratio, uniq_frac, free_k4, spec_rank


# =============================================================================
# Experiment Runners
# =============================================================================

def run_section_1_benchmark():
    print("=" * 126)
    print("SECTION 1: FIVE FOREIGN PANTHEONS MASTER BENCHMARK (n = 4, 5, 6, 7)")
    print("=" * 126)
    max_d3_seen = 0.0
    for n in (4, 5, 6, 7):
        print(f"\n--- n = {n} (2^n = {1 << n}) ---")
        funcs = make_benchmark(n)
        header = (
            f"{'Function':11s} {'d':>2s} | "
            f"{'PopE0':>5s} {'Prm2':>5s} | "
            f"{'cGrMW':>5s} {'Q4sym':>5s} | "
            f"{'b1F':>4s} {'KhT':>3s} | "
            f"{'M2':>4s} {'I3min':>6s} {'Dsrt':>4s} | "
            f"{'ChiFr':>6s} {'FrDef':>5s} {'<r>':>5s} {'uAng':>4s} {'k4C':>6s} {'rkC':>5s}"
        )
        print(header)
        print("-" * len(header))
        for name, tt in funcs.items():
            deg = anf_degree(tt, n)
            pop_e0 = popa_bimodule_spectral_gap(tt, n)
            prm2 = popa_primeness_sampled(tt, n, trials=30 if n <= 5 else 25)
            c_mw, _, q4, d3, m2, _ = gromov_symplectic_suite(tt, n, compute_q4=True)
            if abs(d3) > max_d3_seen:
                max_d3_seen = abs(d3)
            b1_f = affine_flatness_betti1(tt, n)[0] if n <= 6 else -1
            kh_t = sum(khovanov_boolean_homology(tt, n)) if n <= 5 else -1
            i3_min, _, _ = kitaev_preskill_i3(tt, n)
            _, _, desert = nielsen_curvature(tt, n)
            chi_f, fr_def, r_rat, u_ang, k4_c, rk_c = free_prob_and_rmt(tt, n)
            print(
                f"{name:11s} {deg:2d} | "
                f"{pop_e0:5.3f} {prm2:5.3f} | "
                f"{c_mw:5.3f} {q4:5.3f} | "
                f"{b1_f:4d} {kh_t:3d} | "
                f"{m2:4.2f} {i3_min:6.3f} {desert:4.2f} | "
                f"{chi_f:6.3f} {fr_def:5.3f} {r_rat:5.3f} {u_ang:4.2f} {k4_c:6.2f} {rk_c:5.1f}"
            )
    print(f"\n[Theorem Check] Max |D_3_symp| across all {4 * 12 + 2} benchmark functions: {max_d3_seen:.2e} (exact Q_0 isotropy = 0)")


def run_section_2_invariance():
    print("\n" + "=" * 126)
    print("SECTION 2: FREE-XOR / GL_n / QUADRATIC / DUMMY-WIRE INVARIANCE AUDIT")
    print("=" * 126)
    n = 6
    size = 1 << n
    base = gf_inv_table(n)
    rng = random.Random(12345)
    f_lin = [base[x] ^ (((x & 0b101101).bit_count() & 1) ^ 1) for x in range(size)]
    mat6 = random_gln(n, rng)
    f_gln = apply_gln_tt(base, n, mat6)
    f_quad = [base[x] ^ (((x & 1) & ((x >> 1) & 1)) ^ (((x >> 2) & 1) & ((x >> 3) & 1))) for x in range(size)]
    f_dum = [base[x & 63] for x in range(128)]

    print(f"{'Variant (GF_INV_6)':20s} | {'PopE0':>5s} {'cGrMW':>6s} {'cGrRaw':>6s} {'M2':>5s} {'I3min':>7s} {'ChiFr':>7s} {'FrDef':>6s} {'uAng':>5s} {'rkC':>5s}")
    print("-" * 92)
    for label, tt, vn in (
        ("BASE_GF6", base, 6),
        ("+LINEAR (free XOR)", f_lin, 6),
        ("o GL_6 (free XOR)", f_gln, 6),
        ("+QUAD (Clifford)", f_quad, 6),
        ("+DUMMY wire (n=7)", f_dum, 7),
    ):
        pe0 = popa_bimodule_spectral_gap(tt, vn)
        c_mw, c_raw, _, _, m2, _ = gromov_symplectic_suite(tt, vn, compute_q4=False)
        i3_min, _, _ = kitaev_preskill_i3(tt, vn)
        chi, fdef, _, ua, _, rkc = free_prob_and_rmt(tt, vn)
        print(f"{label:20s} | {pe0:5.3f} {c_mw:6.4f} {c_raw:6.4f} {m2:5.2f} {i3_min:7.3f} {chi:7.3f} {fdef:6.3f} {ua:5.2f} {rkc:5.1f}")

    # Khovanov invariance audit on MOD3_5 and GF_INV_5
    mod3_5 = [1 if (x.bit_count() % 3) == 0 else 0 for x in range(32)]
    gf5 = gf_inv_table(5)
    mat5 = random_gln(5, random.Random(555))
    print("\nKhovanov-Chromatic Frobenius Homology Invariance (n = 5 -> 6):")
    for label, tt, vn in (
        ("MOD3_5 base", mod3_5, 5),
        ("MOD3_5 + DUMMY (n=6)", [mod3_5[x & 31] for x in range(64)], 6),
        ("MOD3_5 + x_0", [mod3_5[x] ^ (x & 1) for x in range(32)], 5),
        ("MOD3_5 o GL_5", apply_gln_tt(mod3_5, 5, mat5), 5),
        ("GF_INV_5 base", gf5, 5),
        ("GF_INV_5 + DUMMY (n=6)", [gf5[x & 31] for x in range(64)], 6),
        ("GF_INV_5 o GL_5", apply_gln_tt(gf5, 5, mat5), 5),
    ):
        print(f"  {label:24s}: Kh^{{*, q=1}} = {khovanov_boolean_homology(tt, vn)}")


def run_section_3_gromov_deep():
    print("\n" + "=" * 126)
    print("SECTION 3: PANTHEON 2 DEEP DIVE — GROMOV NONSQUEEZING WALL, PRODUCT LAW & MC<=3 THEOREM")
    print("=" * 126)

    # 3A: Exhaustive 4-variable degree-3 min max_b |h_hat|^2 check
    min_deg3_sq = 1.0
    deg3_cnt = 0
    for mask in range(65536):
        tt = [(mask >> x) & 1 for x in range(16)]
        if anf_degree(tt, 4) == 3:
            deg3_cnt += 1
            w = fwht([-1 if b else 1 for b in tt])
            mx = max(v * v for v in w) / 256.0
            if mx < min_deg3_sq:
                min_deg3_sq = mx
    print(f"3A. Exhaustive ALL 65,536 4-var functions ({deg3_cnt} of deg 3): min max_b |h_hat|^2 = {min_deg3_sq:.6f} (exact 1/4)")

    # 3B: Non-additive Gromov Product Law verification: c_MW(g XOR h) == min(c_MW(g), c_MW(h))
    # Take g = CCZ on {0,1,2} (c=0.500), h1 = CCZ on {3,4,5} (c=0.500), h2 = AND_4 on {3,4,5,6} (c=0.375)
    g_ccz = [((x & 1) & ((x >> 1) & 1) & ((x >> 2) & 1)) for x in range(8)]
    h_and4 = [1 if x == 15 else 0 for x in range(16)]
    prod_ccz_ccz = [g_ccz[x & 7] ^ g_ccz[(x >> 3) & 7] for x in range(64)]
    prod_ccz_and4 = [g_ccz[x & 7] ^ h_and4[(x >> 3) & 15] for x in range(128)]
    cg, _, _, _, mg, _ = gromov_symplectic_suite(g_ccz, 3, compute_q4=False)
    ch, _, _, _, mh, _ = gromov_symplectic_suite(h_and4, 4, compute_q4=False)
    cp1, _, _, _, mp1, _ = gromov_symplectic_suite(prod_ccz_ccz, 6, compute_q4=False)
    cp2, _, _, _, mp2, _ = gromov_symplectic_suite(prod_ccz_and4, 7, compute_q4=False)
    print(
        f"3B. Gromov Product Law (vs additive M_2):\n"
        f"    CCZ_3:            cGrMW={cg:.4f}, M2={mg:.2f}\n"
        f"    AND_4:            cGrMW={ch:.4f}, M2={mh:.2f}\n"
        f"    CCZ_3 (+) CCZ_3:  cGrMW={cp1:.4f} (min={min(cg, cg):.4f}), M2={mp1:.2f} (sum={mg + mg:.2f})\n"
        f"    CCZ_3 (+) AND_4:  cGrMW={cp2:.4f} (min={min(cg, ch):.4f}), M2={mp2:.2f} (sum={mg + mh:.2f})"
    )

    # 3C: n=5 ceiling check (500 random + GF(32) power maps)
    rng5 = random.Random(42)
    mx5 = 0.0
    gt5 = 0
    for _ in range(500):
        rt = [rng5.randint(0, 1) for _ in range(32)]
        c_mw, _, _, _, _, _ = gromov_symplectic_suite(rt, 5, compute_q4=False)
        if c_mw > mx5:
            mx5 = c_mw
        if c_mw > 0.5 + 1e-9:
            gt5 += 1
    gf32_res = []
    for e in (3, 7, 11, 15, 30):
        c_mw, _, _, _, _, _ = gromov_symplectic_suite(gf_pow_table(5, e), 5, compute_q4=False)
        gf32_res.append(f"x^{e}:{c_mw:.3f}")
    print(f"3C. n=5 Ceiling: 500 random max cGrMW={mx5:.6f} (>0.5: {gt5}/500) | GF(32) {', '.join(gf32_res)}")

    # 3D: Unrestricted DAG stress test for s = 1..6 on n = 6, 7 + adversarial traps
    print("3D. Unrestricted Fan-Out DAG Wall Test (cGrMW and G = -log2(1 - cGrMW)):")
    for n, trials in ((6, 300), (7, 200)):
        rng = random.Random(202600 + n)
        print(f"    --- n = {n} ({trials} unrestricted DAGs per s) ---")
        for s in range(1, 7):
            best_c = 0.0
            gt_half = 0
            best_m2 = 0.0
            for _ in range(trials):
                tt = make_unrestricted_mc_dag(n, s, rng)
                c_mw, _, _, _, m2, _ = gromov_symplectic_suite(tt, n, compute_q4=False)
                if c_mw > 0.5 + 1e-9:
                    gt_half += 1
                if c_mw > best_c:
                    best_c = c_mw
                    best_m2 = m2
            g_bits = -math.log2(max(1.0 - best_c, 1e-12))
            print(f"      MC<={s}: max cGrMW={best_c:.6f} (G={g_bits:.3f} bits, M2@best={best_m2:.2f}) | >0.5 count: {gt_half}/{trials}")
        c_gf, _, _, _, m2_gf, _ = gromov_symplectic_suite(gf_inv_table(n), n, compute_q4=False)
        print(f"      GF_INV_{n}: cGrMW={c_gf:.6f} (G={-math.log2(1 - c_gf):.3f} bits, M2={m2_gf:.2f})")

    # Explicit 3-AND and 4-AND adversarial traps
    trap_3and = [
        ((((x >> 0) & 1) & ((x >> 1) & 1)) ^ (((x >> 2) & 1) & ((x >> 3) & 1)) ^ ((x >> 4) & 1))
        & ((((x >> 2) & 1) & ((x >> 3) & 1)) ^ ((x >> 5) & 1))
        for x in range(64)
    ]
    trap_4and = [
        ((x >> 6) & 1) & (
            (((x >> 0) & 1) & ((x >> 1) & 1))
            ^ (((x >> 2) & 1) & ((x >> 3) & 1))
            ^ (((x >> 4) & 1) & ((x >> 5) & 1))
        )
        for x in range(128)
    ]
    ct3, _, _, _, _, _ = gromov_symplectic_suite(trap_3and, 6, compute_q4=False)
    ct4, _, _, _, _, _ = gromov_symplectic_suite(trap_4and, 7, compute_q4=False)
    print(f"    Adversarial Traps: 3-AND (g1^g2^x4)(g2^x5) -> {ct3:.6f}; 4-AND x6*(bent6) -> {ct4:.6f}")


def run_section_4_topology_deep():
    print("\n" + "=" * 126)
    print("SECTION 4: PANTHEON 3 DEEP DIVE — AFFINE-FLAT & CLIFFORD-FLAT HOMOLOGY (n = 4) + KHOVANOV ANATOMY")
    print("=" * 126)
    funcs4 = make_benchmark(4)
    print(f"{'Function (n=4)':14s} {'d':>2s} | {'Betti(Sigma_flat)':>20s} | {'Betti(Nerve_quad)':>20s} {'#flat3':>6s} | {'Kh^{*,1}':>18s}")
    print("-" * 92)
    for name, tt in funcs4.items():
        bf = full_flatness_homology_n4(tt)
        bq, nf3 = clifford_nerve_homology_n4(tt)
        kh = khovanov_boolean_homology(tt, 4)
        print(f"{name:14s} {anf_degree(tt, 4):2d} | {str(bf):>20s} | {str(bq):>20s} {nf3:6d} | {str(kh):>18s}")

    # Random Khovanov rate on n = 5
    rng = random.Random(1004)
    nz = 0
    for _ in range(30):
        rt = [rng.randint(0, 1) for _ in range(32)]
        if sum(khovanov_boolean_homology(rt, 5)) > 0:
            nz += 1
    print(f"\nKhovanov-Chromatic random rate at n=5: {nz}/30 nonzero (sparse, non-monotone).")


def run_section_5_autopsy_counterexamples():
    print("\n" + "=" * 126)
    print("SECTION 5: PANTHEONS 1, 4, 5 — SHARP AUTOPSY COUNTEREXAMPLES (n = 6, 7)")
    print("=" * 126)

    # 5A: Greedy GL_n-optimized Popa Primeness (Pantheon 1B)
    print("5A. Pantheon 1B — Greedy GL_n-Optimized Popa Primeness (balanced cut k = floor(n/2)):")
    for n in (6, 7):
        funcs = make_benchmark(n)
        vals = []
        for name in ("QUAD_MAX", "FANOUT_MC2", "FANOUT_MC3", "FANOUT_MC4", "MAJ_N", "MOD3_N", "GF_INV", "RAND_1"):
            pr = greedy_gln_popa_primeness(funcs[name], n, restarts=6 if n == 6 else 4)
            vals.append(f"{name}={pr:.3f}")
        print(f"    n={n}: " + ", ".join(vals))

    # 5B: Pantheon 4A — Single-AND (MC=1) Kitaev-Preskill I_3 saturation + Nielsen curvature
    print("\n5B. Pantheon 4 — Single-AND (MC=1, M2=0) Kitaev-Preskill I_3 Saturation & Nielsen Curvature:")
    for n in (6, 7):
        rng = random.Random(6000 + n)
        min_i3_mc1 = 1e9
        for _ in range(25):
            tt1 = make_unrestricted_mc_dag(n, 1, rng)
            i3m, _, _ = kitaev_preskill_i3(tt1, n)
            if i3m < min_i3_mc1:
                min_i3_mc1 = i3m
        funcs = make_benchmark(n)
        i3_maj = kitaev_preskill_i3(funcs["MAJ_N"], n)[0]
        i3_mod = kitaev_preskill_i3(funcs["MOD3_N"], n)[0]
        i3_gf = kitaev_preskill_i3(funcs["GF_INV"], n)[0]
        niel_and2 = nielsen_curvature(funcs["AND_2"], n)
        niel_lin = nielsen_curvature(funcs["LIN_PARITY"], n)
        niel_gf = nielsen_curvature(funcs["GF_INV"], n)
        print(
            f"    n={n}: MC=1 min I3={min_i3_mc1:+.3f} vs GF_INV={i3_gf:+.3f}, MAJ={i3_maj:+.3f}, MOD3={i3_mod:+.3f} | "
            f"Nielsen (neg,pos,desert): LIN=({niel_lin[0]:.1f},{niel_lin[1]:.1f},{niel_lin[2]:.2f}), "
            f"AND2=({niel_and2[0]:.1f},{niel_and2[1]:.1f},{niel_and2[2]:.2f}), "
            f"GF_INV=({niel_gf[0]:.1f},{niel_gf[1]:.1f},{niel_gf[2]:.2f})"
        )

    # 5C: Pantheon 5 — Fast Voiculescu/Floquet chaos at MC <= 3, 4 on n = 7
    print("\n5C. Pantheon 5 — Fast Voiculescu/Floquet Chaos Saturation on n = 7 (15 DAGs/s):")
    n = 7
    for s in (1, 2, 3, 4):
        max_ua = 0.0
        max_chi = -1e9
        min_fdef = 1e9
        for trial in range(15):
            tt = make_fanout_mc_circuit(n, s, seed=5000 + 100 * n + 37 * s + trial)
            chi, fdef, _, ua, _, _ = free_prob_and_rmt(tt, n)
            if ua > max_ua:
                max_ua = ua
            if chi > max_chi:
                max_chi = chi
            if fdef < min_fdef:
                min_fdef = fdef
        print(f"    n=7, MC<={s}: max uAng={max_ua:.3f}, max ChiFr={max_chi:+.3f}, min FrDef={min_fdef:.4f}")


def main():
    t0 = time.time()
    run_section_1_benchmark()
    run_section_2_invariance()
    run_section_3_gromov_deep()
    run_section_4_topology_deep()
    run_section_5_autopsy_counterexamples()
    print(f"\nTotal deterministic runtime (Core 3): {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
