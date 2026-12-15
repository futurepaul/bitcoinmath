"""Alien Hunter #8C — Interactive Proofs, Quantum Non-Locality, & Stabilizer Magic Probe.

Deterministic, self-contained verification script covering all three probes of
Alien Hunter #8C against the Rule #0 Boolean benchmark suite:

  Probe 1: IP = PSPACE, Live Sum-Check over F_10007 (#SAT on 3-CNF, PHP_4_3,
           CLIQUE3_5V, MC4_KILLER_6), Live GKR Layer-by-Layer Interactive Proof
           on an explicit {ADD, MUL} arithmetic circuit for MC4_KILLER_6, and
           Santhanam's N = 2^ell + m unique-decoding MA/1 padding verification.
  Probe 2: MIP* = RE, CHSH (exact classical 3/4 vs quantum cos^2(pi/8) + SOS +
           anticommutation stability), Mermin-Peres Magic Square (exact classical
           8/9 vs quantum 1.0000), 2-Prover Pauli Braiding Anticommutation
           Self-Test (exact 18*sqrt(eps) Frobenius bound across noisy strategies),
           and the No-Signaling vs Single-DAG Chasm (1-bit communication collapse).
  Probe 3: Raz-Tal Forrelation (exact 2-query quantum circuit & D_Forr vs U
           distinguishability), Fourier L_{1,k} vs Rule #0, Quantum Stabilizer
           Magic (M_2 = -8 log2 ||(-1)^f||_{U^3}, Pauli L_1 norm D = E_a[L_1(Delta_a f)]),
           exact Clifford equivalence MC=3 <-> |CCZ>^{x2}, exact MC=4 stabilizer
           fiber decomposition of MC4_KILLER_6, exact GF_INV_n Kloosterman
           splitting (2^n U^3^8 -> 6 vs random 7), and sparsity collapse on PHP_4_3.

Run pinned to CPU Core 2 with warnings as errors:
    taskset -c 2 python3 -W error -B probe_alien8c.py
"""
import math
import random
import time
import numpy as np


PRIME = 10007
INV2 = (PRIME + 1) // 2  # 5004 mod 10007


# =============================================================================
# Core Boolean, GF(2^n), & Fast Walsh-Hadamard Primitives
# =============================================================================

def fwht_np(arr):
    """Unnormalized Fast Walsh-Hadamard Transform along the last axis."""
    x = np.asarray(arr, dtype=np.float64).copy()
    n = x.shape[-1]
    h = 1
    while h < n:
        x = x.reshape(*x.shape[:-1], -1, 2, h)
        u = x[..., 0, :].copy()
        v = x[..., 1, :].copy()
        x[..., 0, :] = u + v
        x[..., 1, :] = u - v
        x = x.reshape(*x.shape[:-3], n)
        h <<= 1
    return x


def anf_degree(tt, n):
    """Exact algebraic degree over GF(2) via Mobius transform."""
    a = list(tt)
    size = 1 << n
    for bit in range(n):
        step = 1 << bit
        for i in range(size):
            if i & step:
                a[i] ^= a[i ^ step]
    return max((mask.bit_count() for mask, coeff in enumerate(a) if coeff), default=0)


def gf2n_ops(n):
    """Field arithmetic (mul, inv, tr) on GF(2^n) with standard primitive polynomial."""
    polys = {
        4: 0b10011,
        5: 0b100101,
        6: 0b1000011,
        7: 0b10000011,
        8: 0b100011101,
        9: 0b1000010001,
        10: 0b10000001001,
    }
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

    inv_tab = [0] + [pow_gf(x, size - 2) for x in range(1, size)]

    def tr(x):
        acc = 0
        t = x
        for _ in range(n):
            acc ^= t
            t = mul(t, t)
        return acc & 1

    return mul, inv_tab, tr


def gf_inv_table(n):
    """LSB of x^{-1} = x^{2^n - 2} in GF(2^n) (0 -> 0)."""
    _, inv_tab, _ = gf2n_ops(n)
    return [v & 1 for v in inv_tab]


def eval_mc_dag(n, gates, out_mask):
    """Evaluate an explicit XOR/AND DAG on all 2^n Boolean inputs."""
    size = 1 << n
    wires = [[(x >> i) & 1 for x in range(size)] for i in range(n)]
    for m1, c1, m2, c2 in gates:
        u = [c1] * size
        v = [c2] * size
        for idx, w in enumerate(wires):
            if (m1 >> idx) & 1:
                for x in range(size):
                    u[x] ^= w[x]
            if (m2 >> idx) & 1:
                for x in range(size):
                    v[x] ^= w[x]
        wires.append([u[x] & v[x] for x in range(size)])
    out = [0] * size
    for idx, w in enumerate(wires):
        if (out_mask >> idx) & 1:
            for x in range(size):
                out[x] ^= w[x]
    return out


def make_random_mc_dag(n, num_ands, rng):
    """Sample an unrestricted heavy-fan-out DAG with <= num_ands AND gates."""
    gates = []
    for k in range(n, n + num_ands):
        m1 = rng.randrange(1, 1 << k)
        m2 = rng.randrange(1, 1 << k)
        c1 = rng.randrange(2)
        c2 = rng.randrange(2)
        gates.append((m1, c1, m2, c2))
    k_tot = n + num_ands
    out_mask = rng.randrange(1 << n, 1 << k_tot) if num_ands > 0 else rng.randrange(1, 1 << k_tot)
    return eval_mc_dag(n, gates, out_mask), gates, out_mask


# Canonical explicit MC4_KILLER_6 DAG (exact MC <= 4, deg = 5, balanced wt = 32/64)
MC4_KILLER_6_GATES = [
    (32, 1, 55, 1),    # g1 = (1 ^ x5) & (1 ^ x0 ^ x1 ^ x2 ^ x4 ^ x5)
    (82, 0, 115, 1),   # g2 = (x1 ^ x4 ^ g1) & (1 ^ x0 ^ x1 ^ x4 ^ x5 ^ g1)
    (197, 1, 249, 0),  # g3 = (1 ^ x0 ^ x2 ^ g1 ^ g2) & (x0 ^ x3 ^ x4 ^ x5 ^ g1 ^ g2)
    (276, 0, 163, 0),  # g4 = (x2 ^ x4 ^ g3) & (x0 ^ x1 ^ x5 ^ g2)
]
MC4_KILLER_6_OUT = 1016  # x3 ^ x4 ^ x5 ^ g1 ^ g2 ^ g3 ^ g4


def make_clique3_tt(num_verts):
    """Triangle-existence indicator CLIQUE_3(K_v) on v*(v-1)/2 edge variables."""
    edges = [(i, j) for i in range(num_verts) for j in range(i + 1, num_verts)]
    eidx = {e: idx for idx, e in enumerate(edges)}
    tris = [
        (eidx[(i, j)], eidx[(i, k)], eidx[(j, k)])
        for i in range(num_verts)
        for j in range(i + 1, num_verts)
        for k in range(j + 1, num_verts)
    ]
    n = len(edges)
    size = 1 << n
    tt = [
        1 if any(((x >> a) & 1) and ((x >> b) & 1) and ((x >> c) & 1) for a, b, c in tris) else 0
        for x in range(size)
    ]
    return tt, n, tris


def make_php_4_3_cnf():
    """Exact 12-variable, 22-clause UNSAT CNF for Pigeonhole Principle PHP^4_3.
    Variable index = 3*p + h for pigeon p in {0..3}, hole h in {0..2}.
    Literal encoding: (var_idx, is_positive).
    """
    clauses = []
    # 4 pigeon clauses: each pigeon occupies at least one hole
    for p in range(4):
        clauses.append([(3 * p + h, True) for h in range(3)])
    # 18 hole-exclusivity clauses: no two pigeons share a hole
    for h in range(3):
        for p1 in range(4):
            for p2 in range(p1 + 1, 4):
                clauses.append([(3 * p1 + h, False), (3 * p2 + h, False)])
    return 12, clauses


def make_php_4_3_maxsat_tt():
    """Indicator on 12 vars for >= 21/22 satisfied clauses of PHP^4_3 (60 near-witnesses)."""
    tt = [0] * 4096
    for x in range(4096):
        unsat = 0
        for p in range(4):
            if ((x >> (3 * p)) & 7) == 0:
                unsat += 1
        for h in range(3):
            cnt = sum((x >> (3 * p + h)) & 1 for p in range(4))
            if cnt >= 2:
                unsat += cnt * (cnt - 1) // 2
        if unsat <= 1:
            tt[x] = 1
    return tt


def make_forrel_tt(n_bits):
    """Exact Booleanized Forrelation decision functions:
      - n_bits == 4: m=1 (2+2 bits), sign of Phi(f, g) (equals CHSH sign!)
      - n_bits == 6: 6-bit slice of m=2 fixing g(00)=+1, g(11)=+1, 1[Phi(f, g) > 0]
      - n_bits == 8: full m=2 (4+4 bits), 1[Phi(f, g) > 0]
    """
    if n_bits == 4:
        tt = []
        for z in range(16):
            f = [1 - 2 * ((z >> i) & 1) for i in range(2)]
            g = [1 - 2 * ((z >> (2 + i)) & 1) for i in range(2)]
            phi = f[0] * g[0] + f[0] * g[1] + f[1] * g[0] - f[1] * g[1]
            tt.append(1 if phi > 0 else 0)
        return tt
    if n_bits == 6:
        tt = []
        for z in range(64):
            f = [1 - 2 * ((z >> i) & 1) for i in range(4)]
            g = [1, 1 - 2 * ((z >> 4) & 1), 1 - 2 * ((z >> 5) & 1), 1]
            phi = sum(
                f[x] * g[y] * (-1 if (x & y).bit_count() & 1 else 1)
                for x in range(4)
                for y in range(4)
            )
            tt.append(1 if phi > 0 else 0)
        return tt
    if n_bits == 8:
        tt = []
        for z in range(256):
            f = [1 - 2 * ((z >> i) & 1) for i in range(4)]
            g = [1 - 2 * ((z >> (4 + i)) & 1) for i in range(4)]
            phi = sum(
                f[x] * g[y] * (-1 if (x & y).bit_count() & 1 else 1)
                for x in range(4)
                for y in range(4)
            )
            tt.append(1 if phi > 0 else 0)
        return tt
    raise ValueError(f"Unsupported Forrelation bit length: {n_bits}")


def build_rule0_suite():
    """Construct the complete deterministic Rule #0 benchmark suite."""
    mc4_6 = eval_mc_dag(6, MC4_KILLER_6_GATES, MC4_KILLER_6_OUT)
    mc3_2ccz_6 = [
        ((((x >> 0) & 1) & ((x >> 1) & 1)) ^ ((x >> 4) & 1))
        & ((((x >> 2) & 1) & ((x >> 3) & 1)) ^ ((x >> 5) & 1))
        for x in range(64)
    ]
    quad_max_6 = [
        (((x >> 0) & 1) & ((x >> 1) & 1))
        ^ (((x >> 2) & 1) & ((x >> 3) & 1))
        ^ (((x >> 4) & 1) & ((x >> 5) & 1))
        for x in range(64)
    ]
    rng6 = random.Random(202606)
    rand_6 = [rng6.randint(0, 1) for _ in range(64)]
    gf_inv_6 = gf_inv_table(6)
    clq4, _, _ = make_clique3_tt(4)

    mc4_7, _, _ = make_random_mc_dag(7, 4, random.Random(5))
    rng7 = random.Random(202607)
    rand_7 = [rng7.randint(0, 1) for _ in range(128)]
    gf_inv_7 = gf_inv_table(7)

    # Explicit MC=4 function on n=8: (x0x1 ^ x2x3 ^ x6) & (x2x3 ^ x4x5 ^ x7)
    mc4_8 = [
        ((((x >> 0) & 1) & ((x >> 1) & 1)) ^ (((x >> 2) & 1) & ((x >> 3) & 1)) ^ ((x >> 6) & 1))
        & ((((x >> 2) & 1) & ((x >> 3) & 1)) ^ (((x >> 4) & 1) & ((x >> 5) & 1)) ^ ((x >> 7) & 1))
        for x in range(256)
    ]

    clq5, _, _ = make_clique3_tt(5)
    php_max = make_php_4_3_maxsat_tt()

    return [
        ("MC4_KILLER_6", 6, mc4_6),
        ("MC3_2CCZ_6", 6, mc3_2ccz_6),
        ("QUAD_MAX_6", 6, quad_max_6),
        ("RAND_6", 6, rand_6),
        ("GF_INV_6", 6, gf_inv_6),
        ("CLIQUE3_4V", 6, clq4),
        ("MC4_KILLER_7", 7, mc4_7),
        ("RAND_7", 7, rand_7),
        ("GF_INV_7", 7, gf_inv_7),
        ("MC4_KILLER_8", 8, mc4_8),
        ("FORREL_4", 4, make_forrel_tt(4)),
        ("FORREL_6", 6, make_forrel_tt(6)),
        ("FORREL_8", 8, make_forrel_tt(8)),
        ("CLIQUE3_5V", 10, clq5),
        ("PHP_4_3_CNF", 12, [0] * 4096),
        ("PHP_4_3_MAXSAT", 12, php_max),
    ]


# =============================================================================
# PROBE 1: Live Sum-Check, Live GKR Protocol, & Santhanam MA/1 Padding
# =============================================================================

def poly_eval_mod(coeffs, x, p=PRIME):
    """Evaluate polynomial c[0] + c[1]*x + ... + c[d]*x^d mod p via Horner."""
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % p
    return acc


def lagrange_interpolate_mod(xs, ys, p=PRIME):
    """Exact univariate polynomial interpolation over F_p returning low-to-high coeffs."""
    k = len(xs)
    coeffs = [0] * k
    for i in range(k):
        # Build basis polynomial prod_{j != i} (X - xs[j]) / (xs[i] - xs[j])
        basis = [1]
        denom = 1
        xi = xs[i]
        for j in range(k):
            if i == j:
                continue
            xj = xs[j]
            denom = (denom * (xi - xj)) % p
            nxt = [0] * (len(basis) + 1)
            for idx, b in enumerate(basis):
                nxt[idx] = (nxt[idx] - b * xj) % p
                nxt[idx + 1] = (nxt[idx + 1] + b) % p
            basis = nxt
        scale = (ys[i] * pow(denom, p - 2, p)) % p
        for idx, b in enumerate(basis):
            coeffs[idx] = (coeffs[idx] + b * scale) % p
    return coeffs


def eval_cnf_poly_mod(clauses, point, p=PRIME):
    """Evaluate arithmetized CNF polynomial P(x) = prod_j (1 - prod_{l in C_j} (1 - l(x))) mod p.
    Returns (value, field_ops_count).
    """
    prod_all = 1
    ops = 0
    for clause in clauses:
        prod_miss = 1
        for var_idx, is_pos in clause:
            v = point[var_idx]
            miss = (1 - v) % p if is_pos else v
            ops += 1 if is_pos else 0
            prod_miss = (prod_miss * miss) % p
            ops += 1
        clause_val = (1 - prod_miss) % p
        ops += 1
        prod_all = (prod_all * clause_val) % p
        ops += 1
    return prod_all, ops


def eval_clique3_poly_mod(tris, point, p=PRIME):
    """Evaluate arithmetized CLIQUE3 DNF polynomial 1 - prod_T (1 - x_a x_b x_c) mod p."""
    prod_miss = 1
    ops = 0
    for a, b, c in tris:
        t_val = (point[a] * point[b]) % p
        t_val = (t_val * point[c]) % p
        prod_miss = (prod_miss * (1 - t_val)) % p
        ops += 4
    return (1 - prod_miss) % p, ops + 1


def eval_mle_mod(tt, n, point, p=PRIME):
    """Evaluate exact multilinear extension tilde{f}(r_0,...,r_{n-1}) mod p via dynamic folding."""
    vals = [v % p for v in tt]
    ops = 0
    for r in point:
        one_m_r = (1 - r) % p
        half = len(vals) >> 1
        nxt = [0] * half
        for idx in range(half):
            # Bit order: point[0] corresponds to bit 0 (stride 1)
            nxt[idx] = (vals[2 * idx] * one_m_r + vals[2 * idx + 1] * r) % p
            ops += 3
        vals = nxt
    return vals[0], ops


def run_sumcheck_protocol(n, degs, eval_oracle, true_sum, rng, cheat_mode="honest", p=PRIME):
    """Run one complete interactive Sum-Check execution over F_p.

    cheat_mode:
      - 'honest': prover claims true_sum and sends exact univariate polynomials.
      - 'random_forge': prover claims true_sum + 1 and sends random matching degree-d_i poly at round 0.
      - 'root_pack': optimal adversary claims true_sum + 1 and packs d_0 roots on g_0^*(X)
                     to achieve the exact Schwartz-Zippel worst-case survival rate d_0 / p.

    Returns (accepted: bool, msg_field_elems: int, verifier_ops: int).
    """
    claim = true_sum % p if cheat_mode == "honest" else (true_sum + 1) % p
    msg_elems = 1  # initial claimed sum H
    v_ops = 0
    r_chosen = []

    def partial_sum(prefix, x_i):
        rem = n - len(prefix) - 1
        pt = prefix + [x_i] + [0] * rem
        acc = 0
        for mask in range(1 << rem):
            for bit in range(rem):
                pt[len(prefix) + 1 + bit] = (mask >> bit) & 1
            val, _ = eval_oracle(pt)
            acc = (acc + val) % p
        return acc

    for i in range(n):
        d_i = degs[i]
        # Honest prover interpolates g_i(X) from d_i + 1 evaluation points 0..d_i
        xs = list(range(d_i + 1))
        ys = [partial_sum(r_chosen, x_val) for x_val in xs]
        coeffs = lagrange_interpolate_mod(xs, ys, p)

        if i == 0 and cheat_mode == "random_forge":
            # Force g_0(0) + g_0(1) == claim while forging coefficients
            delta = (claim - (poly_eval_mod(coeffs, 0, p) + poly_eval_mod(coeffs, 1, p))) % p
            coeffs = list(coeffs)
            coeffs[0] = (coeffs[0] + delta * INV2) % p
            if d_i >= 1:
                bump = rng.randrange(1, p)
                coeffs[1] = (coeffs[1] + bump) % p
                coeffs[0] = (coeffs[0] - bump * INV2) % p
        elif i == 0 and cheat_mode == "root_pack":
            # Optimal root-packing adversary: g_0(X) = g_0^*(X) + c * prod_{t=1}^{d_0} (X - a_t)
            # Matches true polynomial at d_0 distinct points a_t in F_p \ {0, 1}!
            roots = rng.sample(range(2, p), d_i)
            prod_poly = [1]
            for a_t in roots:
                nxt = [0] * (len(prod_poly) + 1)
                for idx, b in enumerate(prod_poly):
                    nxt[idx] = (nxt[idx] - b * a_t) % p
                    nxt[idx + 1] = (nxt[idx + 1] + b) % p
                prod_poly = nxt
            q01 = (poly_eval_mod(prod_poly, 0, p) + poly_eval_mod(prod_poly, 1, p)) % p
            # In case q01 == 0 (rare), shift one root
            while q01 == 0:
                roots = rng.sample(range(2, p), d_i)
                prod_poly = [1]
                for a_t in roots:
                    nxt = [0] * (len(prod_poly) + 1)
                    for idx, b in enumerate(prod_poly):
                        nxt[idx] = (nxt[idx] - b * a_t) % p
                        nxt[idx + 1] = (nxt[idx + 1] + b) % p
                    prod_poly = nxt
                q01 = (poly_eval_mod(prod_poly, 0, p) + poly_eval_mod(prod_poly, 1, p)) % p
            delta = (claim - (poly_eval_mod(coeffs, 0, p) + poly_eval_mod(coeffs, 1, p))) % p
            scale = (delta * pow(q01, p - 2, p)) % p
            coeffs = [(coeffs[k] + scale * prod_poly[k]) % p for k in range(d_i + 1)]

        msg_elems += d_i + 1
        # Verifier checks degree <= d_i and g_i(0) + g_i(1) == claim
        g0 = poly_eval_mod(coeffs, 0, p)
        g1 = poly_eval_mod(coeffs, 1, p)
        v_ops += 2 * (d_i + 1) + 1
        if (g0 + g1) % p != claim:
            return False, msg_elems, v_ops
        r_i = rng.randrange(p)
        r_chosen.append(r_i)
        claim = poly_eval_mod(coeffs, r_i, p)
        v_ops += 2 * d_i

    # Final oracle check: P(r_0, ..., r_{n-1}) == claim
    oracle_val, oracle_ops = eval_oracle(r_chosen)
    v_ops += oracle_ops + 1
    return (oracle_val % p == claim), msg_elems, v_ops


def build_layered_mc4_killer_6_circuit():
    """Compile MC4_KILLER_6 into an explicit layered {ADD, MUL} arithmetic circuit
    over F_10007 using exact {+1, -1} Boolean encoding:
      - bit b in {0, 1} <-> s = 1 - 2*b in {+1, -1}
      - XOR(a, b) <-> s_a * s_b  (single MUL gate!)
      - AND(a, b) <-> 1/2 * (1 + s_a + s_b - s_a*s_b) in {+1, -1}
      - final conversion: b_out = 1/2 * (1 - s_out) in {0, 1}.

    Every gate in every layer i in {0..D-1} is strictly ('ADD', b, c) or ('MUL', b, c)
    indexing layer i+1, padded to power-of-2 width <= 16 (k_i <= 4).
    Input layer D holds 16 wires: [0, 1, -1, 1/2, -1/2, s_0..s_5, 0..0].
    """
    # Build bottom-up (from input layer up to output layer), then reverse to GKR convention
    # Layer index in bottom-up list: 0 = input layer, D = output layer.
    # Input layer slots (16 = 2^4):
    #   0: 0, 1: 1, 2: -1, 3: 1/2, 4..9: s_0..s_5 (1 - 2*x_i)
    zero_slot, one_slot, neg1_slot, half_slot = 0, 1, 2, 3
    layers_bu = []  # list of list of (op, b, c)

    def add_layer(ops_list):
        """Pad layer to power of 2 (max 16) with ADD(0, 0) and append."""
        w = len(ops_list)
        target = 1
        while target < w:
            target <<= 1
        assert target <= 16, f"Layer width {target} exceeds 16"
        padded = list(ops_list) + [("ADD", 0, 0)] * (target - w)
        layers_bu.append(padded)

    def pass_constants():
        """Carry constants [0, 1, -1, 1/2] forward via ADD(slot, 0)."""
        return [
            ("ADD", zero_slot, zero_slot),
            ("ADD", one_slot, zero_slot),
            ("ADD", neg1_slot, zero_slot),
            ("ADD", half_slot, zero_slot),
        ]

    # Live wires map: name -> slot in current top layer
    live_map = {f"x{i}": 4 + i for i in range(6)}

    def reduce_product(slots, extra_keep=None):
        """Reduce a list of wire slots to a single product slot while preserving live_map."""
        nonlocal live_map
        cur = list(slots)
        keep_slot = extra_keep
        while len(cur) > 1:
            ops = pass_constants()
            new_live = {}
            carried = {0: 0, 1: 1, 2: 2, 3: 3}
            for k_name, sl in live_map.items():
                new_live[k_name] = len(ops)
                carried[sl] = len(ops)
                ops.append(("ADD", sl, zero_slot))
            if keep_slot is not None:
                if keep_slot in carried:
                    new_keep = carried[keep_slot]
                else:
                    new_keep = len(ops)
                    carried[keep_slot] = new_keep
                    ops.append(("ADD", keep_slot, zero_slot))
            else:
                new_keep = None
            nxt = []
            idx = 0
            while idx < len(cur):
                if idx + 1 < len(cur) and len(ops) < 16:
                    nxt.append(len(ops))
                    ops.append(("MUL", cur[idx], cur[idx + 1]))
                    idx += 2
                else:
                    s0 = cur[idx]
                    if s0 in carried:
                        nxt.append(carried[s0])
                    else:
                        carried[s0] = len(ops)
                        nxt.append(len(ops))
                        ops.append(("ADD", s0, zero_slot))
                    idx += 1
            add_layer(ops)
            live_map = new_live
            keep_slot = new_keep
            cur = nxt
        return cur[0], keep_slot

    def compute_xor_and_gate(name, m1, c1, m2, c2, wire_names):
        """Append layers to compute gate `name = AND(u, v)` in {+1,-1} encoding."""
        nonlocal live_map
        u_slots = [live_map[wire_names[i]] for i in range(len(wire_names)) if (m1 >> i) & 1]
        if c1:
            u_slots.append(neg1_slot)
        su, _ = reduce_product(u_slots)
        v_slots = [live_map[wire_names[i]] for i in range(len(wire_names)) if (m2 >> i) & 1]
        if c2:
            v_slots.append(neg1_slot)
        sv, su = reduce_product(v_slots, extra_keep=su)

        # Layer A: t1 = 1 + su, t2 = sv, p = su * sv
        ops_a = pass_constants()
        nl_a = {}
        carried_a = {0: 0, 1: 1, 2: 2, 3: 3}
        for k_name, sl in live_map.items():
            nl_a[k_name] = len(ops_a)
            carried_a[sl] = len(ops_a)
            ops_a.append(("ADD", sl, zero_slot))
        slot_1pu = len(ops_a)
        ops_a.append(("ADD", one_slot, su))
        if sv in carried_a:
            slot_sv = carried_a[sv]
        else:
            slot_sv = len(ops_a)
            ops_a.append(("ADD", sv, zero_slot))
        slot_uv = len(ops_a)
        ops_a.append(("MUL", su, sv))
        add_layer(ops_a)
        live_map = nl_a

        # Layer B: sum3 = (1 + su) + sv, neg_uv = (-1) * (su * sv)
        ops_b = pass_constants()
        nl_b = {}
        for k_name, sl in live_map.items():
            nl_b[k_name] = len(ops_b)
            ops_b.append(("ADD", sl, zero_slot))
        slot_s3 = len(ops_b)
        ops_b.append(("ADD", slot_1pu, slot_sv))
        slot_nuv = len(ops_b)
        ops_b.append(("MUL", neg1_slot, slot_uv))
        add_layer(ops_b)
        live_map = nl_b

        # Layer C: numer = sum3 + neg_uv
        ops_c = pass_constants()
        nl_c = {}
        for k_name, sl in live_map.items():
            nl_c[k_name] = len(ops_c)
            ops_c.append(("ADD", sl, zero_slot))
        slot_num = len(ops_c)
        ops_c.append(("ADD", slot_s3, slot_nuv))
        add_layer(ops_c)
        live_map = nl_c

        # Layer D: gate_out = (1/2) * numer -> added to live_map!
        ops_d = pass_constants()
        nl_d = {}
        for k_name, sl in live_map.items():
            nl_d[k_name] = len(ops_d)
            ops_d.append(("ADD", sl, zero_slot))
        nl_d[name] = len(ops_d)
        ops_d.append(("MUL", half_slot, slot_num))
        add_layer(ops_d)
        live_map = nl_d

    wire_names = [f"x{i}" for i in range(6)]
    for g_idx, (m1, c1, m2, c2) in enumerate(MC4_KILLER_6_GATES):
        g_name = f"g{g_idx + 1}"
        compute_xor_and_gate(g_name, m1, c1, m2, c2, wire_names)
        wire_names.append(g_name)

    # Final output XOR: multiply all active slots in MC4_KILLER_6_OUT
    out_slots = [live_map[wire_names[i]] for i in range(len(wire_names)) if (MC4_KILLER_6_OUT >> i) & 1]
    while len(out_slots) > 1:
        ops = pass_constants()
        new_out = []
        for idx in range(0, len(out_slots), 2):
            if idx + 1 < len(out_slots):
                new_out.append(len(ops))
                ops.append(("MUL", out_slots[idx], out_slots[idx + 1]))
            else:
                new_out.append(len(ops))
                ops.append(("ADD", out_slots[idx], zero_slot))
        add_layer(ops)
        out_slots = new_out

    # Convert s_out in {+1, -1} to Boolean b_out = (1/2) * (1 + (-1)*s_out)
    s_final = out_slots[0]
    add_layer([
        ("ADD", one_slot, zero_slot),        # 0: 1
        ("ADD", half_slot, zero_slot),       # 1: 1/2
        ("MUL", neg1_slot, s_final),         # 2: -s_out
    ])
    add_layer([
        ("ADD", 0, 2),                       # 0: 1 - s_out
        ("ADD", 1, 3),                       # 1: 1/2 + 0 (slot 3 was padded ADD(0,0) = 0!)
    ])
    add_layer([
        ("MUL", 0, 1),                       # output gate 0: (1 - s_out)/2 in {0, 1}
    ])

    # Reverse to GKR top-down convention: layer 0 = output, layer D = input
    layers_td = list(reversed(layers_bu))
    return layers_td


def eval_gkr_circuit(layers_td, x_bits, p=PRIME):
    """Evaluate layered {ADD, MUL} circuit on 6-bit input x_bits.
    Returns values[0..D] where values[0] is output layer and values[D] is 16-wire input layer.
    """
    inp = [0] * 16
    inp[0] = 0
    inp[1] = 1
    inp[2] = p - 1
    inp[3] = INV2
    for i in range(6):
        inp[4 + i] = (1 - 2 * x_bits[i]) % p
    vals_bu = [inp]
    for layer in reversed(layers_td):
        prev = vals_bu[-1]
        cur = []
        for op, b, c in layer:
            if op == "ADD":
                cur.append((prev[b] + prev[c]) % p)
            else:
                cur.append((prev[b] * prev[c]) % p)
        vals_bu.append(cur)
    return list(reversed(vals_bu))


def eq_table_mod(z_vec, p=PRIME):
    """Compute eq(z, g) for all g in {0, ..., 2^k - 1} mod p (LSB-first indexing matching eval_mle_mod)."""
    tab = [1]
    for r in reversed(z_vec):
        one_m_r = (1 - r) % p
        nxt = [0] * (len(tab) * 2)
        for idx, v in enumerate(tab):
            nxt[2 * idx] = (v * one_m_r) % p
            nxt[2 * idx + 1] = (v * r) % p
        tab = nxt
    return tab


def fold_mle_table(tab, r, p=PRIME):
    """Fold multilinear table along LSB variable with challenge r mod p."""
    one_m_r = (1 - r) % p
    half = len(tab) >> 1
    return [(tab[2 * i] * one_m_r + tab[2 * i + 1] * r) % p for i in range(half)]


def run_gkr_protocol(layers_td, x_bits, rng, cheat_mode="honest", p=PRIME):
    """Run the full layer-by-layer GKR Interactive Proof over F_p.

    cheat_mode:
      - 'honest': honest prover.
      - 'bad_output': prover claims 1 - true_output at layer 0.
      - 'bad_sumcheck': prover corrupts a round-0 sumcheck polynomial at layer 2.
      - 'bad_line': prover corrupts the line restriction polynomial q(t) at layer 2.

    Returns (accepted: bool, total_msg_elems: int, verifier_ops: int, theo_soundness_err: float).
    """
    vals = eval_gkr_circuit(layers_td, x_bits, p)
    depth = len(layers_td)
    true_out = vals[0][0]
    claim = true_out if cheat_mode != "bad_output" else (true_out + 1) % p
    z_vec = []  # layer 0 has width 1 (k_0 = 0)
    msg_elems = 1
    v_ops = 0
    k_sum = 0

    for layer_idx in range(depth):
        layer = layers_td[layer_idx]
        s_next = len(vals[layer_idx + 1])
        k_next = s_next.bit_length() - 1
        k_sum += k_next
        eq_z = eq_table_mod(z_vec, p)

        # Build explicit add_i(z, b, c) and mul_i(z, b, c) tables over (b, c) in {0..s_next-1}^2
        add_mat = [[0] * s_next for _ in range(s_next)]
        mul_mat = [[0] * s_next for _ in range(s_next)]
        for g_idx, (op, b, c) in enumerate(layer):
            w_g = eq_z[g_idx]
            if op == "ADD":
                add_mat[b][c] = (add_mat[b][c] + w_g) % p
            else:
                mul_mat[b][c] = (mul_mat[b][c] + w_g) % p

        # Flatten over 2*k_next binary variables: first k_next bits = b, next k_next bits = c
        # Use bit-order: b_0..b_{k-1}, then c_0..c_{k-1}
        v_next = list(vals[layer_idx + 1])
        # Represent F(b, c) via separate multilinear tables A_b, M_b (length s_next) after folding b,
        # and full 2D tables during b-rounds:
        # Phase 1: fold b (k_next rounds)
        vb_tab = list(v_next)
        # Cur tables indexed by b in [0..len_b-1], c in [0..s_next-1]
        add_cur = [row[:] for row in add_mat]
        mul_cur = [row[:] for row in mul_mat]
        r_b = []
        sc_claim = claim

        for rd in range(k_next):
            half = len(vb_tab) >> 1
            # Evaluate g(t) for t in {0, 1, 2} (individual degree <= 2!)
            ys = [0, 0, 0]
            for t in (0, 1, 2):
                w0 = (1 - t) % p
                w1 = t % p
                acc = 0
                for bi in range(half):
                    vb_t = (vb_tab[2 * bi] * w0 + vb_tab[2 * bi + 1] * w1) % p
                    a0 = add_cur[2 * bi]
                    a1 = add_cur[2 * bi + 1]
                    m0 = mul_cur[2 * bi]
                    m1 = mul_cur[2 * bi + 1]
                    for ci in range(s_next):
                        vc = v_next[ci]
                        a_t = (a0[ci] * w0 + a1[ci] * w1) % p
                        m_t = (m0[ci] * w0 + m1[ci] * w1) % p
                        acc = (acc + a_t * (vb_t + vc) + m_t * vb_t * vc) % p
                ys[t] = acc
            coeffs = lagrange_interpolate_mod([0, 1, 2], ys, p)
            if cheat_mode == "bad_sumcheck" and layer_idx == 2 and rd == 0:
                # Forge polynomial satisfying g(0) + g(1) == sc_claim but wrong quadratic term
                bump = rng.randrange(1, p)
                coeffs[2] = (coeffs[2] + bump) % p
                coeffs[1] = (coeffs[1] - bump) % p
            msg_elems += 3
            g0 = poly_eval_mod(coeffs, 0, p)
            g1 = poly_eval_mod(coeffs, 1, p)
            v_ops += 7
            if (g0 + g1) % p != sc_claim:
                return False, msg_elems, v_ops, (5.0 * k_sum) / p
            r_val = rng.randrange(p)
            r_b.append(r_val)
            sc_claim = poly_eval_mod(coeffs, r_val, p)
            v_ops += 4
            # Fold vb_tab, add_cur, mul_cur along b
            w0 = (1 - r_val) % p
            vb_tab = [(vb_tab[2 * bi] * w0 + vb_tab[2 * bi + 1] * r_val) % p for bi in range(half)]
            add_cur = [
                [(add_cur[2 * bi][ci] * w0 + add_cur[2 * bi + 1][ci] * r_val) % p for ci in range(s_next)]
                for bi in range(half)
            ]
            mul_cur = [
                [(mul_cur[2 * bi][ci] * w0 + mul_cur[2 * bi + 1][ci] * r_val) % p for ci in range(s_next)]
                for bi in range(half)
            ]

        vb_star = vb_tab[0]
        add_c = add_cur[0]
        mul_c = mul_cur[0]
        vc_tab = list(v_next)
        r_c = []

        # Phase 2: fold c (k_next rounds)
        for _ in range(k_next):
            half = len(vc_tab) >> 1
            ys = [0, 0, 0]
            for t in (0, 1, 2):
                w0 = (1 - t) % p
                w1 = t % p
                acc = 0
                for ci in range(half):
                    vc_t = (vc_tab[2 * ci] * w0 + vc_tab[2 * ci + 1] * w1) % p
                    a_t = (add_c[2 * ci] * w0 + add_c[2 * ci + 1] * w1) % p
                    m_t = (mul_c[2 * ci] * w0 + mul_c[2 * ci + 1] * w1) % p
                    acc = (acc + a_t * (vb_star + vc_t) + m_t * vb_star * vc_t) % p
                ys[t] = acc
            coeffs = lagrange_interpolate_mod([0, 1, 2], ys, p)
            msg_elems += 3
            g0 = poly_eval_mod(coeffs, 0, p)
            g1 = poly_eval_mod(coeffs, 1, p)
            v_ops += 7
            if (g0 + g1) % p != sc_claim:
                return False, msg_elems, v_ops, (5.0 * k_sum) / p
            r_val = rng.randrange(p)
            r_c.append(r_val)
            sc_claim = poly_eval_mod(coeffs, r_val, p)
            v_ops += 4
            vc_tab = fold_mle_table(vc_tab, r_val, p)
            add_c = fold_mle_table(add_c, r_val, p)
            mul_c = fold_mle_table(mul_c, r_val, p)

        # Line restriction ell(t) = (1 - t)*r_b + t*r_c, degree <= k_next
        q_xs = list(range(k_next + 1))
        q_ys = []
        for t in q_xs:
            pt = [((1 - t) * r_b[j] + t * r_c[j]) % p for j in range(k_next)]
            val_t, _ = eval_mle_mod(v_next, k_next, pt, p)
            q_ys.append(val_t)
        q_coeffs = lagrange_interpolate_mod(q_xs, q_ys, p)
        if cheat_mode == "bad_line" and layer_idx == 2 and k_next >= 2:
            # Corrupt q(t) while keeping q(0) and q(1) unchanged: add c * t * (t - 1)
            bump = rng.randrange(1, p)
            q_coeffs[2] = (q_coeffs[2] + bump) % p
            q_coeffs[1] = (q_coeffs[1] - bump) % p
        msg_elems += k_next + 1

        # Verifier checks wiring predicate at (z_vec, r_b, r_c) against q(0), q(1)
        eq_b = eq_table_mod(r_b, p)
        eq_c = eq_table_mod(r_c, p)
        add_eval = 0
        mul_eval = 0
        for g_idx, (op, b_i, c_i) in enumerate(layer):
            term = (eq_z[g_idx] * eq_b[b_i]) % p
            term = (term * eq_c[c_i]) % p
            if op == "ADD":
                add_eval = (add_eval + term) % p
            else:
                mul_eval = (mul_eval + term) % p
            v_ops += 3
        q0 = poly_eval_mod(q_coeffs, 0, p)
        q1 = poly_eval_mod(q_coeffs, 1, p)
        rhs = (add_eval * (q0 + q1) + mul_eval * q0 * q1) % p
        v_ops += 2 * (k_next + 1) + 5
        if rhs != sc_claim:
            return False, msg_elems, v_ops, (5.0 * k_sum) / p

        # Collapse two claims into one via random point r_star on line ell
        r_star = rng.randrange(p)
        z_vec = [((1 - r_star) * r_b[j] + r_star * r_c[j]) % p for j in range(k_next)]
        claim = poly_eval_mod(q_coeffs, r_star, p)
        v_ops += 4 * k_next + 2 * k_next

    # Input layer check: verifier evaluates tilde{V}_D(z_vec) directly from input x_bits
    inp_val, inp_ops = eval_mle_mod(vals[depth], len(z_vec), z_vec, p)
    v_ops += inp_ops + 1
    return (inp_val == claim), msg_elems, v_ops, (5.0 * k_sum) / p


def verify_santhanam_padding():
    """Verify Santhanam's bijective N = 2^ell + m unique-decoding arithmetic for MA/1."""
    results = []
    d_prover = 2  # fixed prover-overhead exponent d
    for k in (2, 3, 5):
        m = 50
        # Super-polynomial s(m) = 2^m exceeds both (3m)^{k+1} and 3^{k(k+1)}
        s_m = 1 << m
        t_m = math.ceil(s_m ** (1.0 / (k + 1)))
        ell = math.ceil(math.log2(t_m))
        n_pad = (1 << ell) + m
        # Unique decoding from N alone (ZERO advice bits needed for m!)
        ell_dec = n_pad.bit_length() - 1
        m_dec = n_pad - (1 << ell_dec)
        assert ell_dec == ell and m_dec == m
        assert n_pad ** k < s_m, "Circuit lower bound N^k < s(m) failed"
        assert (s_m ** d_prover) <= (n_pad ** (d_prover * (k + 1))), "MA prover poly bound failed"
        results.append((k, m, s_m, n_pad, n_pad ** k, s_m ** d_prover, n_pad ** (d_prover * (k + 1))))
    return results


# =============================================================================
# PROBE 2: MIP* = RE, CHSH, Magic Square, Pauli Rigidity, & Signaling Collapse
# =============================================================================

PAULI_I = np.array([[1, 0], [0, 1]], dtype=np.complex128)
PAULI_X = np.array([[0, 1], [1, 0]], dtype=np.complex128)
PAULI_Y = np.array([[0, -1j], [1j, 0]], dtype=np.complex128)
PAULI_Z = np.array([[1, 0], [0, -1]], dtype=np.complex128)


def run_chsh_probe():
    """Exact classical, quantum, SOS Tsirelson, and anticommutation rigidity probe for CHSH."""
    # Exhaustive classical check over all 16 deterministic strategies
    best_classical = 0.0
    for strat_a in range(4):
        for strat_b in range(4):
            wins = 0
            for x in (0, 1):
                for y in (0, 1):
                    a = (strat_a >> x) & 1
                    b = (strat_b >> y) & 1
                    if (a ^ b) == (x & y):
                        wins += 1
            best_classical = max(best_classical, wins / 4.0)

    # Exact quantum EPR strategy
    phi_plus = np.array([1.0, 0.0, 0.0, 1.0], dtype=np.complex128) / math.sqrt(2.0)
    a0, a1 = PAULI_Z, PAULI_X
    b0 = (PAULI_Z + PAULI_X) / math.sqrt(2.0)
    b1 = (PAULI_Z - PAULI_X) / math.sqrt(2.0)

    def corr(op_a, op_b):
        return float(np.real(np.vdot(phi_plus, np.kron(op_a, op_b) @ phi_plus)))

    beta_val = corr(a0, b0) + corr(a0, b1) + corr(a1, b0) - corr(a1, b1)
    omega_q = 0.5 + beta_val / 8.0

    # Exact SOS verification: 2*sqrt(2)*I - beta == (1/sqrt(2))[(A0 - (B0+B1)/sqrt(2))^2 + (A1 - (B0-B1)/sqrt(2))^2]
    a0_t = np.kron(a0, PAULI_I)
    a1_t = np.kron(a1, PAULI_I)
    b0_t = np.kron(PAULI_I, b0)
    b1_t = np.kron(PAULI_I, b1)
    beta_op = a0_t @ (b0_t + b1_t) + a1_t @ (b0_t - b1_t)
    lhs = 2.0 * math.sqrt(2.0) * np.eye(4, dtype=np.complex128) - beta_op
    r0 = a0_t - (b0_t + b1_t) / math.sqrt(2.0)
    r1 = a1_t - (b0_t - b1_t) / math.sqrt(2.0)
    rhs = (r0 @ r0 + r1 @ r1) / math.sqrt(2.0)
    sos_err = float(np.max(np.abs(lhs - rhs)))

    # Anticommutation stability sweep: rotate A1 toward Z by angle theta
    c_chsh = 4.0 * (math.sqrt(2.0) + 1.0) * (2.0 ** 0.25)
    sweep = []
    for theta in (0.0, 0.01, 0.05, 0.15, 0.35, 0.70):
        a1_p = math.cos(theta) * PAULI_X + math.sin(theta) * PAULI_Z
        val_p = corr(a0, b0) + corr(a0, b1) + corr(a1_p, b0) - corr(a1_p, b1)
        win_p = 0.5 + val_p / 8.0
        eps = max(0.0, omega_q - win_p)
        anti_op = np.kron(a0 @ a1_p + a1_p @ a0, PAULI_I)
        anti_norm = float(np.linalg.norm(anti_op @ phi_plus))
        bound = c_chsh * math.sqrt(eps)
        assert anti_norm <= bound + 1e-12
        sweep.append((theta, win_p, eps, anti_norm, bound))

    return best_classical, omega_q, sos_err, c_chsh, sweep


def build_magic_square_paulis():
    """Exact 3x3 real-symmetric 4x4 two-qubit Pauli observables for Mermin-Peres Magic Square."""
    i2, x2, y2, z2 = PAULI_I, PAULI_X, PAULI_Y, PAULI_Z
    grid = [
        [np.kron(x2, i2), np.kron(i2, x2), np.kron(x2, x2)],
        [np.kron(i2, z2), np.kron(z2, i2), np.kron(z2, z2)],
        [np.kron(x2, z2), np.kron(z2, x2), np.kron(y2, y2)],
    ]
    return grid


def run_magic_square_and_rigidity_probe():
    """Verify Magic Square classical 8/9 vs quantum 1.0000 and 18*sqrt(eps) Pauli rigidity."""
    # Valid 3-bit triples in {+1, -1}: even parity (prod=+1) vs odd parity (prod=-1)
    even_triples = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    odd_triples = [(-1, -1, -1), (-1, 1, 1), (1, -1, 1), (1, 1, -1)]

    # Exhaustive check over all 4^3 * 4^3 = 4096 deterministic strategies
    best_wins = 0
    for r0 in range(4):
        for r1 in range(4):
            for r2 in range(4):
                rows = (even_triples[r0], even_triples[r1], even_triples[r2])
                for c0 in range(4):
                    for c1 in range(4):
                        for c2 in range(4):
                            cols = (even_triples[c0], even_triples[c1], odd_triples[c2])
                            wins = sum(
                                1 for r in range(3) for c in range(3) if rows[r][c] == cols[c][r]
                            )
                            if wins > best_wins:
                                best_wins = wins
    omega_c = best_wins / 9.0

    # Quantum strategy on 2 EPR pairs |Phi^+>^{x2} = (1/2) sum_{u in {0..3}} |u>|u>
    grid = build_magic_square_paulis()
    eye4 = np.eye(4, dtype=np.complex128)
    # Check row commutativity & products (+I, +I, +I) and col commutativity & products (+I, +I, -I)
    for r in range(3):
        for c1 in range(3):
            for c2 in range(c1 + 1, 3):
                assert float(np.max(np.abs(grid[r][c1] @ grid[r][c2] - grid[r][c2] @ grid[r][c1]))) < 1e-14
        prod_r = grid[r][0] @ grid[r][1] @ grid[r][2]
        assert float(np.max(np.abs(prod_r - eye4))) < 1e-14
    for c in range(3):
        for r1 in range(3):
            for r2 in range(r1 + 1, 3):
                assert float(np.max(np.abs(grid[r1][c] @ grid[r2][c] - grid[r2][c] @ grid[r1][c]))) < 1e-14
        prod_c = grid[0][c] @ grid[1][c] @ grid[2][c]
        target = -eye4 if c == 2 else eye4
        assert float(np.max(np.abs(prod_c - target))) < 1e-14

    # On |Phi^+>^{x2}, <Phi^+^{x2}| A x B |Phi^+^{x2}> = (1/4) Tr(A B^T)
    cell_wins = []
    for r in range(3):
        for c in range(3):
            exp_val = float(np.real(np.trace(grid[r][c] @ grid[r][c].T))) / 4.0
            cell_wins.append(0.5 * (1.0 + exp_val))
    omega_q = sum(cell_wins) / 9.0

    # Pauli Braiding / Anticommutation Rigidity Sweep on 4x4 matrices:
    # Perturb column 0 of Bob by rotating qubit 1 (I x Z <-> I x X) by angle theta,
    # keeping exact column commutativity and products (+I, +I, -I)!
    # Under U_theta = exp(-i theta/2 (I x Y)):
    #   I x Z -> cos(theta)(I x Z) - sin(theta)(I x X),  X x I -> X x I,  X x Z -> X x (cos Z - sin X).
    # Note col 0 still commutes pairwise & has product +I, while {B_{1,0}, B_{0,1}} = -2 sin(theta) I!
    sweep = []
    for theta in (0.0, 0.005, 0.02, 0.08, 0.25, 0.60):
        u_rot = math.cos(theta / 2.0) * eye4 - 1j * math.sin(theta / 2.0) * np.kron(PAULI_I, PAULI_Y)
        b_grid = [[grid[r][c].copy() for c in range(3)] for r in range(3)]
        for r in range(3):
            b_grid[r][0] = u_rot @ grid[r][0] @ u_rot.conj().T
        # Verify perturbed col 0 still obeys all Magic Square column constraints
        assert float(np.max(np.abs(b_grid[0][0] @ b_grid[1][0] @ b_grid[2][0] - eye4))) < 1e-13
        # Exact win prob on |Phi^+>^{x2}
        wins_p = 0.0
        for r in range(3):
            for c in range(3):
                corr_rc = float(np.real(np.trace(grid[r][c] @ b_grid[r][c].T))) / 4.0
                wins_p += 0.5 * (1.0 + corr_rc)
        win_prob = wins_p / 9.0
        eps = max(0.0, 1.0 - win_prob)
        anti_op = b_grid[1][0] @ b_grid[0][1] + b_grid[0][1] @ b_grid[1][0]
        # ||(I x M)|Phi^+^{x2}>||_2 == (1/sqrt(4)) ||M||_F
        norm_state = float(np.linalg.norm(anti_op, "fro")) / 2.0
        bound = 18.0 * math.sqrt(eps)
        assert norm_state <= bound + 1e-12
        sweep.append((theta, win_prob, eps, norm_state, bound))

    return omega_c, omega_q, sweep


def run_signaling_collapse_probe():
    """Verify exact 1-bit communication & single-DAG collapse of CHSH and Magic Square."""
    # 1. CHSH: 1-AND-gate single DAG C(x, y) = (0, x & y), equivalently 1 crossing bit m = x
    chsh_wins = 0
    for x in (0, 1):
        for y in (0, 1):
            a = 0
            b = x & y
            if (a ^ b) == (x & y):
                chsh_wins += 1

    # 2. Magic Square: 1 single crossing bit m(r) = 1[r == 2] wins 9/9 cells!
    ms_wins = 0
    for r in range(3):
        msg = 1 if r == 2 else 0
        a_row = (1, 1, 1)  # product == +1
        assert a_row[0] * a_row[1] * a_row[2] == 1
        for c in range(3):
            if c in (0, 1):
                b_col = (1, 1, 1)  # product == +1
            elif msg == 0:
                b_col = (1, 1, -1)  # product == -1, matches r in {0, 1}
            else:
                b_col = (-1, 1, 1)  # product == -1, matches r == 2
            expected_prod = -1 if c == 2 else 1
            assert b_col[0] * b_col[1] * b_col[2] == expected_prod
            if a_row[c] == b_col[r]:
                ms_wins += 1

    return chsh_wins / 4.0, ms_wins / 9.0


# =============================================================================
# PROBE 3: Raz-Tal Forrelation & Quantum Stabilizer Magic vs Rule #0
# =============================================================================

def unitary_hadamard(m):
    """Exact 2^m x 2^m unitary Walsh-Hadamard matrix H^{tensor m}."""
    h = np.array([[1.0]], dtype=np.float64)
    for _ in range(m):
        h = np.block([[h, h], [h, -h]]) / math.sqrt(2.0)
    return h


def run_forrelation_probe():
    """Verify exact 2-query quantum Forrelation circuit and Raz-Tal D_Forr vs U separation."""
    rng = np.random.default_rng(20261214)
    rows = []
    for m in (1, 2, 3, 4):
        m_dim = 1 << m
        n_bits = 2 * m_dim
        h_mat = unitary_hadamard(m)

        # Exact statevector verification on a concrete pair (f, g)
        f_test = rng.choice([-1.0, 1.0], size=m_dim)
        g_test = rng.choice([-1.0, 1.0], size=m_dim)
        psi = np.zeros(m_dim, dtype=np.float64)
        psi[0] = 1.0
        psi = h_mat @ psi
        psi = g_test * psi
        psi = h_mat @ psi
        psi = f_test * psi
        psi = h_mat @ psi
        amp0 = float(psi[0])
        phi_exact = float(np.sum(f_test * (h_mat @ g_test))) / m_dim
        assert abs(amp0 - phi_exact) < 1e-14

        # Raz-Tal truncated-Gaussian distribution vs Uniform
        eps = 0.25 if m == 1 else 1.0 / (2.0 * math.log(n_bits))
        trials = 16000
        x_g = rng.normal(0.0, math.sqrt(eps), size=(trials, m_dim))
        y_g = x_g @ h_mat.T
        px = np.clip(x_g, -1.0, 1.0)
        py = np.clip(y_g, -1.0, 1.0)
        f_d = np.where(rng.random((trials, m_dim)) < 0.5 * (1.0 + px), 1.0, -1.0)
        g_d = np.where(rng.random((trials, m_dim)) < 0.5 * (1.0 + py), 1.0, -1.0)
        phi_d = np.sum(f_d * (g_d @ h_mat.T), axis=1) / m_dim

        f_u = rng.choice([-1.0, 1.0], size=(trials, m_dim))
        g_u = rng.choice([-1.0, 1.0], size=(trials, m_dim))
        phi_u = np.sum(f_u * (g_u @ h_mat.T), axis=1) / m_dim

        q_acc_d = float(np.mean(0.5 * (1.0 + phi_d)))
        q_acc_u = float(np.mean(0.5 * (1.0 + phi_u)))
        q_sq_d = float(np.mean(phi_d ** 2))
        q_sq_u = float(np.mean(phi_u ** 2))
        cov_fg = (f_d.T @ g_d) / trials
        max_cov2 = float(np.max(np.abs(cov_fg)))
        theo_cov2 = eps / math.sqrt(m_dim)
        rows.append((m, n_bits, eps, q_acc_d, q_acc_u, q_sq_d, q_sq_u, max_cov2, theo_cov2))
    return rows


def fourier_and_magic_stats(tt, n):
    """Exact Fourier L_1, L_{1,2}, L_{1,3}, Stabilizer Renyi Entropy M_2, and Pauli L_1 norm D."""
    size = 1 << n
    f = np.asarray(tt, dtype=np.int8)
    s = 1.0 - 2.0 * f
    w = fwht_np(s) / size
    pop = np.array([x.bit_count() for x in range(size)], dtype=np.int32)
    l1 = float(np.sum(np.abs(w)))
    l1_2 = float(np.sum(np.abs(w[pop == 2])))
    l1_3 = float(np.sum(np.abs(w[pop == 3])))

    idx = np.arange(size, dtype=np.int32)
    sum4 = 0.0
    sum1 = 0.0
    chunk = min(size, 256)
    for a0 in range(0, size, chunk):
        a1 = min(size, a0 + chunk)
        a = np.arange(a0, a1, dtype=np.int32)[:, None]
        da = s[idx[None, :]] * s[idx[None, :] ^ a]
        wa = fwht_np(da) / size
        sum4 += float(np.sum(wa ** 4))
        sum1 += float(np.sum(np.abs(wa)))

    u3_8 = sum4 / size
    m2 = -math.log2(max(u3_8, 1e-30))
    if abs(m2) < 1e-12:
        m2 = 0.0
    d_pauli = sum1 / size
    wt = int(np.sum(f))
    return {
        "deg": anf_degree(tt, n),
        "p": wt / size,
        "l1": l1,
        "l1_2": l1_2,
        "l1_3": l1_3,
        "u3_8": u3_8,
        "m2": m2,
        "d_pauli": d_pauli,
        "log2_d": math.log2(max(d_pauli, 1e-30)),
    }


def direct_gowers_u3_pow8(tt, n):
    """Independent brute-force O(2^{3n}) verification of ||(-1)^f||_{U^3}^8 via 3rd derivatives."""
    size = 1 << n
    s = 1.0 - 2.0 * np.asarray(tt, dtype=np.int8)
    idx = np.arange(size, dtype=np.int32)
    acc = 0.0
    for h1 in range(size):
        d1 = s * s[idx ^ h1]
        for h2 in range(size):
            d12 = d1 * d1[idx ^ h2]
            # E_{x, h3}[d12(x) d12(x^h3)] = (mean(d12))^2
            m = float(np.mean(d12))
            acc += m * m
    return acc / (size * size)


def verify_clifford_mc3_to_2ccz():
    """Verify exact unitary Clifford equivalence:
    CZ_{4,5} (I^{tensor 4} tensor H tensor H) |(x0*x1 ^ x4)(x2*x3 ^ x5)> == |x0*x1*x4> tensor |x2*x3*x5>.
    """
    tt_l = [
        ((((x >> 0) & 1) & ((x >> 1) & 1)) ^ ((x >> 4) & 1))
        & ((((x >> 2) & 1) & ((x >> 3) & 1)) ^ ((x >> 5) & 1))
        for x in range(64)
    ]
    tt_r = [
        (((x >> 0) & 1) & ((x >> 1) & 1) & ((x >> 4) & 1))
        ^ (((x >> 2) & 1) & ((x >> 3) & 1) & ((x >> 5) & 1))
        for x in range(64)
    ]
    psi_l = (1.0 - 2.0 * np.asarray(tt_l, dtype=np.float64)) / 8.0
    psi_r = (1.0 - 2.0 * np.asarray(tt_r, dtype=np.float64)) / 8.0
    h2 = unitary_hadamard(2)
    psi_h = (h2 @ psi_l.reshape(4, 16)).reshape(64)
    cz = np.array([-1.0 if ((x >> 4) & 3) == 3 else 1.0 for x in range(64)], dtype=np.float64)
    psi_out = cz * psi_h
    return float(np.max(np.abs(psi_out - psi_r)))


def verify_mc4_stabilizer_decomposition():
    """Explicitly decompose |MC4_KILLER_6> into <= 8 orthogonal stabilizer states
    via the 2^{4-1} = 8 affine fibers V_alpha of (u_1, u_2, u_3) = alpha in F_2^3.
    """
    n = 6
    size = 1 << n
    wires = [[(x >> i) & 1 for x in range(size)] for i in range(n)]
    u_vals = []
    for m1, c1, m2, c2 in MC4_KILLER_6_GATES:
        u = [c1] * size
        v = [c2] * size
        for idx, w in enumerate(wires):
            if (m1 >> idx) & 1:
                for x in range(size):
                    u[x] ^= w[x]
            if (m2 >> idx) & 1:
                for x in range(size):
                    v[x] ^= w[x]
        u_vals.append(u)
        wires.append([u[x] & v[x] for x in range(size)])
    tt = eval_mc_dag(n, MC4_KILLER_6_GATES, MC4_KILLER_6_OUT)
    psi_target = (1.0 - 2.0 * np.asarray(tt, dtype=np.float64)) / math.sqrt(size)

    # Partition F_2^6 by (u_1(x), u_2(x), u_3(x))
    fibers = {}
    for x in range(size):
        key = (u_vals[0][x], u_vals[1][x], u_vals[2][x])
        fibers.setdefault(key, []).append(x)

    recon = np.zeros(size, dtype=np.float64)
    coeffs = []
    fiber_info = []
    for key, pts in sorted(fibers.items()):
        # Verify affine subspace: pts = x0 + W (closed under triple XOR)
        x0 = pts[0]
        pt_set = set(pts)
        for a in pts:
            for b in pts:
                assert (a ^ b ^ x0) in pt_set, f"Fiber {key} is not an affine subspace!"
        # Verify deg(f|_{V_alpha}) <= 2: all 3rd discrete derivatives vanish on W
        w_vecs = [a ^ x0 for a in pts]
        for h1 in w_vecs:
            for h2 in w_vecs:
                for h3 in w_vecs:
                    d3 = (
                        tt[x0]
                        ^ tt[x0 ^ h1]
                        ^ tt[x0 ^ h2]
                        ^ tt[x0 ^ h3]
                        ^ tt[x0 ^ h1 ^ h2]
                        ^ tt[x0 ^ h1 ^ h3]
                        ^ tt[x0 ^ h2 ^ h3]
                        ^ tt[x0 ^ h1 ^ h2 ^ h3]
                    )
                    assert d3 == 0, f"Fiber {key} has degree > 2!"
        phi_a = np.zeros(size, dtype=np.float64)
        inv_sqrt = 1.0 / math.sqrt(len(pts))
        for x in pts:
            phi_a[x] = (-1.0 if tt[x] else 1.0) * inv_sqrt
        c_a = math.sqrt(len(pts) / size)
        coeffs.append(c_a)
        recon += c_a * phi_a
        fiber_info.append((key, len(pts), c_a * c_a))

    recon_err = float(np.linalg.norm(recon - psi_target))
    xi_upper = float(sum(coeffs) ** 2)
    f_stab_lower = float(max(c * c for c in coeffs))
    return len(fibers), recon_err, xi_upper, f_stab_lower, fiber_info


def verify_kloosterman_splitting():
    """Verify exact Kloosterman splitting for GF(2^n) inversion across n=6, 7, 8
    and asymptotic 2^n * ||(-1)^{GF_INV_n}||_{U^3}^8 -> 6 across n=4..10.
    """
    split_checks = []
    for n in (6, 7, 8):
        mul, inv_tab, tr = gf2n_ops(n)
        size = 1 << n

        def kloosterman(alpha):
            return sum(-1 if tr(u ^ mul(alpha, inv_tab[u])) else 1 for u in range(1, size))

        # Verify on representative nonzero shifts a in {1, 2, 3} across ALL b != 0 with Tr(ab)=0
        ok = 0
        total = 0
        # Precompute Kloosterman cache for speed
        k_cache = [kloosterman(alpha) for alpha in range(size)]
        # Precompute Artin-Schreier map c -> c^2 + c
        as_root = {}
        for c in range(size):
            val = mul(c, c) ^ c
            if val not in as_root:
                as_root[val] = c
        for a in (1, 2, 3):
            endpts = 2 * (-1 if tr(inv_tab[a]) else 1)
            inv_a = inv_tab[a]
            for b in range(1, size):
                ab = mul(a, b)
                if tr(ab) != 0:
                    continue
                c = as_root[ab]
                s_val = sum(
                    -1 if tr(inv_tab[x] ^ inv_tab[x ^ a] ^ mul(b, x)) else 1
                    for x in range(size)
                )
                pred = endpts + k_cache[mul(mul(c, c), inv_a)] + k_cache[mul(mul(c ^ 1, c ^ 1), inv_a)]
                total += 1
                if s_val == pred:
                    ok += 1
        split_checks.append((n, ok, total))

    scaling = []
    for n in range(4, 11):
        tt = gf_inv_table(n)
        st = fourier_and_magic_stats(tt, n)
        size = 1 << n
        scaling.append((n, st["m2"], n - st["m2"], size * st["u3_8"], st["d_pauli"]))
    return split_checks, scaling


def run_mc_magic_sweeps():
    """Sweep random unrestricted MC <= s DAGs vs random Boolean functions."""
    rand_stats = {}
    for n in (6, 7):
        m2s, ds = [], []
        for i in range(40):
            rng = random.Random(202600 + 100 * n + i)
            tt = [rng.randint(0, 1) for _ in range(1 << n)]
            st = fourier_and_magic_stats(tt, n)
            m2s.append(st["m2"])
            ds.append(st["d_pauli"])
        rand_stats[n] = (float(np.mean(m2s)), float(min(m2s)), float(max(m2s)), float(np.mean(ds)))

    mc_sweeps = []
    for n, s, trials in ((6, 2, 150), (6, 3, 300), (7, 3, 200), (6, 4, 500), (7, 4, 250), (8, 4, 120)):
        rng = random.Random(9000 + 100 * n + s)
        max_m2, max_d, max_l12 = 0.0, 0.0, 0.0
        for _ in range(trials):
            tt, _, _ = make_random_mc_dag(n, s, rng)
            st = fourier_and_magic_stats(tt, n)
            if st["m2"] > max_m2:
                max_m2 = st["m2"]
            if st["d_pauli"] > max_d:
                max_d = st["d_pauli"]
            if st["l1_2"] > max_l12:
                max_l12 = st["l1_2"]
        mc_sweeps.append((n, s, trials, max_m2, max_d, max_l12))
    return rand_stats, mc_sweeps


# =============================================================================
# Main Execution Driver
# =============================================================================

def main():
    t0 = time.time()
    print("=" * 88)
    print("ALIEN HUNTER #8C — INTERACTIVE PROOFS, QUANTUM NON-LOCALITY, & STABILIZER MAGIC PROBE")
    print("=" * 88)

    suite = build_rule0_suite()
    suite_map = {name: (n, tt) for name, n, tt in suite}

    # -------------------------------------------------------------------------
    # PROBE 1: Sum-Check, GKR, & Santhanam MA/1
    # -------------------------------------------------------------------------
    print("\n[PROBE 1A] Live Sum-Check Protocol over F_10007 (#SAT on 3-CNF, PHP_4_3, CLIQUE3_5V, MC4_KILLER_6)")
    rng_sc = random.Random(8001)

    # 1) Random 3-CNF on n=10 vars, m=28 clauses
    cnf3_clauses = []
    for _ in range(28):
        vs = rng_sc.sample(range(10), 3)
        cnf3_clauses.append([(v, bool(rng_sc.randrange(2))) for v in vs])
    cnf3_degs = [sum(1 for cl in cnf3_clauses if any(v == i for v, _ in cl)) for i in range(10)]
    cnf3_true = sum(
        1 for mask in range(1 << 10)
        if all(any((((mask >> v) & 1) == int(pos)) for v, pos in cl) for cl in cnf3_clauses)
    )

    # 2) PHP_4_3 CNF (12 vars, 22 clauses, UNSAT -> #SAT = 0)
    php_n, php_clauses = make_php_4_3_cnf()
    php_degs = [sum(1 for cl in php_clauses if any(v == i for v, _ in cl)) for i in range(php_n)]
    php_true = 0

    # 3) CLIQUE3_5V (10 vars, 10 triangles -> exact #SAT)
    clq5_tt, clq5_n, clq5_tris = make_clique3_tt(5)
    clq5_degs = [sum(1 for tri in clq5_tris if i in tri) for i in range(clq5_n)]
    clq5_true = sum(clq5_tt)

    # 4) MC4_KILLER_6 (6 vars, exact MLE -> degree 1 per var, #SAT = 32)
    mc4_6_tt = suite_map["MC4_KILLER_6"][1]
    mc4_degs = [1] * 6
    mc4_true = sum(mc4_6_tt)

    sc_targets = [
        ("RAND_3CNF_10", 10, cnf3_degs, lambda pt: eval_cnf_poly_mod(cnf3_clauses, pt), cnf3_true, 20),
        ("PHP_4_3_CNF", php_n, php_degs, lambda pt: eval_cnf_poly_mod(php_clauses, pt), php_true, 8),
        ("CLIQUE3_5V", clq5_n, clq5_degs, lambda pt: eval_clique3_poly_mod(clq5_tris, pt), clq5_true, 20),
        ("MC4_KILLER_6", 6, mc4_degs, lambda pt: eval_mle_mod(mc4_6_tt, 6, pt), mc4_true, 200),
    ]
    print(f"  {'Instance':14s} {'n':>2s} {'#SAT':>5s} {'sum_d':>5s} {'SZ_err':>8s} {'Honest':>9s} {'RandCh':>9s} {'PackCh':>9s} {'MsgF':>5s} {'V_ops':>6s}")
    for name, n_v, degs, oracle_fn, h_true, n_trials in sc_targets:
        h_ok, r_rej, p_rej = 0, 0, 0
        msg_c, v_ops = 0, 0
        for _ in range(n_trials):
            ok, msg_c, v_ops = run_sumcheck_protocol(n_v, degs, oracle_fn, h_true, rng_sc, "honest")
            if ok:
                h_ok += 1
            ok_r, _, _ = run_sumcheck_protocol(n_v, degs, oracle_fn, h_true, rng_sc, "random_forge")
            if not ok_r:
                r_rej += 1
            ok_p, _, _ = run_sumcheck_protocol(n_v, degs, oracle_fn, h_true, rng_sc, "root_pack")
            if not ok_p:
                p_rej += 1
        assert h_ok == n_trials, f"Honest Sum-Check failed on {name}!"
        sz_bound = sum(degs) / PRIME
        print(
            f"  {name:14s} {n_v:2d} {h_true:5d} {sum(degs):5d} {sz_bound:8.5f} "
            f"{h_ok:3d}/{n_trials:<3d}   {r_rej:3d}/{n_trials:<3d}   {p_rej:3d}/{n_trials:<3d}   {msg_c:5d} {v_ops:6d}"
        )

    # Extra high-sample root-packing empirical vs theoretical d_0/p check on MC4_KILLER_6 (fast, n=6)
    pack_trials = 2000
    pack_acc = 0
    for _ in range(pack_trials):
        ok_p, _, _ = run_sumcheck_protocol(6, mc4_degs, lambda pt: eval_mle_mod(mc4_6_tt, 6, pt), mc4_true, rng_sc, "root_pack")
        if ok_p:
            pack_acc += 1
    print(f"  High-sample root-pack cheat check on MC4_KILLER_6 ({pack_trials} trials): accepted={pack_acc} ({pack_acc/pack_trials:.5f} vs SZ d_0/p={1/PRIME:.5f})")

    print("\n[PROBE 1B] Live GKR Layer-by-Layer Interactive Proof on Layered {ADD, MUL} Circuit for MC4_KILLER_6")
    layers_td = build_layered_mc4_killer_6_circuit()
    widths = [len(layer) for layer in layers_td]
    # Verify exact agreement with MC4_KILLER_6 truth table on ALL 64/64 inputs!
    for x in range(64):
        xb = [(x >> i) & 1 for i in range(6)]
        out_v = eval_gkr_circuit(layers_td, xb)[0][0]
        assert out_v == mc4_6_tt[x], f"GKR circuit mismatch at x={x}: {out_v} vs {mc4_6_tt[x]}"
    print(f"  Compiled MC4_KILLER_6 -> Depth D={len(layers_td)}, max width={max(widths)}, total gates={sum(widths)}, verified 64/64 inputs EXACT!")

    rng_gkr = random.Random(8002)
    gkr_honest_ok = 0
    gkr_msg, gkr_vops, gkr_err = 0, 0, 0.0
    for x in range(64):
        xb = [(x >> i) & 1 for i in range(6)]
        ok, gkr_msg, gkr_vops, gkr_err = run_gkr_protocol(layers_td, xb, rng_gkr, "honest")
        if ok:
            gkr_honest_ok += 1
    assert gkr_honest_ok == 64

    cheat_modes = ("bad_output", "bad_sumcheck", "bad_line")
    cheat_res = {}
    for cm in cheat_modes:
        rej = 0
        for t in range(100):
            xb = [(t >> i) & 1 for i in range(6)]
            ok, _, _, _ = run_gkr_protocol(layers_td, xb, rng_gkr, cm)
            if not ok:
                rej += 1
        cheat_res[cm] = rej
        assert rej >= 98, f"Cheating mode {cm} rejected too rarely: {rej}/100"
    print(f"  Honest prover: {gkr_honest_ok}/64 accepted (100.0%) | Msg={gkr_msg} field elems | Verifier ops={gkr_vops} | Soundness err <= {gkr_err:.5f}")
    print(f"  Cheating rejections (100 trials each): bad_output={cheat_res['bad_output']}/100, bad_sumcheck={cheat_res['bad_sumcheck']}/100, bad_line={cheat_res['bad_line']}/100")

    print("\n[PROBE 1C] Santhanam MA/1 ⊄ SIZE(n^k) Unique-Decoding Padding Check (N = 2^ell + m)")
    for k, m, s_m, n_pad, nk, prov_sz, poly_lim in verify_santhanam_padding():
        print(f"  k={k}, m={m}: s(m)=2^{m}={s_m:,} | N={n_pad:,} | N^k={nk:,} < s(m) | Prover s(m)^2={prov_sz:,} <= N^{2*(k+1)}={poly_lim:,}")

    # -------------------------------------------------------------------------
    # PROBE 2: MIP* = RE, CHSH, Magic Square, Rigidity, & Signaling Collapse
    # -------------------------------------------------------------------------
    print("\n[PROBE 2A] CHSH Non-Local Game, Exact SOS Tsirelson Identity, & Anticommutation Self-Test")
    wc_chsh, wq_chsh, sos_err, c_chsh, chsh_sweep = run_chsh_probe()
    assert abs(wc_chsh - 0.75) < 1e-14
    assert abs(wq_chsh - math.cos(math.pi / 8.0) ** 2) < 1e-14
    assert sos_err < 1e-14
    print(f"  Classical max (16 strats): {wc_chsh:.6f} (3/4) | Quantum EPR: {wq_chsh:.6f} (cos^2(pi/8)) | SOS residual: {sos_err:.2e}")
    print(f"  CHSH Anticommutation Stability ||{{A0,A1}}|psi>|| <= {c_chsh:.4f}*sqrt(eps):")
    for theta, win_p, eps, norm_v, bnd in chsh_sweep:
        print(f"    theta={theta:5.2f}: win={win_p:.6f} | eps={eps:.6f} | ||{{A0,A1}}|psi>||={norm_v:.6f} <= {bnd:.6f}")

    print("\n[PROBE 2B] Mermin-Peres Magic Square (4096 strats) & 2-Prover Pauli Braiding Self-Test (4x4)")
    wc_ms, wq_ms, ms_sweep = run_magic_square_and_rigidity_probe()
    assert abs(wc_ms - 8.0 / 9.0) < 1e-14
    assert abs(wq_ms - 1.0) < 1e-14
    print(f"  Classical max (4096 strats): {wc_ms:.6f} (8/9) | Quantum 2-EPR: {wq_ms:.6f} (exact 1.000000!)")
    print("  Magic Square Anticommutation Stability (1/2)||{B_10, B_01}||_F <= 18*sqrt(eps):")
    for theta, win_p, eps, norm_v, bnd in ms_sweep:
        print(f"    theta={theta:5.3f}: win={win_p:.6f} | eps={eps:.6f} | (1/2)||{{B10,B01}}||_F={norm_v:.6f} <= {bnd:.6f}")

    print("\n[PROBE 2C] No-Signaling vs Single-DAG Chasm (1-Bit Signaling Collapse)")
    chsh_1bit, ms_1bit = run_signaling_collapse_probe()
    assert chsh_1bit == 1.0 and ms_1bit == 1.0
    print(f"  CHSH with 1 crossing bit (MC=1 DAG):         {wc_chsh:.4f} -> {chsh_1bit:.6f} (4/4 EXACT!)")
    print(f"  Magic Square with 1 crossing bit (MC<=2):    {wc_ms:.4f} -> {ms_1bit:.6f} (9/9 EXACT!)")

    # -------------------------------------------------------------------------
    # PROBE 3: Raz-Tal Forrelation & Quantum Stabilizer Magic vs Rule #0
    # -------------------------------------------------------------------------
    print("\n[PROBE 3A] Raz-Tal Forrelation Exact 2-Query Quantum Circuit & D_Forr vs U Separation")
    print(f"  {'m':>2s} {'N':>3s} {'eps':>6s} {'Q_acc(D)':>9s} {'Q_acc(U)':>9s} {'Adv':>8s} {'Phi^2(D)':>9s} {'Phi^2(U)':>9s} {'max|E[fg]|':>10s} {'eps/sqrt(M)':>11s}")
    for m, n_b, eps, qd, qu, sqd, squ, mcov, tcov in run_forrelation_probe():
        print(f"  {m:2d} {n_b:3d} {eps:6.4f} {qd:9.4f} {qu:9.4f} {qd-qu:+8.4f} {sqd:9.4f} {squ:9.4f} {mcov:10.4f} {tcov:11.4f}")

    print("\n[PROBE 3B] Rule #0 Benchmark Suite — Fourier L_{1,k}, Stabilizer Renyi Entropy M_2, & Pauli L_1 Norm D")
    print(f"  {'Function':16s} {'n':>2s} {'deg':>3s} {'p=wt/N':>7s} {'L_1':>7s} {'L_1,2':>7s} {'L_1,3':>7s} {'M_2(bits)':>9s} {'D_Pauli':>8s} {'log2(D)':>7s}")
    stats_map = {}
    for name, n_b, tt in suite:
        st = fourier_and_magic_stats(tt, n_b)
        stats_map[name] = st
        print(
            f"  {name:16s} {n_b:2d} {st['deg']:3d} {st['p']:7.4f} "
            f"{st['l1']:7.4f} {st['l1_2']:7.4f} {st['l1_3']:7.4f} "
            f"{st['m2']:9.4f} {st['d_pauli']:8.4f} {st['log2_d']:7.4f}"
        )

    print("\n[PROBE 3C] Exact Cross-Domain Quantum-Magic Theorems & Rule #0 Autopsy Checks")
    # 1) Independent Gowers U^3 identity check on MC4_KILLER_6, GF_INV_6, FORREL_4
    for chk_name in ("FORREL_4", "MC4_KILLER_6", "GF_INV_6"):
        n_b, tt = suite_map[chk_name]
        u3_direct = direct_gowers_u3_pow8(tt, n_b)
        u3_pauli = stats_map[chk_name]["u3_8"]
        diff = abs(u3_direct - u3_pauli)
        assert diff < 1e-13
        print(f"  [Thm 3.2] M_2 == -8 log2 ||(-1)^f||_U3 on {chk_name:12s}: U3^8={u3_pauli:.8f}, |diff|={diff:.2e}")

    # 2) Clifford equivalence MC=3 <-> |CCZ>^{x2}
    cliff_err = verify_clifford_mc3_to_2ccz()
    assert cliff_err < 1e-14
    print(f"  [Thm 3.4] Clifford Equiv CZ_45(I^4 x H x H)|MC3_2CCZ_6> == |CCZ>^x2: max_err={cliff_err:.2e}, M_2={stats_map['MC3_2CCZ_6']['m2']:.6f} == 2*log2(32/11)={2*math.log2(32/11):.6f}")

    # 3) Explicit MC=4 stabilizer fiber decomposition of MC4_KILLER_6
    n_fib, recon_err, xi_up, f_stab_lo, fib_info = verify_mc4_stabilizer_decomposition()
    assert n_fib <= 8 and recon_err < 1e-14 and xi_up <= 8.0 + 1e-12 and f_stab_lo >= 0.125 - 1e-12
    m2_mc4 = stats_map["MC4_KILLER_6"]["m2"]
    assert m2_mc4 <= -4.0 * math.log2(f_stab_lo) + 1e-12
    fib_sizes = [sz for _, sz, _ in fib_info]
    print(f"  [Thm 3.3] MC4_KILLER_6 exact stabilizer decomposition: {n_fib} affine fibers (sizes={fib_sizes}), recon_err={recon_err:.2e}")
    print(f"            xi <= {xi_up:.4f} (<= 2^3=8) | F_stab >= {f_stab_lo:.4f} (>= 1/8) | M_2={m2_mc4:.4f} <= -4 log2(F_stab)={-4*math.log2(f_stab_lo):.4f} <= 12")

    # 4) Sparsity collapse check on PHP_4_3_MAXSAT
    p_php = stats_map["PHP_4_3_MAXSAT"]["p"]
    m2_php = stats_map["PHP_4_3_MAXSAT"]["m2"]
    m2_sparse_bnd = -8.0 * math.log2(1.0 - 2.0 * p_php)
    assert m2_php <= m2_sparse_bnd + 1e-12
    print(f"  [Thm 3.5] Sparsity Collapse on PHP_4_3_MAXSAT (p=60/4096={p_php:.6f}): M_2={m2_php:.6f} <= -8 log2(1-2p)={m2_sparse_bnd:.6f}")

    # 5) Exact GF_INV_n Kloosterman splitting & 2^n * U^3^8 -> 6 scaling
    split_checks, scaling = verify_kloosterman_splitting()
    for n_f, ok_cnt, tot_cnt in split_checks:
        assert ok_cnt == tot_cnt
        print(f"  [Thm 3.6] GF(2^{n_f}) Kloosterman Splitting S(a,b)=2(-1)^Tr(1/a)+K(c^2/a)+K((c+1)^2/a): {ok_cnt}/{tot_cnt} EXACT!")
    scale_str = " | ".join(f"n={n_f}: {val:.4f}" for n_f, _, _, val, _ in scaling)
    print(f"  [Thm 3.6] 2^n * ||(-1)^{{GF_INV_n}}||_U3^8 -> 6 (vs RAND -> 7): {scale_str}")

    # 6) Unrestricted MC <= 2, 3, 4 magic sweeps vs RAND_6, RAND_7
    rand_stats, mc_sweeps = run_mc_magic_sweeps()
    for n_b, (mean_m2, min_m2, max_m2, mean_d) in rand_stats.items():
        print(f"  RAND_{n_b} (40 samples): M_2 mean={mean_m2:.4f} [{min_m2:.4f}, {max_m2:.4f}] | D_Pauli mean={mean_d:.4f}")
    for n_b, s_g, tr_n, mm2, md, ml12 in mc_sweeps:
        print(f"  Unrestricted MC<={s_g} on n={n_b} ({tr_n:3d} DAGs): max M_2={mm2:.4f}, max D_Pauli={md:.4f}, max L_1,2={ml12:.4f}")

    elapsed = time.time() - t0
    print(f"\nALL ALIEN HUNTER #8C PROBES VERIFIED CLEANLY in {elapsed:.2f}s (exit 0).")


if __name__ == "__main__":
    main()
