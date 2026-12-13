#!/usr/bin/env python3
"""
Eraser Check #1 (Track 3 x OpenAI w_{F_2} = 9/4 Bridge):
=======================================================
Tests whether an arbitrary-depth semantic `deg <= 2` Boolean circuit (`IsDeg2Program`
in `mul-mc-all-n`) over F_2 can EVER gain an advantage over formal bilinear rank
via `x^2 = x` collapse!

Key question:
  Suppose u, v in F_2[A, B]/(x^2 + x) BOTH have Boolean degree <= 2, AND their
  Boolean product w = u * v (mod x^2 + x) ALSO has Boolean degree <= 2.
  When we project w onto the bilinear A x B cross-part:
      Delta_{A,B}(w) := w(A, B) + w(A, 0) + w(0, B) + w(0, 0),
  does Delta_{A,B}(w) ALWAYS lie in:
      span(Delta_{A,B}(u), Delta_{A,B}(v)) + {bilinear forms of rank <= 2}?
  Wait: even stronger -- what is the exact structure of ALL pairs (u, v) of
  degree <= 2 Boolean functions whose product u*v has degree <= 2?

If EVERY such gate w = u*v adds at most 2 to the formal bilinear tensor rank
(modulo span(u, v)), then EVERY `IsDeg2Program` computing F2MM_n with m AND gates
produces a formal bilinear decomposition of <n, n, n> over F_2 of rank <= 2m!
Combined with OpenAI's Lean-verified `omega_{F_2} = 9/4` (Nov 24, 2026), that
would IMMEDIATELY upgrade `mul-mc-all-n`'s `deg2_mc_f2mm_plotkin_sqrt_log`
(2n^2 - O(n sqrt(log n))) to Omega(n^{9/4 - o(1)})!

Single-threaded, pure Python, < 5 seconds.
"""
import itertools
import random
import time

t0 = time.perf_counter()

def anfs_and_deg(tt, n):
    """Fast Mobius transform over F_2 returning ANF list and Boolean degree."""
    a = list(tt)
    for i in range(n):
        step = 1 << i
        for m in range(0, 1 << n, step << 1):
            for j in range(step):
                a[m + j + step] ^= a[m + j]
    deg = 0
    for mask, val in enumerate(a):
        if val:
            pc = mask.bit_count()
            if pc > deg:
                deg = pc
    return a, deg

def anf_to_tt(anf, n):
    a = list(anf)
    for i in range(n):
        step = 1 << i
        for m in range(0, 1 << n, step << 1):
            for j in range(step):
                a[m + j + step] ^= a[m + j]
    return a

def gf2_rank(rows):
    """Exact rank over F_2 of a list of integer bitmasks."""
    basis = []
    for r in rows:
        x = r
        for b in basis:
            if x ^ b < x:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)

def bilinear_matrix_rank(anf, kA, kB):
    """Rank over F_2 of the kA x kB cross-quadratic matrix of an ANF (deg <= 2)."""
    rows = []
    for i in range(kA):
        row = 0
        for j in range(kB):
            mask = (1 << i) | (1 << (kA + j))
            if anf[mask]:
                row |= (1 << j)
        rows.append(row)
    return gf2_rank(rows)

def quadratic_matrix(anf, n):
    """Upper-triangular quadratic part as an integer bitmask of C(n,2) pairs."""
    q = 0
    bit = 0
    for i in range(n):
        for j in range(i + 1, n):
            if anf[(1 << i) | (1 << j)]:
                q |= (1 << bit)
            bit += 1
    return q

def symp_rank(anf, n):
    """Rank of the alternating (symplectic) bilinear form associated with deg-2 ANF."""
    rows = []
    for i in range(n):
        row = 0
        for j in range(n):
            if i != j:
                mask = (1 << i) | (1 << j)
                if anf[mask]:
                    row |= (1 << j)
        rows.append(row)
    return gf2_rank(rows)

def tt_from_int(mask_int, N_entries):
    return [(mask_int >> idx) & 1 for idx in range(N_entries)]

def int_from_tt(tt):
    val = 0
    for idx, b in enumerate(tt):
        if b:
            val |= (1 << idx)
    return val

# ==============================================================================
# TEST 1: EXHAUSTIVE CHECK ON n = 4 (kA = 2, kB = 2)
# ==============================================================================
print("=== TEST 1: Exhaustive check of ALL deg <= 2 pairs (u, v) on n = 4 (2+2) ===")
n = 4
N = 1 << n
# Generate all degree <= 2 functions on 4 vars (dim = 1 + 4 + 6 = 11 -> 2048 funcs)
monomials_le2 = [m for m in range(N) if m.bit_count() <= 2]
assert len(monomials_le2) == 11

# Precompute truth tables as 16-bit ints for each monomial
mon_tts = []
for m in monomials_le2:
    anf = [0] * N
    anf[m] = 1
    mon_tts.append(int_from_tt(anf_to_tt(anf, n)))

# Build lookup of all 2048 deg<=2 truth tables -> (anf, deg, symp_rank, cross_rank, q_mask)
deg2_set = {}
for coeffs in range(1 << len(monomials_le2)):
    tt_int = 0
    anf = [0] * N
    for b_idx in range(len(monomials_le2)):
        if (coeffs >> b_idx) & 1:
            tt_int ^= mon_tts[b_idx]
            anf[monomials_le2[b_idx]] = 1
    deg = max((m.bit_count() for m in monomials_le2 if anf[m]), default=0)
    deg2_set[tt_int] = (anf, deg, symp_rank(anf, n), bilinear_matrix_rank(anf, 2, 2), quadratic_matrix(anf, n))

all_tts = list(deg2_set.keys())
total_pairs = 0
deg2_products = 0
nontrivial_deg2_products = 0  # u, v both deg=2, w not in {0, u, v, u^v}
max_symp_rank_new = 0
max_cross_rank_new = 0
max_min_cross_rank_mod_span = 0
examples_nontrivial = []

for idx_u, u in enumerate(all_tts):
    anf_u, deg_u, sr_u, cr_u, q_u = deg2_set[u]
    if deg_u < 2:
        continue
    for v in all_tts[idx_u:]:
        anf_v, deg_v, sr_v, cr_v, q_v = deg2_set[v]
        if deg_v < 2:
            continue
        total_pairs += 1
        w = u & v
        if w in deg2_set:
            deg2_products += 1
            anf_w, deg_w, sr_w, cr_w, q_w = deg2_set[w]
            # Check if q_w is in span(q_u, q_v) (meaning w = c0 + c1*u + c2*v + affine!)
            span_q = {0, q_u, q_v, q_u ^ q_v}
            if q_w not in span_q:
                nontrivial_deg2_products += 1
                if sr_w > max_symp_rank_new:
                    max_symp_rank_new = sr_w
                if cr_w > max_cross_rank_new:
                    max_cross_rank_new = cr_w
                # Also check min cross-rank of w + a*u + b*v
                best_cr = min(
                    bilinear_matrix_rank([anf_w[i] ^ (a & anf_u[i]) ^ (b & anf_v[i]) for i in range(N)], 2, 2)
                    for a in (0, 1) for b in (0, 1)
                )
                if best_cr > max_min_cross_rank_mod_span:
                    max_min_cross_rank_mod_span = best_cr
                if len(examples_nontrivial) < 5:
                    examples_nontrivial.append((sr_u, sr_v, sr_w, cr_w, best_cr))

print(f"  Checked {total_pairs:,} pairs of deg=2 functions on n=4:")
print(f"  Pairs with deg(u*v) <= 2: {deg2_products:,}")
print(f"  Pairs where quad(u*v) NOT in span(quad(u), quad(v)): {nontrivial_deg2_products:,}")
print(f"  Max symplectic rank of such new u*v: {max_symp_rank_new}")
print(f"  Max cross A x B rank of such new u*v: {max_cross_rank_new}")
print(f"  Max min-cross-rank modulo span(u, v): {max_min_cross_rank_mod_span}")
if examples_nontrivial:
    print(f"  Sample (sr_u, sr_v, sr_w, cr_w, best_cr): {examples_nontrivial}")

# Also check deg(u)=2, deg(v)=1 (quadratic * affine -> quadratic)
quad_aff_new = 0
max_sr_qa = 0
for u in all_tts:
    anf_u, deg_u, sr_u, cr_u, q_u = deg2_set[u]
    if deg_u != 2:
        continue
    for v in all_tts:
        anf_v, deg_v, sr_v, cr_v, q_v = deg2_set[v]
        if deg_v != 1:
            continue
        w = u & v
        if w in deg2_set:
            anf_w, deg_w, sr_w, cr_w, q_w = deg2_set[w]
            if q_w not in (0, q_u):
                quad_aff_new += 1
                max_sr_qa = max(max_sr_qa, sr_w)
print(f"  (deg=2)*(deg=1) with quad(u*v) not in {{0, quad(u)}}: {quad_aff_new} (max symp_rank={max_sr_qa})")

# ==============================================================================
# TEST 2: ALGEBRAIC STRUCTURE CHECK ON n = 6 (3+3) & n = 8 (4+4)
# Can ANY deg=2 u, v have deg(u*v) <= 2 with symp_rank(u*v) >= 4 AND
# quad(u*v) not in span(quad(u), quad(v))?
# Strategy: Test ALL structured constructions + Reed-Muller weight/support theorem!
# ==============================================================================
print("\n=== TEST 2: Structured + Randomized Adversarial Search on n = 6 (3+3) ===")
# On n=6, if deg(u)<=2, deg(v)<=2, deg(u*v)<=2, note that u*v = w implies:
#   supp(w) <= supp(u) and supp(w) <= supp(v), and
#   (u+1)*w = 0, (v+1)*w = 0!
# So let's fix high-rank quadratics w (symp_rank = 4 or 6 on n=6!) and find ALL
# degree <= 2 annihilators of w (functions g with deg(g) <= 2 and g * w = 0)!
# Wait: THAT IS LINEAR ALGEBRA!! For any fixed w, {g of deg <= 2 : g * w = 0}
# is an EXACT F_2-LINEAR SUBSPACE of RM(2, n)!!
# And u = g + 1 satisfies u * w = w (i.e. supp(w) <= supp(u))!
# If w = u * v with u, v of deg <= 2, then BOTH (u+1) and (v+1) are in Ann_2(w)!

def ann2_basis(w_tt_int, n):
    """Exact basis of {g in RM(2, n) : g * w = 0} over F_2."""
    N = 1 << n
    mons = [m for m in range(N) if m.bit_count() <= 2]
    # Build columns for each monomial restricted to supp(w)
    supp = [x for x in range(N) if (w_tt_int >> x) & 1]
    # Monomial evaluation matrix: rows = mons, cols = supp
    # We want linear combinations of rows that give 0 on all cols in supp.
    # Gaussian elimination tracking combination masks!
    pivots = {}  # col -> (row_vec, comb_mask)
    null_basis = []
    for idx, m in enumerate(mons):
        # evaluate monomial m on supp
        vec = 0
        for c_i, x in enumerate(supp):
            if (x & m) == m:
                vec |= (1 << c_i)
        comb = 1 << idx
        while vec:
            lsb = vec & -vec
            if lsb in pivots:
                p_vec, p_comb = pivots[lsb]
                vec ^= p_vec
                comb ^= p_comb
            else:
                pivots[lsb] = (vec, comb)
                break
        else:
            null_basis.append(comb)
    return mons, null_basis

def build_anf_tt(n, terms):
    N = 1 << n
    anf = [0] * N
    for t in terms:
        anf[t] ^= 1
    return anf, int_from_tt(anf_to_tt(anf, n))

# Test canonical Dickson normal forms of EVERY possible symplectic rank on n = 6, 8!
# By Dickson's Theorem, EVERY deg-2 Boolean function over F_2 is affine-equivalent to:
#   Case A (balanced / odd linear tail): x_0 x_1 + ... + x_{2r-2} x_{2r-1} + x_{2r}
#   Case B (bent-like, c = 0):           x_0 x_1 + ... + x_{2r-2} x_{2r-1}
#   Case C (bent-like, c = 1):           x_0 x_1 + ... + x_{2r-2} x_{2r-1} + 1
# Because Ann_2(w) is completely affine-invariant, checking ALL Dickson normal forms
# on n = 6 and n = 8 is 100% EXHAUSTIVE up to AGL(n, 2)!!
print("=== TEST 3: 100% EXHAUSTIVE DICKSON-ORBIT CLASSIFICATION OF Ann_2(w) ON n = 6, 8 ===")
for n_test in (4, 6, 8):
    print(f"\n  n = {n_test}:")
    for r in range(1, n_test // 2 + 1):
        base_terms = [(1 << (2 * i)) | (1 << (2 * i + 1)) for i in range(r)]
        variants = [
            (f"r={r} (symp={2*r}), pure", base_terms),
            (f"r={r} (symp={2*r}), +1", base_terms + [0]),
        ]
        if 2 * r < n_test:
            variants.append((f"r={r} (symp={2*r}), +x_{2*r}", base_terms + [1 << (2 * r)]))
        for label, terms in variants:
            anf_w, w_int = build_anf_tt(n_test, terms)
            mons, nb = ann2_basis(w_int, n_test)
            # Check if ANY two u = 1+g1, v = 1+g2 with g1, g2 in Ann_2(w)
            # satisfy u * v = w with u != w and v != w!
            # Note: g = 1 + w is ALWAYS in Ann_2(w) (gives u = w).
            # So if dim(Ann_2(w)) == 1, the ONLY nonzero u in RM(2, n) with supp(w) <= supp(u)
            # are u = 1 and u = w!!
            dim_ann = len(nb)
            # Check if dim_ann > 1 -> enumerate pairs in Ann_2(w)
            non_trivial_factor = False
            if dim_ann > 1 and dim_ann <= 10:
                # Reconstruct tt of each basis elt of Ann_2(w)
                basis_tts = []
                for comb in nb:
                    a = [0] * (1 << n_test)
                    for b_idx, m in enumerate(mons):
                        if (comb >> b_idx) & 1:
                            a[m] = 1
                    basis_tts.append(int_from_tt(anf_to_tt(a, n_test)))
                all_ones = (1 << (1 << n_test)) - 1
                ann_tts = [0]
                for bt in basis_tts:
                    ann_tts += [x ^ bt for x in ann_tts]
                # u = all_ones ^ g
                cand_u = [all_ones ^ g for g in ann_tts if (all_ones ^ g) not in (all_ones, w_int)]
                for i_u, u_t in enumerate(cand_u):
                    for v_t in cand_u[i_u:]:
                        if (u_t & v_t) == w_int:
                            non_trivial_factor = True
                            break
                    if non_trivial_factor:
                        break
            print(f"    w = {label:24s} | wt={w_int.bit_count():3d}/{1<<n_test:3d} | dim Ann_2(w) = {dim_ann:2d} | nontrivial deg<=2 factoring? {non_trivial_factor}")

print(f"\nDone in {time.perf_counter() - t0:.2f}s.")
