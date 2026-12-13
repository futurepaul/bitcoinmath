#!/usr/bin/env python3
"""
Fast Eraser 1 (Front 1):
1. Exact affine sheet cover numbers for Q(x, y) = x . y on F_2^{2b} (b=1,2,3)
   and max fiber-avoiding affine subspace dimension over F_q (q=2,3).
2. Exact min codimension c*(m, b; q) of a fiber-avoiding affine sheet for
   matrix multiplication F(X, Y) = X Y^T : (F_q^{m x b})^2 -> F_q^{m x m}.
3. Max fiber-avoiding sheet dim for multi-output bilinear maps B: F_q^b x F_q^b -> F_q^m.
"""
import itertools
import random
import time

t0 = time.time()

# ---------------------------------------------------------------------------
# Part 1: Q(x, y) = x . y on F_2^{2b}
# ---------------------------------------------------------------------------
def ip_f2(v, b):
    x = v & ((1 << b) - 1)
    y = v >> b
    return bin(x & y).count('1') & 1

def all_affine_sheets_in_subset(points_set, n, dim):
    """Find all affine subspaces of dimension `dim` contained in `points_set` inside F_2^n."""
    # Use bitmasks for fast set operations
    pts = sorted(points_set)
    pts_set = set(pts)
    if dim == 0:
        return [frozenset([p]) for p in pts]
    sheets = set()
    # Recursive basis construction: an affine dim-d sheet containing p0 has basis v1..vd
    # such that p0 + span(v1..vd) <= pts_set.
    # To avoid duplicates, require p0 to be the minimum element of the sheet,
    # and the linear space W to be built via RREF-like pivot ordering.
    # Even simpler for n <= 6, dim <= 3:
    # For each p0 in pts: find directions d > 0 such that p0 ^ d in pts_set (and p0 ^ d > p0).
    for p0 in pts:
        # candidate shifts d such that p0 ^ d in pts_set and p0 ^ d > p0
        cands = [p ^ p0 for p in pts if p > p0]
        if len(cands) < (1 << dim) - 1:
            continue
        # backtrack to build dim-dimensional subspace W inside {0} U cands
        cands_set = set(cands)
        def backtrack(span_list, idx):
            cur_dim = len(span_list).bit_length() - 1
            if cur_dim == dim:
                sheets.add(frozenset(p0 ^ s for s in span_list))
                return
            rem_dim = dim - cur_dim
            # need next vector v from cands[idx:] with all v ^ s in cands_set
            for i in range(idx, len(cands)):
                v = cands[i]
                if v in span_list:
                    continue
                # ensure canonical minimal generator in coset: v = min(v ^ s for s in span_list)
                # Actually just check v ^ s in cands_set and v < v ^ s for all s != 0
                ok = True
                new_elems = []
                for s in span_list:
                    vs = v ^ s
                    if s != 0:
                        if vs not in cands_set or vs < v:
                            ok = False
                            break
                    new_elems.append(vs)
                if ok:
                    backtrack(span_list + new_elems, i + 1)
        backtrack([0], 0)
    return list(sheets)

def exact_min_cover(universe, sheets):
    """Exact minimum set cover using bitmask backtracking (fast for small sizes)."""
    u_list = sorted(universe)
    u_idx = {u: i for i, u in enumerate(u_list)}
    full_mask = (1 << len(u_list)) - 1
    sheet_masks = []
    for s in sheets:
        m = 0
        for x in s:
            m |= (1 << u_idx[x])
        sheet_masks.append(m)
    # Remove dominated sheets? All sheets here have same size, keep unique
    sheet_masks = sorted(set(sheet_masks), key=lambda m: -m.bit_count())
    # Precompute for each element which sheets cover it
    elem_sheets = [[] for _ in range(len(u_list))]
    for si, m in enumerate(sheet_masks):
        mm = m
        while mm:
            lsb = mm & -mm
            ei = lsb.bit_length() - 1
            elem_sheets[ei].append(si)
            mm ^= lsb
    max_sz = max(m.bit_count() for m in sheet_masks)
    best = [len(u_list) + 1]
    best_sol = [None]

    def dfs(covered, chosen):
        if covered == full_mask:
            best[0] = len(chosen)
            best_sol[0] = list(chosen)
            return
        rem = (full_mask ^ covered).bit_count()
        lb = (rem + max_sz - 1) // max_sz
        if len(chosen) + lb >= best[0]:
            return
        # Pick uncovered element with fewest covering sheets (or first)
        uncov = full_mask ^ covered
        # Pick element with minimum branching among uncovered
        best_ei = -1
        best_cnt = 10**9
        tmp = uncov
        while tmp:
            lsb = tmp & -tmp
            ei = lsb.bit_length() - 1
            cnt = len(elem_sheets[ei])
            if cnt < best_cnt:
                best_cnt = cnt
                best_ei = ei
                if cnt <= 2:
                    break
            tmp ^= lsb
        # Order covering sheets by maximum new coverage
        cands = sorted(elem_sheets[best_ei],
                       key=lambda si: -(sheet_masks[si] & uncov).bit_count())
        for si in cands:
            dfs(covered | sheet_masks[si], chosen + [si])

    # Run iterative deepening from theoretical lower bound!
    start_lb = (len(u_list) + max_sz - 1) // max_sz
    for limit in range(start_lb, len(u_list) + 1):
        best[0] = limit + 1
        dfs(0, [])
        if best[0] <= limit:
            return best[0], [sheets[si] for si in best_sol[0]]
    return None, None

print("=== PART 1: Q(x, y) = x . y on F_2^{2b} ===")
for b in [1, 2, 3]:
    n = 2 * b
    q0 = {v for v in range(1 << n) if ip_f2(v, b) == 0}
    q1 = {v for v in range(1 << n) if ip_f2(v, b) == 1}
    # Check max dim in q0 and q1
    s0_b = all_affine_sheets_in_subset(q0, n, b)
    s0_b1 = all_affine_sheets_in_subset(q0, n, b + 1)
    s1_b = all_affine_sheets_in_subset(q1, n, b)
    s1_bm1 = all_affine_sheets_in_subset(q1, n, b - 1)
    # Count linear vs non-linear sheets of dim b in q0
    s0_b_lin = [s for s in s0_b if 0 in s]
    s0_b_aff = [s for s in s0_b if 0 not in s]
    print(f"b={b}: |Q0|={len(q0)}, |Q1|={len(q1)}")
    print(f"  Q0: #{b+1}-sheets={len(s0_b1)}, #{b}-sheets={len(s0_b)} (lin={len(s0_b_lin)}, nonlin={len(s0_b_aff)})")
    print(f"  Q1: #{b}-sheets={len(s1_b)}, #{b-1}-sheets={len(s1_bm1)}")
    c0, sol0 = exact_min_cover(q0, s0_b)
    c0_lin, _ = exact_min_cover(q0, s0_b_lin)
    c1, sol1 = exact_min_cover(q1, s1_bm1)
    print(f"  EXACT min cover of Q0 (all dim-{b} affine): {c0} (linear-only: {c0_lin}, ceil(|Q0|/2^b)={(len(q0)+(1<<b)-1)//(1<<b)})")
    print(f"  EXACT min cover of Q1 (dim-{b-1} affine):   {c1} (formula 2^b - 1 = {(1<<b)-1})")
    print(f"  EXACT min fiber-avoiding cover of F_2^{2*b}: {c0 + c1} (lower bound 3*2^(b-1) = {3*(1<<(b-1))})")

# ---------------------------------------------------------------------------
# Part 2: Matrix multiplication F(X, Y) = X Y^T on (F_2^{m x b})^2 -> F_2^{m x m}
# Check min codimension c*(m, b; F_2) for avoiding ANY target T in F_2^{m x m}
# ---------------------------------------------------------------------------
print("\n=== PART 2: Min codim c*(m, b; F_2) for X Y^T ===")

def matmul_f2_hits_all(m, b, eq_rows, rhs):
    """
    Given linear constraints A z = rhs on z = (X, Y) in F_2^{2mb},
    return (is_surjective, missing_target_or_None).
    """
    N = 2 * m * b
    c = len(eq_rows)
    # Solve A z = rhs over F_2 via Gaussian elimination
    aug = [(eq_rows[i] << 1) | rhs[i] for i in range(c)]
    pivots = []
    r = 0
    for col in range(N):
        bit = 1 << (col + 1)
        piv = -1
        for i in range(r, c):
            if aug[i] & bit:
                piv = i
                break
        if piv == -1:
            continue
        aug[r], aug[piv] = aug[piv], aug[r]
        for i in range(c):
            if i != r and (aug[i] & bit):
                aug[i] ^= aug[r]
        pivots.append(col)
        r += 1
    for i in range(r, c):
        if aug[i] & 1:
            return False, "EMPTY"
    free_cols = [col for col in range(N) if col not in pivots]
    # Particular solution
    z0 = 0
    for i, pcol in enumerate(pivots):
        if aug[i] & 1:
            z0 |= (1 << pcol)
    # Basis vectors of kernel
    basis = []
    for fcol in free_cols:
        v = 1 << fcol
        for i, pcol in enumerate(pivots):
            if aug[i] & (1 << (fcol + 1)):
                v |= (1 << pcol)
        basis.append(v)

    d = len(basis)
    # Enumerate affine subspace z0 + span(basis)
    # Gray code enumeration for speed
    seen = set()
    target_total = 1 << (m * m)
    z = z0
    def eval_xy(zv):
        # X: bits 0..mb-1, Y: bits mb..2mb-1
        out = 0
        bit_pos = 0
        row_mask = (1 << b) - 1
        xs = [(zv >> (i * b)) & row_mask for i in range(m)]
        ys = [(zv >> (m * b + j * b)) & row_mask for j in range(m)]
        for i in range(m):
            xi = xs[i]
            for j in range(m):
                if (bin(xi & ys[j]).count('1') & 1):
                    out |= (1 << bit_pos)
                bit_pos += 1
        return out

    seen.add(eval_xy(z))
    for step in range(1, 1 << d):
        # Gray code bit flip
        flip = (step & -step).bit_length() - 1
        z ^= basis[flip]
        seen.add(eval_xy(z))
        if len(seen) == target_total:
            return True, None
    for t in range(target_total):
        if t not in seen:
            return False, t
    return True, None

# Exhaustive check for m=2, b=2, c=1!
m, b = 2, 2
N = 2 * m * b  # 8
fail_c1 = []
for row in range(1, 1 << N):
    for rhs_bit in (0, 1):
        ok, miss = matmul_f2_hits_all(m, b, [row], [rhs_bit])
        if not ok:
            fail_c1.append((row, rhs_bit, miss))
print(f"m=2, b=2, c=1 (EXHAUSTIVE over all {(1<<N)-1}x2 = {2*((1<<N)-1)} hyperplanes): {len(fail_c1)} non-surjective!")
if fail_c1:
    print("  Example:", fail_c1[:5])

# Check m=2, b=2, c=2 (random + structured):
random.seed(42)
fail_c2 = 0
for _ in range(500):
    rows = [random.randint(1, (1 << N) - 1) for _ in range(2)]
    rhs = [random.randint(0, 1) for _ in range(2)]
    ok, miss = matmul_f2_hits_all(m, b, rows, rhs)
    if not ok and miss != "EMPTY":
        fail_c2 += 1
print(f"m=2, b=2, c=2 (500 random): {fail_c2} non-surjective!")

# Check m=2, b=3, c=2 (random + structured adversarial!)
m, b = 2, 3
N = 2 * m * b  # 12
fail_23_c2 = []
# Test 2000 random pairs of equations
for _ in range(2000):
    rows = [random.randint(1, (1 << N) - 1) for _ in range(2)]
    rhs = [random.randint(0, 1) for _ in range(2)]
    ok, miss = matmul_f2_hits_all(m, b, rows, rhs)
    if not ok and miss != "EMPTY":
        fail_23_c2.append((rows, rhs, miss))
# Also test structured: both eqs on X0, or 1 on X0 and 1 on Y0, or 1 on X0 and 1 on X1, or coupled!
structured_23 = [
    ([0b000000_000_001, 0b000000_000_010], [0, 0]), # X0: 2 eqs
    ([0b000000_000_001, 0b000000_001_000], [0, 0]), # X0, X1: 1 each
    ([0b000000_000_001, 0b000_001_000000], [0, 0]), # X0, Y0: 1 each
    ([0b000000_000_001, 0b000_010_000000], [0, 0]), # X0, Y0 diff coords
    ([0b000_001_000_001, 0b000_010_000_010], [0, 0]), # coupled X0+Y0
    ([0b000_001_001_001, 0b001_000_001_000], [1, 1]), # coupled affine
]
for rows, rhs in structured_23:
    ok, miss = matmul_f2_hits_all(m, b, rows, rhs)
    if not ok and miss != "EMPTY":
        fail_23_c2.append((rows, rhs, miss))
print(f"m=2, b=3, c=2 (2000 random + structured): {len(fail_23_c2)} non-surjective!")
if fail_23_c2:
    print("  Example:", fail_23_c2[:3])

# Check m=2, b=3, c=3:
fail_23_c3 = 0
for _ in range(500):
    rows = [random.randint(1, (1 << N) - 1) for _ in range(3)]
    rhs = [random.randint(0, 1) for _ in range(3)]
    ok, miss = matmul_f2_hits_all(m, b, rows, rhs)
    if not ok and miss != "EMPTY":
        fail_23_c3 += 1
print(f"m=2, b=3, c=3 (500 random): {fail_23_c3} non-surjective!")

print(f"\nElapsed: {time.time() - t0:.2f}s")
