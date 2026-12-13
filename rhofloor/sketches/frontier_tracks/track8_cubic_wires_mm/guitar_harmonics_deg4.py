#!/usr/bin/env python3
"""
Guitar-Harmonics Degree-4 Investigation:
1. Verify exact cut lower bound c*(A_r * B_r) = r for r = 1, 2 (exhaustive!) and r = 3 (algebraic/random check).
2. Investigate Case (3, 2) with deg(C * B) <= 4 (i.e. C ^ B = 0 in Lambda^5) on 6, 7, 8 variables!
   - What is ker(C -> C ^ B) for B of rank 2, 4, 6, 8?
   - How many cuts are needed to kill the degree-4 part of u * v when deg u = 3, deg v = 2, deg(uv) <= 4?
3. Investigate Case (3, 3) with deg(u * v) <= 4 on 6 variables!
   - Can two cubics u, v with deg(u * v) = 4 resist bounded cuts, or do they collapse?
"""
from itertools import combinations, product
import random

def wedge(a, b):
    z = set()
    for i in a:
        for j in b:
            if not (i & j):
                z ^= {i | j}
    return z

def poly_mul(a, b):
    z = set()
    for i in a:
        for j in b:
            z ^= {i | j}
    return z

def poly_deg(p):
    return max((m.bit_count() for m in p), default=-1)

def top_part(p, d):
    return {m for m in p if m.bit_count() == d}

def gf2_nullspace_basis_int(rows, ncols):
    pivots = {}
    for x in rows:
        for c in sorted(pivots.keys(), reverse=True):
            if (x >> c) & 1:
                x ^= pivots[c]
        if x:
            c = x.bit_length() - 1
            pivots[c] = x
    cols = sorted(pivots.keys(), reverse=True)
    for i, c in enumerate(cols):
        for c2 in cols[:i]:
            if (pivots[c2] >> c) & 1:
                pivots[c2] ^= pivots[c]
    piv_set = set(pivots.keys())
    free_cols = [j for j in range(ncols) if j not in piv_set]
    basis = []
    for fc in free_cols:
        vec = 1 << fc
        for pc, mask in pivots.items():
            if (mask >> fc) & 1:
                vec |= (1 << pc)
        basis.append(vec)
    return basis

def gf2_rank_int(rows):
    basis = []
    for x in rows:
        for b in basis:
            msb = b.bit_length() - 1
            if (x >> msb) & 1:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)

def top_form_killed_by_cuts(form_set, cut_masks):
    """
    A homogeneous d-form F in Lambda^d(F_2^n) vanishes on K = ker(cut_masks)
    iff F ^ lam_1 ^ ... ^ lam_c = 0 in Lambda^{d+c}(F_2^n)
    (provided cut_masks are linearly independent!).
    Let's verify this exterior algebra criterion!
    """
    cur = form_set
    for c in cut_masks:
        lam = {1 << i for i in range(c.bit_length()) if (c >> i) & 1}
        cur = wedge(cur, lam)
    return len(cur) == 0

def min_cuts_for_top_form(form_set, nvars, max_c=3):
    """Find minimum number of homogeneous parity cuts killing homogeneous form_set."""
    if not form_set:
        return 0
    all_lams = list(range(1, 1 << nvars))
    # c = 1
    if max_c >= 1:
        for l1 in all_lams:
            if top_form_killed_by_cuts(form_set, [l1]):
                return 1
    # c = 2
    if max_c >= 2:
        for i, l1 in enumerate(all_lams):
            for l2 in all_lams[i+1:]:
                if top_form_killed_by_cuts(form_set, [l1, l2]):
                    return 2
    # c = 3
    if max_c >= 3:
        for i, l1 in enumerate(all_lams):
            for j in range(i+1, len(all_lams)):
                l2 = all_lams[j]
                l12 = l1 ^ l2
                for l3 in all_lams[j+1:]:
                    if l3 == l12:
                        continue
                    if top_form_killed_by_cuts(form_set, [l1, l2, l3]):
                        return 3
    return f">{max_c}"

def test_deg4_wall_Ar_Br():
    print("=== 1. SHARP DEGREE-4 WALL: w = A_r * B_r ===")
    # r = 1: A_1 = x0 x1, B_1 = x2 x3 (4 vars) -> min cuts = 1
    A1 = {0b0011}
    B1 = {0b1100}
    Q1 = top_part(poly_mul(A1, B1), 4)
    print(f"r=1 (4 vars): min cuts = {min_cuts_for_top_form(Q1, 4, max_c=2)} (predicted: 1)")

    # r = 2: A_2 = x0 x1 + x2 x3, B_2 = x4 x5 + x6 x7 (8 vars) -> min cuts = 2
    A2 = {0b00000011, 0b00001100}
    B2 = {0b00110000, 0b11000000}
    Q2 = top_part(poly_mul(A2, B2), 4)
    # Check c = 1 exhaustively over all 255 nonzero functionals on F_2^8!
    c1_kills = sum(1 for l1 in range(1, 256) if top_form_killed_by_cuts(Q2, [l1]))
    # Check c = 2 finds x0 = x2 = 0
    c2_works = top_form_killed_by_cuts(Q2, [1, 4])
    print(f"r=2 (8 vars): 1-cuts killing Q2 = {c1_kills} (out of 255), 2-cut (x0=x2=0) kills Q2 = {c2_works} (predicted min cuts: 2)")
    assert c1_kills == 0 and c2_works

    # r = 3: A_3 = x0x1 + x2x3 + x4x5, B_3 = x6x7 + x8x9 + x10x11 (12 vars) -> min cuts = 3
    A3 = {(1<<0)|(1<<1), (1<<2)|(1<<3), (1<<4)|(1<<5)}
    B3 = {(1<<6)|(1<<7), (1<<8)|(1<<9), (1<<10)|(1<<11)}
    Q3 = top_part(poly_mul(A3, B3), 4)
    # Check random 2-cuts (10,000 samples) and structured 2-cuts (all single-var + mixed pairs)
    rng = random.Random(123)
    c2_kills = 0
    for _ in range(10000):
        l1 = rng.randint(1, (1<<12) - 1)
        l2 = rng.randint(1, (1<<12) - 1)
        if l1 == l2: continue
        if top_form_killed_by_cuts(Q3, [l1, l2]):
            c2_kills += 1
    c3_works = top_form_killed_by_cuts(Q3, [1, 4, 16])
    print(f"r=3 (12 vars): random 2-cuts killing Q3 = {c2_kills}/10000, 3-cut (x0=x2=x4=0) kills Q3 = {c3_works} (predicted min cuts: 3)")
    assert c2_kills == 0 and c3_works

def test_case_3_2_kernel():
    print("\n=== 2. CASE (3, 2) WITH deg(C * B) <= 4: ker(C -> C ^ B) ===")
    for nvars, B_pairs, desc in [
        (6, [(0,1),(2,3)], "r=2 (rank 4) on 6 vars"),
        (6, [(0,1),(2,3),(4,5)], "r=3 (rank 6) on 6 vars"),
        (7, [(0,1),(2,3),(4,5)], "r=3 (rank 6) on 7 vars"),
        (8, [(0,1),(2,3),(4,5),(6,7)], "r=4 (rank 8) on 8 vars"),
    ]:
        B = {(1<<i)|(1<<j) for i, j in B_pairs}
        triples = [(1<<i)|(1<<j)|(1<<k) for i, j, k in combinations(range(nvars), 3)]
        quints = [(1<<a)|(1<<b)|(1<<c)|(1<<d)|(1<<e) for a,b,c,d,e in combinations(range(nvars), 5)]
        q_idx = {q: idx for idx, q in enumerate(quints)}
        # Build matrix M of linear map Lambda^3 -> Lambda^5: C |-> C ^ B
        # Rows indexed by quints, cols indexed by triples
        rows = [0] * len(quints)
        for col, t in enumerate(triples):
            img = wedge({t}, B)
            for q in img:
                rows[q_idx[q]] |= (1 << col)
        ker_basis = gf2_nullspace_basis_int(rows, len(triples))
        # Compare with span of {x_i ^ B : i in 0..nvars-1}
        wedge_B_vecs = []
        t_idx = {t: idx for idx, t in enumerate(triples)}
        for i in range(nvars):
            img = wedge({1 << i}, B)
            mask = 0
            for t in img:
                mask |= (1 << t_idx[t])
            wedge_B_vecs.append(mask)
        dim_lB = gf2_rank_int(wedge_B_vecs)
        print(f"  {desc}: dim(Lambda^3)={len(triples)}, dim(ker(. ^ B))={len(ker_basis)}, dim({{l ^ B}})={dim_lB}")
        # Check if ker == {l ^ B}
        if len(ker_basis) > dim_lB:
            # Inspect extra elements in ker_basis!
            extra = []
            cur_basis = list(wedge_B_vecs)
            for kv in ker_basis:
                if gf2_rank_int(cur_basis + [kv]) > gf2_rank_int(cur_basis):
                    cur_basis.append(kv)
                    C = {triples[j] for j in range(len(triples)) if (kv >> j) & 1}
                    extra.append(C)
            print(f"    Extra kernel basis elements beyond l^B: {len(extra)}")
            for idx, C in enumerate(extra[:3]):
                # Compute C * B quartic part!
                Q = top_part(poly_mul(C, B), 4)
                mc = min_cuts_for_top_form(Q, nvars, max_c=2) if nvars <= 6 else "?"
                print(f"      extra[{idx}]: |C|={len(C)}, |quartic(C*B)|={len(Q)}, min_cuts(quartic(C*B))={mc}")

def test_case_3_2_rank6_resistance():
    """
    Wait: for r=3 (rank 6) on 6 vars, dim(Lambda^3) = 20, dim(Lambda^5) = 6,
    so dim(ker) >= 14, whereas dim({l ^ B}) = 6! There are 8 EXTRA cubics C with C ^ B = 0!
    Wait: for r=4 (rank 8) on 8 vars, what is dim(ker) vs dim({l ^ B})?
    Let's also check if in Case (3,2) with deg(uv) <= 4, a single gate can need >= 3 cuts!
    """
    print("\n=== 3. CAN CASE (3, 2) WITH deg(u*v) <= 4 RESIST 2 CUTS?! ===")
    # On 6 vars with B = x0x1 + x2x3 + x4x5 (rank 6):
    nvars = 6
    B = {(1<<0)|(1<<1), (1<<2)|(1<<3), (1<<4)|(1<<5)}
    triples = [(1<<i)|(1<<j)|(1<<k) for i, j, k in combinations(range(nvars), 3)]
    quints = [(1<<a)|(1<<b)|(1<<c)|(1<<d)|(1<<e) for a,b,c,d,e in combinations(range(nvars), 5)]
    q_idx = {q: idx for idx, q in enumerate(quints)}
    rows = [0] * len(quints)
    for col, t in enumerate(triples):
        for q in wedge({t}, B):
            rows[q_idx[q]] |= (1 << col)
    ker_basis = gf2_nullspace_basis_int(rows, len(triples))
    print(f"6 vars, B rank 6: dim(ker) = {len(ker_basis)} (2^{len(ker_basis)} = {1<<len(ker_basis)} cubics C)")
    rng = random.Random(999)
    max_mc = 0
    witness = None
    for trial in range(400):
        mask = rng.randint(1, (1 << len(ker_basis)) - 1)
        vec = 0
        for i in range(len(ker_basis)):
            if (mask >> i) & 1:
                vec ^= ker_basis[i]
        C = {triples[j] for j in range(len(triples)) if (vec >> j) & 1}
        # Also add random quadratic Q_u to u = C + Q_u? Wait: Q_u * B would have deg 4!
        # First test PURE u = C, v = B (so quartic part comes PURELY from C * B overlap via x_i^2 = x_i!)
        Q = top_part(poly_mul(C, B), 4)
        if not Q:
            continue
        mc = min_cuts_for_top_form(Q, 6, max_c=2)
        if mc == ">2":
            print(f"  FOUND PURE (C * B) on 6 vars needing > 2 cuts! |C|={len(C)}, |Q|={len(Q)}")
            mc3 = min_cuts_for_top_form(Q, 6, max_c=3)
            print(f"    Exact min cuts = {mc3}")
            witness = (C, B, Q)
            break
        elif mc > max_mc:
            max_mc = mc
    if witness is None:
        print(f"  Max min cuts over 400 random C in ker(. ^ B) on 6 vars (pure C*B): {max_mc}")
        # Wait: EVERY 4-form on 6 vars is dual to a 2-form on 6 vars!!
        #WAIT A SECOND! A 4-form Q on 6 vars vanishes on codim-c K iff its Hodge dual 2-form *Q
        # vanishes on K^perp (a c-dim subspace)!! Every 2-form on F_2^6 has a 3-dim isotropic subspace,
        # and wait: on F_2^6, a 2-form has a 2-dim isotropic subspace iff rank <= 6 (ALWAYS! Every 2-form on F_2^6 has a 3-dim isotropic subspace -> Wait: 3-dim isotropic subspace means 3 cuts? No, *Q restricted to c-dim span of cuts = 0 means Q ^ l1 ^ ... ^ lc = 0!
        # For c=2: l1 ^ l2 ^ Q = 0 iff (*Q)(l1, l2) = 0, which ALWAYS has a solution for c=2 on 6 vars!!
        print("  (Aha! On 6 vars, EVERY 4-form is killed by 2 cuts because Lambda^4(6) ~= Lambda^2(6)* and any alternating 2-form on 6 vars has a 2D isotropic subspace!)")

    # Let's check 8 vars with B = x0x1 + x2x3 + x4x5 + x6x7!
    print("\n=== 4. CHECK 8 VARS: CASE (3, 2) AND CASE (3, 3) ===")
    #Wait: on 8 vars, can C * B with C ^ B = 0 produce ANY 4-form, or is C * B ALWAYS = (quad) * B?
    nvars = 8
    B8 = {(1<<0)|(1<<1), (1<<2)|(1<<3), (1<<4)|(1<<5), (1<<6)|(1<<7)}
    triples8 = [(1<<i)|(1<<j)|(1<<k) for i, j, k in combinations(range(nvars), 3)]
    quints8 = [(1<<a)|(1<<b)|(1<<c)|(1<<d)|(1<<e) for a,b,c,d,e in combinations(range(nvars), 5)]
    q_idx8 = {q: idx for idx, q in enumerate(quints8)}
    rows8 = [0] * len(quints8)
    for col, t in enumerate(triples8):
        for q in wedge({t}, B8):
            rows8[q_idx8[q]] |= (1 << col)
    ker8 = gf2_nullspace_basis_int(rows8, len(triples8))
    print(f"8 vars, B8 rank 8: dim(Lambda^3)={len(triples8)}, dim(ker(. ^ B8))={len(ker8)}")
    # Wait: dim(ker(. ^ B8)) == 8!! Let's check if ker(. ^ B8) == {l ^ B8}!!
    t_idx8 = {t: idx for idx, t in enumerate(triples8)}
    lB8_vecs = []
    for i in range(nvars):
        mask = 0
        for t in wedge({1 << i}, B8):
            mask |= (1 << t_idx8[t])
        lB8_vecs.append(mask)
    print(f"  dim({{l ^ B8}}) = {gf2_rank_int(lB8_vecs)}")
    assert len(ker8) == gf2_rank_int(lB8_vecs) == 8
    print("  WHOA!! For rank(B) >= 8, ker(. ^ B : Lambda^3 -> Lambda^5) is EXACTLY {l ^ B}!!")

    # Check r = 5 (rank 10) on 10 vars? Wait: 10 choose 3 = 120, 10 choose 5 = 252 — super fast!
    nvars = 10
    B10 = {(1<<(2*i))|(1<<(2*i+1)) for i in range(5)}
    triples10 = [(1<<i)|(1<<j)|(1<<k) for i, j, k in combinations(range(nvars), 3)]
    quints10 = [(1<<a)|(1<<b)|(1<<c)|(1<<d)|(1<<e) for a,b,c,d,e in combinations(range(nvars), 5)]
    q_idx10 = {q: idx for idx, q in enumerate(quints10)}
    rows10 = [0] * len(quints10)
    for col, t in enumerate(triples10):
        for q in wedge({t}, B10):
            rows10[q_idx10[q]] |= (1 << col)
    ker10 = gf2_nullspace_basis_int(rows10, len(triples10))
    print(f"10 vars, B10 rank 10: dim(Lambda^3)={len(triples10)}, dim(ker(. ^ B10))={len(ker10)} (note dim({{l ^ B10}})=10)")

if __name__ == "__main__":
    test_deg4_wall_Ar_Br()
    test_case_3_2_kernel()
    test_case_3_2_rank6_resistance()
