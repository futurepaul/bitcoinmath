"""
Exhaustive Eraser for Track 10 at m=3, r=1, b=5 over F_2.
Enumerates ALL GL_5(F_2)-inequivalent pairs of triples of hyperplanes
(L_1, L_2, L_3; R_1, R_2, R_3) with ALL 64 affine offset combinations,
and checks whether EVERY target T in F_2^{3x3} (all 512) is attained!
"""
from itertools import product
import time

def popcount_parity(x):
    return x.bit_count() & 1

def dot(x, y):
    return (x & y).bit_count() & 1

def rank_f2(vecs):
    basis = []
    for v in vecs:
        x = v
        for b in basis:
            if x ^ b < x:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)

def canonical_a_patterns():
    # All equivalence classes of 3 nonzero vectors in F_2^5 up to GL_5 and permutation of rows
    # (Zero normals give strictly larger L_i, so worst case is all nonzero.)
    # 1) rank 1: (e0, e0, e0)
    # 2) rank 2: (e0, e1, e0)  [two equal, one distinct]
    # 3) rank 2: (e0, e1, e0^e1) [three distinct, linearly dependent]
    # 4) rank 3: (e0, e1, e2) [linearly independent]
    return [
        ("A_rk1_all_eq", (1, 1, 1), 1),
        ("A_rk2_two_eq", (1, 2, 1), 2),
        ("A_rk2_sum",    (1, 2, 3), 2),
        ("A_rk3_indep",  (1, 2, 4), 3),
    ]

def canonical_b_given_a(dA, b=5):
    """
    A spans coordinates 0..dA-1.
    The stabilizer of (a0, a1, a2) in GL_b(F_2) acting on right normals b_j as P^{-1} b_j
    preserves the top dA bits (bits 0..dA-1) of every b_j, and on the bottom (b - dA) bits
    can apply ANY invertible matrix D^{-1} PLUS any linear map C from the top dA bits!
    Wait: let's be conservative and NOT quotient by C if unsure, OR quotient cleanly:
    Action on (top, bot) is (top, C*top + D*bot).
    So we can classify triples (b0, b1, b2) by:
    - their top dA bits (each in 0..2^dA - 1), and
    - their bottom bits modulo the subgroup {(C, D) : D in GL_{b-dA}, C in Mat_{(b-dA) x dA}}.
    Actually, even simpler: just generate canonical representatives by picking top bits freely
    (up to sorting if A is symmetric, or just all (2^dA)^3) and canonical bottom bits!
    Wait: for each b_j = (top_j, bot_j), what is the orbit of (bot_0, bot_1, bot_2) under
    bot_j -> C * top_j + D * bot_j?
    Notice! Let M_top be the 3 x dA matrix of top bits, and M_bot be the 3 x (b-dA) matrix of bot bits.
    Adding C * top_j adds columns in ColSpan(M_top) to columns of M_bot!
    Applying D applies any invertible column operation to M_bot!
    So the ONLY invariant of M_bot given M_top is the subspace ColSpan(M_top) + ColSpan(M_bot)
    Wait no: which combinations of rows of M_bot are zero mod ColSpan(M_top)!
    Even simpler: just represent bot_0, bot_1, bot_2 as vectors in F_2^{b-dA} in row-echelon-like form!
    Wait: b - dA <= 4. For any triple of vectors in F_2^4 up to GL_4(F_2), there are ONLY 15 patterns
    (including 0)! Let's just enumerate ALL canonical patterns of (bot_0, bot_1, bot_2) up to GL_{b-dA}:
    """
    dB = b - dA
    # Canonical representatives of (v0, v1, v2) in (F_2^dB)^3 under GL_{dB}(F_2):
    # v0 is 0 or e0 (if dB >= 1).
    # v1 is in span(v0) or next basis vector.
    # v2 is in span(v0, v1) or next basis vector.
    bot_reps = []
    def gen(idx, cur, next_bit):
        if idx == 3:
            bot_reps.append(tuple(cur))
            return
        # Choices in span of bits 0..next_bit-1
        for mask in range(1 << next_bit):
            gen(idx + 1, cur + [mask], next_bit)
        # Choice using a new basis bit
        if next_bit < dB:
            gen(idx + 1, cur + [1 << next_bit], next_bit + 1)
    gen(0, [], 0)

    # Now combine with all top masks in (0..2^dA - 1)^3, filtering out zero b_j
    # and deduplicating by (top0, top1, top2) sorted? No, keep order since A might not be symmetric.
    # Also we can deduplicate by the invariant: exact subspace of F_2^3 of relations, or just keep all!
    # Wait: how many are there?
    # dA=1: 2^3 * 15 = 120
    # dA=2: 4^3 * 15 = 960
    # dA=3: 8^3 * 13 = 6656 (for dB=2, bot_reps has fewer elements!)
    # Let's check exact counts and also deduplicate using the C-shift!
    seen = set()
    reps = []
    for tops in product(range(1 << dA), repeat=3):
        # Compute column space of M_top in F_2^3 (bits 0,1,2 correspond to j=0,1,2)
        top_cols = []
        for bit in range(dA):
            col = sum(((tops[j] >> bit) & 1) << j for j in range(3))
            if col:
                top_cols.append(col)
        # Compute reduced basis of top_cols
        def reduce_space(cols):
            basis = []
            for c in cols:
                x = c
                for bvec in basis:
                    if x ^ bvec < x:
                        x ^= bvec
                if x:
                    basis.append(x)
                    basis.sort(reverse=True)
            # RREF
            rref = []
            for i, bvec in enumerate(basis):
                # Wait, canonical basis of a subspace of F_2^3 is uniquely determined by its set of elements!
                pass
            span = {0}
            for bvec in basis:
                span |= {s ^ bvec for s in span}
            return frozenset(span)

        top_span = reduce_space(top_cols)
        for bots in bot_reps:
            bs = tuple(tops[j] | (bots[j] << dA) for j in range(3))
            if 0 in bs:
                continue
            # Total column space of [M_top | M_bot] in F_2^3 is invariant under (C, D),
            # wait: is (M_top, Span(M_top, M_bot)) a COMPLETE invariant?
            # Let's check: M_bot -> M_top * C^T + M_bot * D^T.
            # Columns of M_bot modulo ColSpan(M_top) transform by GL_{dB}, so ONLY their span mod ColSpan(M_top)
            # matters, which is equivalent to ColSpan([M_top | M_bot])!!
            # WAIT: also check if dim(M_bot mod M_top) <= dB, which is automatic.
            # Wait: could two different M_bot have same ColSpan([M_top | M_bot])?
            # YES, and they ARE equivalent under (C, D) because we can pick any basis of a complement
            # of ColSpan(M_top) inside ColSpan([M_top | M_bot]), pad with zeros, and shift by C!
            # Let's double check! Suppose M_bot and M_bot' have ColSpan(M_top) + ColSpan(M_bot) = ColSpan(M_top) + ColSpan(M_bot') = S.
            # Since D can do arbitrary column operations on M_bot (dimension dB), and C can add arbitrary elements
            # of ColSpan(M_top) to each column of M_bot, we can reduce M_bot to [basis of S/ColSpan(M_top) | 0...0]!
            # So (tops, ColSpan([M_top | M_bot])) IS A COMPLETE INVARIANT!
            bot_cols = []
            for bit in range(dB):
                col = sum(((bots[j] >> bit) & 1) << j for j in range(3))
                if col:
                    bot_cols.append(col)
            total_span = reduce_space(top_cols + bot_cols)
            key = (tops, total_span)
            if key not in seen:
                seen.add(key)
                reps.append(bs)
    return reps

def check_instance(as_, bs_, b=5):
    """
    For fixed normals as_ = (a0, a1, a2) and bs_ = (b0, b1, b2) in F_2^b,
    check ALL 8 left offsets alpha and ALL 8 right offsets beta simultaneously!
    Returns (min_covered, worst_case_info) where max possible covered is 512.
    Wait: for each alpha in 0..7, we check all 8 betas at once (4096 total (beta, T) pairs).
    """
    # Precompute for each j, for each y in F_2^b, its bit <b_j, y>
    # Actually, let's do exact fast duality!
    # For fixed X = (x0, x1, x2), we want for each j in 0..2 the set of (beta_j, col_j)
    # achievable by y in F_2^b with <b_j, y> = beta_j and col_j = (<x0,y>, <x1,y>, <x2,y>).
    # Notice: col_j is a 3-bit integer in 0..7.
    # For fixed X, the linear map y -> (col(y), <b_j, y>) maps F_2^b into F_2^4.
    # Its image is a linear subspace of F_2^4!
    # Wait: even faster! Let's precompute for every X in (L0 x L1 x L2):
    # First, compute the 3-row matrix X: we can check its 8 combinations c0*x0 + c1*x1 + c2*x2!
    # Wait: X has 3 rows x0, x1, x2.
    # Let S_X = {0, x0, x1, x0^x1, x2, x0^x2, x1^x2, x0^x1^x2}.
    # The annihilator of Im(X) is {lam in 0..7 : S_X[lam] == 0}.
    # For each b_j:
    #   Im(y -> (X y, <b_j, y>)) has annihilator:
    #   { (lam, 0) : S_X[lam] == 0 } union { (lam, 1) : S_X[lam] == b_j }!
    # OMG THAT'S SO FAST!
    # Let's verify: (lam, mu) annihilates (X y, <b_j, y>) for all y iff lam^T X + mu * b_j = 0,
    # iff (mu=0 and S_X[lam]=0) OR (mu=1 and S_X[lam]=b_j)!
    # Therefore, a pair (col, beta) in F_2^3 x F_2 is achievable for column j iff:
    #   1) for all lam with S_X[lam] == 0: dot(lam, col) == 0, AND
    #   2) for all lam with S_X[lam] == b_j: dot(lam, col) == beta!
    # Notice if X is rank 3 (all S_X[lam] distinct for lam != 0):
    #   - If b_j not in S_X: ALL 16 pairs (col, beta) are achievable!
    #   - If b_j == S_X[lam0]: the 8 pairs with dot(lam0, col) == beta are achievable!
    # Wait: we can represent the achievable (beta=0 cols, beta=1 cols) as two 8-bit masks!
    # Even simpler: represent achievable (beta, col) as a 16-bit mask (bit (beta*8 + col))!
    # Then for a fixed alpha, we want to check if the union over X in L0 x L1 x L2 of
    # mask0(X) x mask1(X) x mask2(X) covers ALL 4096 triples!
    # Wait: 4096 is tiny! Even better, we can maintain an array `cov[beta0, beta1, beta2]`
    # of 512-bit integers (Wait: a 512-bit Python int! Bit (c0 + 8*c1 + 64*c2)!)
    # Actually, let's represent covered for each (beta0, beta1, beta2) as an 8x8 list of 8-bit masks,
    # or just 64-bit masks per (beta, c0)!
    # Wait: for each X, we have:
    #   m0[0], m0[1] (each an 8-bit mask of achievable c0 for beta0=0,1)
    #   m1[0], m1[1]
    #   m2[0], m2[1]
    # And we ONLY need to know if ALL 4096 are covered!
    # Most X have rank 3 and b_j not in S_X, giving FULL masks 0xFF!
    # Wait: if ANY SINGLE X has rank 3 and b0, b1, b2 all NOT in S_X, then THAT SINGLE X covers ALL 4096!!
    # HOLD ON! CHECK THAT!
    # If there exists X in L0 x L1 x L2 such that rank(X) = 3 and b0, b1, b2 not in span(x0, x1, x2),
    # then THAT SINGLE X is a universal anchor covering ALL 8 betas AND ALL 512 targets!!
    # So we only need to do the full union when NO universal anchor exists!

    all_vecs = list(range(1 << b))
    # Partition vectors by <a_i, x>
    L_by_a = []
    for a in as_:
        L0 = [x for x in all_vecs if dot(a, x) == 0]
        L1 = [x for x in all_vecs if dot(a, x) == 1]
        L_by_a.append((L0, L1))

    # Precompute dot table for 3-bit vectors
    dot3 = [[dot(i, j) for j in range(8)] for i in range(8)]
    # Precompute for every 8-bit mask of annihilators? Even simpler:
    # Given ker_lams (list of lams with S_X[lam]==0) and hit_lams (list with S_X[lam]==b_j),
    # compute 8-bit masks (m_beta0, m_beta1).

    b0, b1, b2 = bs_
    worst = (4096, None)

    for alpha in range(8):
        a0_bit = (alpha >> 0) & 1
        a1_bit = (alpha >> 1) & 1
        a2_bit = (alpha >> 2) & 1
        L0 = L_by_a[0][a0_bit]
        L1 = L_by_a[1][a1_bit]
        L2 = L_by_a[2][a2_bit]

        # First fast pass: look for a universal anchor!
        found_anchor = False
        for x0 in L0:
            if x0 == 0 or x0 == b0 or x0 == b1 or x0 == b2:
                continue
            for x1 in L1:
                if x1 == 0 or x1 == x0:
                    continue
                x01 = x0 ^ x1
                if x1 == b0 or x1 == b1 or x1 == b2 or x01 == b0 or x01 == b1 or x01 == b2:
                    continue
                for x2 in L2:
                    if x2 == 0 or x2 == x0 or x2 == x1 or x2 == x01:
                        continue
                    # Now rank(X) = 3! Check if b0, b1, b2 in span(x0, x1, x2)
                    x02 = x0 ^ x2
                    x12 = x1 ^ x2
                    x012 = x01 ^ x2
                    if (b0 != x2 and b0 != x02 and b0 != x12 and b0 != x012 and
                        b1 != x2 and b1 != x02 and b1 != x12 and b1 != x012 and
                        b2 != x2 and b2 != x02 and b2 != x12 and b2 != x012):
                        found_anchor = True
                        break
                if found_anchor:
                    break
            if found_anchor:
                break
        if found_anchor:
            continue

        # No universal anchor! Do exact full coverage check over all X in L0 x L1 x L2!
        # Maintain cov[beta_mask] as a list of 64 8-bit masks?
        # Better: cov[beta_mask] is a 512-bit integer!
        # For a given X, we have masks m0[0..1], m1[0..1], m2[0..1] (8-bit each).
        # To convert (m0, m1, m2) to 512-bit int quickly:
        # Actually, for each beta in 0..7, we can just store a 512-bit int!
        # Let's precompute spread tables for fast 512-bit OR:
        # Actually, how often is there NO universal anchor? Probably only a small fraction of orbits!
        # Let's do it cleanly with 512-bit ints.
        cov = [0] * 8
        FULL = (1 << 512) - 1

        # Precompute 64-bit expansion for (m0, m1): bit (c0 + 8*c1)
        # Wait: even simpler, compute 8-bit masks m0, m1, m2 and build 512-bit int!
        # For m0, m1, m2:
        #   chunk64 = sum(m0 << (8*c1) for c1 in bits(m1))
        #   chunk512 = sum(chunk64 << (64*c2) for c2 in bits(m2))
        bits_of = [[i for i in range(8) if (m >> i) & 1] for m in range(256)]

        for x0 in L0:
            for x1 in L1:
                x01 = x0 ^ x1
                for x2 in L2:
                    s = (0, x0, x1, x01, x2, x0 ^ x2, x1 ^ x2, x01 ^ x2)
                    # Compute Im(X) mask (8-bit): col c valid iff dot(lam, c) == 0 for all lam with s[lam]==0
                    # Actually, find ker lams:
                    im_mask = 0xFF
                    for lam in range(1, 8):
                        if s[lam] == 0:
                            # keep only c with dot3[lam][c] == 0
                            m_ok = 0
                            for c in range(8):
                                if dot3[lam][c] == 0:
                                    m_ok |= (1 << c)
                            im_mask &= m_ok
                    # Now for each j, compute (m_j0, m_j1)
                    ms = []
                    for bj in bs_:
                        m0_j = im_mask
                        m1_j = im_mask
                        for lam in range(8):
                            if s[lam] == bj:
                                # need dot3[lam][c] == beta
                                z_ok = 0
                                o_ok = 0
                                for c in range(8):
                                    if dot3[lam][c] == 0:
                                        z_ok |= (1 << c)
                                    else:
                                        o_ok |= (1 << c)
                                m0_j &= z_ok
                                m1_j &= o_ok
                        ms.append((m0_j, m1_j))

                    # Update cov for all 8 betas
                    for beta in range(8):
                        if cov[beta] == FULL:
                            continue
                        w0 = ms[0][(beta >> 0) & 1]
                        if not w0:
                            continue
                        w1 = ms[1][(beta >> 1) & 1]
                        if not w1:
                            continue
                        w2 = ms[2][(beta >> 2) & 1]
                        if not w2:
                            continue
                        chunk64 = 0
                        for c1 in bits_of[w1]:
                            chunk64 |= (w0 << (8 * c1))
                        chunk512 = 0
                        for c2 in bits_of[w2]:
                            chunk512 |= (chunk64 << (64 * c2))
                        cov[beta] |= chunk512
                if all(c == FULL for c in cov):
                    break
            if all(c == FULL for c in cov):
                break

        tot = sum(c.bit_count() for c in cov)
        if tot < worst[0]:
            # Find a missing (beta, T)
            missing = None
            for beta in range(8):
                if cov[beta] != FULL:
                    miss_mask = FULL ^ cov[beta]
                    idx = (miss_mask & -miss_mask).bit_length() - 1
                    c0 = idx & 7
                    c1 = (idx >> 3) & 7
                    c2 = (idx >> 6) & 7
                    missing = (beta, (c0, c1, c2))
                    break
            worst = (tot, (alpha, missing, cov))
    return worst

def main():
    t0 = time.time()
    total_orbits = 0
    no_anchor_orbits = 0
    counterexamples = []
    for name, as_, dA in canonical_a_patterns():
        b_reps = canonical_b_given_a(dA, b=5)
        print(f"Pattern {name} (as={as_}, dA={dA}): {len(b_reps)} B-orbits")
        for bs_ in b_reps:
            total_orbits += 1
            tot, info = check_instance(as_, bs_, b=5)
            if info is not None:
                no_anchor_orbits += 1
            if tot < 4096:
                print(f"  COUNTEREXAMPLE FOUND! as={as_}, bs={bs_}, tot={tot}/4096, info={info[0], info[1]}")
                counterexamples.append((name, as_, bs_, tot, info[0], info[1]))
    print(f"Done in {time.time() - t0:.2f}s. Total orbits: {total_orbits}, counterexamples: {len(counterexamples)}")
    if counterexamples:
        print("First 10 counterexamples:")
        for ce in counterexamples[:10]:
            print(" ", ce)

if __name__ == "__main__":
    main()
