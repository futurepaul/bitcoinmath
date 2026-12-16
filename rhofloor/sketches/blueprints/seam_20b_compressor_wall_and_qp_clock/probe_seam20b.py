"""Finite checks for Seam 20B. Python standard library only."""

from fractions import Fraction as F
from itertools import product
from math import ceil, log2, prod, sqrt
import os
from random import Random


def ledger():
    """Check the open polytope by constructing witnesses and boundary failures."""
    half = F(1, 2)
    witness_count = rejected = 0
    for c, pw, pe, pd, pg, pt in product((1, 6, 11, 103), (0, 1, 7),
                                           (0, 2, 9), (0, 3), (0, 2), (0, 60000)):
        h = max(1, pw, pe + half)
        d = 2 * h + pd
        j = (1 + 3 * c) * d + pg
        i = (2 + 7 * c) * d + pt
        bottom = max(20 * h, h + pd, 4 * j, i / F(2))
        k = int(bottom) + 1
        assert k - 1 <= bottom < k
        assert j >= 2 * (1 + 3 * c)
        eps = F(1, 10**12)
        sigma, rho, delta = 1 + eps, 1 + 2 * eps, half + eps
        b = max(rho, pw * rho, delta + pe * rho) + eps
        z = 2 * b + pd * rho + eps
        a = 2 * b + pd * rho + c * z + eps
        g = a + 2 * c * z + pg * rho + eps

        def feasible(scale, budget):
            return (1 < sigma < rho < b < F(scale, 20)
                    and delta > half and pw * rho < b and delta + pe * rho < b
                    and 2 * b + pd * rho < min(a - c * z, z, scale + b)
                    and a + 2 * c * z + pg * rho < min(budget, F(scale, 4))
                    and 2 * a + 5 * c * z + pt * rho < 2 * scale
                    and 0 < budget <= F(scale, 2))

        assert j < g < j + F(1, 10**4)
        assert feasible(k, g) and feasible(k, F(k, 2))
        assert not feasible(k, j)
        assert not feasible(k - 1, F(k - 1, 2))
        assert not feasible(2, 1)
        witness_count += 2
        rejected += 3
    print(f"ledger: {witness_count} strict witnesses, {rejected} boundary failures")


def metric():
    # Rational retuning at u=2/5, scaled by 3*71.
    tests = 0
    for a, b, d, m, n in product(range(-3, 4), repeat=5):
        rhs = (30 * (a*a + b*b) + 20 * ((a-m)**2 + (b-n)**2)
               + 59 * (m*m + n*n) + 71 * ((d-m)**2 + (d-n)**2))
        assert 71 * ((a-b)**2 + 3*d*d) <= 3 * rhs
        tests += 1
    optimum = 1 + sqrt(13) / 4
    u = 4 - sqrt(13)
    val = (2 + 2 * (1-u+u*u)/(3-u*u)) * 3 / 4
    assert abs(optimum - val) < 1e-14 and optimum < 135/71 < 31/16
    eigenvalue = 8*optimum/3
    ratio = (1/sqrt(3)) / (eigenvalue-1/3)
    h = 1 / sqrt(1+ratio*ratio)
    s = ratio * h
    a = (-(s + sqrt(3)*h)/2, (h+sqrt(3)*s)/2)
    pts = (a, (-a[0], a[1]), (0, h), (0, -h), (-s, 0), (s, 0))
    for i, j in ((0, 2), (0, 4), (2, 4), (3, 5),
                 (1, 2), (1, 5), (2, 5), (3, 4)):
        assert abs(sum((v-w)**2 for v, w in zip(pts[i], pts[j])) - 1) < 1e-14
    assert abs(4 * a[0]**2 / 3 + 4*h*h - eigenvalue) < 1e-14
    beta = log2(2/optimum)/2
    old = log2(32/31)/2
    assert beta/(6+beta) > old/(11+old)
    print(f"metric: {tests} integer placements, H*={optimum:.12f}, "
          f"beta*={beta:.12f}, relaxed {old/(11+old):.10f} -> {beta/(6+beta):.10f}")
    # Both groups equal. Use exact integer arithmetic in the norm test.
    masses = (30, 20, 59, 71)
    mu = sqrt(135/142)
    checked = 0
    for x, y in product(range(65), repeat=2):
        widths = [int(mu*(x+y)*p/180) for p in masses]
        energy = 2 * sum(F(135*v*v, p) for p, v in zip(masses, widths))
        assert 71 * energy <= 135 * (3*x*x+y*y)
        assert sum(widths) >= mu*(x+y) - 4
        checked += 1
    for y in (3000, 30000, 300000):
        x = y//3
        kept = sqrt(31/32)*(x+y)-4
        assert 2*kept**2/(4/3) > 1.92*(3*x*x+y*y)
    print(f"payloads: {checked} rounded pairs, old broad profile excluded on 3 scales")


def saturation():
    u = F(2, 5)
    a = [F(t, 71) for t in (30, 20, 59, 71)]
    b = (1, (1-u/3)**2, (u/3)**2, (u/3)**2)
    c = (u*u, (1-u)**2, 1, 1)
    radius = [F(v, 100000) for v in (63246, 60034, 50636, 50636)]

    def squared(x, y):
        return [(bb*(3*x)**2 + cc*y*y)*F(1, 4) for bb, cc in zip(b, c)]

    for x, y in product(range(40), repeat=2):
        energies = squared(x, y)
        assert 2*sum(h*e for h, e in zip(a, energies)) == 3*x*x + y*y
    for dist2, upper in zip(squared(u, 1), radius):
        assert dist2 < upper**2
    dx = sum(v*9*s*u/(4*r) for v, s, r in zip(a, b, radius))
    dy = sum(v*t/(4*r) for v, t, r in zip(a, c, radius))
    assert min(dx, dy) > F(9725, 10000)
    equal = sum(float(h)*sqrt(d2) for h, d2 in zip(a, squared(1, 3)))/4
    assert 0.97470055 < equal < 0.97470056
    print(f"saturation: 1600 equality cases, tangent > ({float(dx):.6f}, "
          f"{float(dy):.6f}) up to rounding, equal-wire ratio {equal:.10f}")


def packing():
    pairs = 0
    for d in (4, 8):
        seed = 4*d
        assert seed == 1 << (2*d+1).bit_length()
        assert seed*d == 4*d*d < (1 << (2*d+1))*d
        for left, right in product(range(1, 2*d+2), repeat=2):
            if left == right:
                continue
            for tau in range(seed):
                counts = [0]*4
                for u in range(seed):
                    a = (u & left).bit_count() % 2
                    b = ((u ^ tau) & right).bit_count() % 2
                    counts[2*a+b] += 1
                assert counts == [seed//4]*4
                pairs += 1
    # Count every assigned source bundle and destination slot in a complete
    # regular directed graph on 2d+1 colors, using nonconstant displacements.
    d = 4
    k = 4*d*d
    n = 2*d+1
    typed = [[0]*d for _ in range(n)]
    dest = [[0]*d for _ in range(n)]
    thick = [[0]*d for _ in range(n)]
    for x, slot in product(range(n), range(d)):
        y = (x + 1 + slot) % n
        for u, h in product(range(4*d), range(d)):
            v = u ^ ((5*x+11*slot) % (4*d))
            hp = h ^ ((x+slot) % d)
            tx = not ((u & (x+1)).bit_count() % 2)
            ty = not ((v & (y+1)).bit_count() % 2)
            if tx and ty:
                thick[x][slot] += 1
            elif tx:
                typed[y][hp] += 1
            else:
                typed[x][h] += 1
                if not ty:
                    dest[y][hp] += 1
    assert all(v == k//4 for row in thick+dest for v in row)
    assert all(v == 3*k//4 for row in typed for v in row)
    print(f"packing: {pairs} shifted color pairs, {n*d} bundles, "
          f"K={k}, Q={3*k//4}")


def selector_counts():
    # Four fixed columns (1,x,y) with x,y in {0,2}, relation (+1,-1,-1,+1).
    # Subtract its positive orientation until count 00 or 22 is zero.
    def admits(u, x, y):
        if x % 2 or y % 2:
            return False
        a, b = x//2, y//2
        for both in (a+b-u, 0):
            mult = (u-a-b+both, b-both, a-both, both)
            if min(mult) >= 0:
                return True
        return False

    tests = unreachable = 0
    letters = list(product((0, 2), repeat=2))
    for u in range(8):
        realized = {(sum(a for a, _ in seq), sum(b for _, b in seq))
                    for seq in product(letters, repeat=u)}
        for x, y in product(range(-1, 2*u+2), repeat=2):
            assert admits(u, x, y) == ((x, y) in realized)
            tests += 1
            if 0 <= x <= 2*u and 0 <= y <= 2*u and (x, y) not in realized:
                unreachable += 1
    assert admits(10**30, 10**30, 10**30)
    assert not admits(10**30, 1, 1)
    print(f"selectors: {tests} feasibility comparisons, {unreachable} holes in boxes")


def gf2_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            bit = row.bit_length()-1
            if bit not in pivots:
                pivots[bit] = row
                break
            row ^= pivots[bit]
    return len(pivots)


def rank_checks():
    # At D the rows have columns indexed by ABC. Split the exact equality
    # tensor by the two high CD bits, then add dependent canceling terms.
    y, x = 6, 2
    target = [sum(1 << ((a << (x+y)) + (a << y) + d)
                  for a in range(1 << x)) for d in range(1 << y)]
    parts = [[row if d//16 == j else 0 for d, row in enumerate(target)]
             for j in range(4)]
    for terms in (parts+parts[:2]+parts[:2], parts):
        total = [0]*len(target)
        for term in terms:
            total = [a ^ b for a, b in zip(total, term)]
        assert total == target
        assert gf2_rank(total) == 1 << y
        assert len(terms) * max(map(gf2_rank, terms)) >= 1 << y
    assert max(map(gf2_rank, parts)) == 16
    # Full rank persists on the protected subcube for an asymmetric sequence
    # of layout-dependent colorings; slot/tag fields play no role in marking.
    for pattern in product((0, 1), repeat=4):
        for side in (0, 1):
            oldbase = (side,)
            for i, layout in enumerate(pattern):
                color = 1 + (sum(oldbase)+layout+i) % 9
                assert ((0 & color).bit_count() % 2) == 0
                oldbase += (layout+i, )
            assert oldbase[0] == side
    assert gf2_rank([1 << i for i in range(256)]) == 256
    print("rank: D-cut 64, 4 independent pieces of rank 16, protected cut 256")


def evaluate_flat(root, left, right, pin):
    count = 0
    for a, b, r, x, y in product((0, 1), repeat=5):
        if any(value != (a, b, r, x, y)[j] for j, value in pin):
            continue
        count += ((root >> (4*a+2*b+r)) & (left >> (2*a+x))
                  & (right >> (2*b+y)) & 1)
    return count & 1


def message(leaf, parent):
    return ((leaf >> (2*parent)) ^ (leaf >> (2*parent+1))) & 1


def evaluate_tree(root, left, right):
    answer = 0
    for a, b in product((0, 1), repeat=2):
        v = root >> (4*a+2*b)
        answer ^= (v ^ (v >> 1)) & message(left, a) & message(right, b) & 1
    return answer


def parity_checks():
    failures = 0
    tests = 0
    for root, left, right in product(range(256), range(16), range(16)):
        result = evaluate_tree(root, left, right)
        assert result == evaluate_flat(root, left, right, ())
        # Expose a whole heavy root; its three bits pin the child messages.
        exposed = sum(((root >> (4*a+2*b+r)) & 1)
                      * message(left, a) * message(right, b)
                      for a, b, r in product((0, 1), repeat=3)) & 1
        assert exposed == result
        # Wrong: forget each conditioned edge before multiplying the sums.
        bad = root.bit_count() * left.bit_count() * right.bit_count() & 1
        failures += bad != result
        tests += 1
    assert failures
    examples = 0
    for counts in product(range(5), repeat=4):
        assert (prod(counts) & 1) == prod(x & 1 for x in counts)
        examples += 1
    assert prod([]) == 1 and (2 & 1) == 0
    print(f"tree: {tests} flat/conditional/exposed checks, {failures} marginal errors, "
          f"{examples} lists")


def compare_rows(rows):
    ordered = sorted(rows)
    if len(ordered) % 2:
        return False
    previous = None
    for a, b in zip(ordered[::2], ordered[1::2]):
        if (a[:2] != b[:2] or a[:2] == previous or a[2] != 0 or b[2] != 1
                or a[3:] != b[3:]):
            return False
        previous = a[:2]
    return True


def stream_rows(key, side, chunks, width=3):
    # Explicit length metadata link and a variable payload stream.
    result = [(2*key, i, side, 1, len(s)) for i, s in enumerate(chunks)]
    payload = "".join(chunks)
    for i in range(0, len(payload), width):
        piece = payload[i:i+width]
        result.append((2*key+1, i//width, side, len(piece), piece.ljust(width, "0")))
    return result


def packed_bins(charges, cap):
    bins = []
    for charge in charges:
        assert 0 < 2*charge <= cap
        if not bins or sum(bins[-1])+charge > cap:
            bins.append([])
        bins[-1].append(charge)
    return bins


def transport():
    rng = Random(314159)
    cases = failures = 0
    for lens in product(range(4), repeat=4):
        chunks = ["".join(rng.choice("01") for _ in range(n)) for n in lens]
        fwd = stream_rows(2, 0, chunks)
        rev = stream_rows(2, 1, chunks)
        correct = fwd + rev
        rng.shuffle(correct)
        assert compare_rows(correct)
        assert not compare_rows(correct + correct)
        assert not compare_rows(correct[1:])
        for i in range(3):
            if chunks[i]:
                shifted = chunks.copy()
                shifted[i+1] = shifted[i][-1] + shifted[i+1]
                shifted[i] = shifted[i][:-1]
                assert "".join(shifted) == "".join(chunks)
                assert not compare_rows(fwd + stream_rows(2, 1, shifted))
                failures += 1
        cases += 1
    by_bins = 0
    for costs in product(range(1, 5), repeat=6):
        valid = packed_bins(costs, 8)
        assert all(sum(g) > 4 for g in valid[:-1])
        assert sum(map(sum, valid)) == sum(costs)
        assert len(valid) <= 1+sum(costs)/4
        # Enumerate all boundary subsets and enforce no arbitrary early breaks.
        accepted = 0
        for mask in range(32):
            used = costs[0]
            for pos, charge in enumerate(costs[1:]):
                opening = (mask >> pos) & 1
                if opening != (used+charge > 8):
                    break
                used = charge if opening else used+charge
            else:
                accepted += 1
        assert accepted == 1
        by_bins += 1
    print(f"streams: {cases} matched, {failures} shifted boundaries rejected, "
          f"{by_bins} unique binnings")


def tails():
    # A concentrated toy layer model with geometric second-moment envelopes.
    rng = Random(123)
    cases = heavy = 0
    for depth in range(1, 5):
        kappa = 8
        roots = 3
        p0 = roots*kappa**depth
        b = 11
        for _ in range(24):
            totals = [0]*roots
            layers = []
            for i in range(depth+1):
                loads = []
                for j in range(roots):
                    # Most positions are light; a selected subtree is heavier.
                    local = [rng.randrange(b+1)*(kappa//2)**i
                             for _ in range(kappa**(depth-i))]
                    if i > 0 and j == 0:
                        local[0] += b*(kappa//2)**i
                    totals[j] += sum(local)
                    loads += local
                assert sum(x*x for x in loads) <= 4*p0*b*b*(kappa//4)**i
                layers.append(loads)
            assert sum(x*x for x in totals) <= 16*p0*b*b*kappa**depth
            for g in (b, 3*b, 70*b, b*kappa**depth):
                exposed = sum(x for layer in layers for x in layer if x > g)
                assert exposed*g <= sum(x*x for layer in layers for x in layer)
                assert g*sum(x for x in totals if x > g) <= sum(x*x for x in totals)
                heavy += bool(exposed)
                cases += 1
    print(f"tails: {cases} layer/root estimates, {heavy} with exposed nodes")


def main():
    assert __debug__, "run with assertions enabled"
    assert os.sched_getaffinity(0) == {7}
    print("CPU affinity {7}")
    ledger()
    metric()
    saturation()
    packing()
    selector_counts()
    rank_checks()
    parity_checks()
    transport()
    tails()
    print("PASS (finite models only)")


if __name__ == "__main__":
    main()
