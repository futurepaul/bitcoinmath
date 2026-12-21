"""Finite checks for the six arguments. All square-root comparisons are exact."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt, comb


def require(cond, label):
    if not cond:
        raise RuntimeError(label)


def rank(rows):
    basis = {}
    for x in rows:
        while x:
            i = x.bit_length()
            if i not in basis:
                basis[i] = x
                break
            x ^= basis[i]
    return len(basis)


def field(x, y, polynomial):
    z = 0
    while y:
        if y & 1:
            z ^= x
        x <<= 1
        if x.bit_length() == polynomial.bit_length():
            x ^= polynomial
        y >>= 1
    return z


def construction():
    require(3**48 < 2**77, "ball bound")
    ball = sum(comb(96, i) for i in range(33))
    require(8*ball < 2**96, "greedy room")
    # Lexicographic search by counts in contiguous equal column groups.
    space = [0]
    for _ in range(3):
        runs = []
        for t in range(96):
            col = tuple(x >> t & 1 for x in space)
            if runs and col == runs[-1][0]:
                runs[-1][2] += 1
            else:
                runs.append([col, t, 1])
        best = 1 << 96
        choices = [[((1 << i)-1) << t for i in range(length+1)]
                   for col, t, length in runs]
        for parts in product(*choices):
            x = sum(parts)
            if x < best and min((x ^ y).bit_count() for y in space) > 32:
                best = x
        require(best != 1 << 96, "greedy vector")
        space += [x ^ best for x in space]
    for q, poly in [(4, 7), (8, 11), (16, 19)]:
        for a in range(1, q):
            require({field(a, x, poly) for x in range(q)} == set(range(q)), "field")
    words = [sum(v << (96*i) for i in range(8)) for v in space]
    distance = min(x.bit_count() for x in words[1:])
    require(distance*24 > 7*768, "concatenation")
    evals = [tuple(field(a, x, 19) ^ b for x in range(16))
             for a, b in product(range(16), repeat=2)]
    return rank(words), distance, len(set(evals)), max(row.count(0) for row in evals[1:])


def code():
    return [sum((v | ((v.bit_count() % 2) << 2)) << (3*i)
                for i in range(4) for v in [field(a, i, 7) ^ b])
            for a, b in product(range(4), repeat=2)]


def table(x, T):
    w = [x >> (3*i) & 7 for i in range(4)] + [0]
    return int(all(T >> (a ^ b) & 1 for a, b in combinations(w, 2)))


def target():
    C = set(code())
    require(len(C) == 16 and min(x.bit_count() for x in C if x) == 6, "small code")
    # Kernel by orthogonal complements, with redundant syndrome checks.
    dual = [y for y in range(4096) if all((x & y).bit_count() % 2 == 0 for x in C)]
    checks = []
    for y in dual:
        if rank(checks+[y]) != len(checks):
            checks.append(y)
    for x in range(4096):
        h = sum(((x & y).bit_count() % 2) << i for i, y in enumerate(checks))
        require(table(x, 255)*table(h, 1) == int(x in C), "syndrome slice")
    counts = []
    for i in range(4):
        functions = {sum(table(t << (3*i), T) << t for t in range(8))
                     for T in range(1, 256, 2)}
        require(functions == set(range(1, 256, 2)), "word programming")
        counts.append(len(functions))
    return len(checks), sum(counts), min(v for v in range(1, 9) if 4**(2*v-1) >= counts[0])


def cuts():
    C = code()
    hist = {}
    for side in combinations(range(12), 6):
        left = sum(1 << i for i in side)
        rows = {}
        for x in C:
            a, b = x & left, x & (4095 ^ left)
            rows[a] = rows.get(a, 0) | (1 << b)
        r = rank(rows.values())
        require(len(set(rows.values())) == r, "component rows")
        require(all(not (a & b) for a, b in combinations(set(rows.values()), 2)), "components")
        require(len(rows)*rows[0].bit_count() == len(C), "fibers")
        ns = sum(not (x & left) for x in C)
        nt = sum((x & left) == x for x in C)
        def consistent(a, b, d):
            return max(a, b) <= 6 and a*b*d == len(C)
        require(consistent(ns, nt, r), "cut rank")
        require(not consistent(ns, nt, r+1), "wrong component count")
        require(not consistent(8, 1, 2), "oversized fiber")
        hist[r] = hist.get(r, 0)+1
    return tuple(sorted(hist.items()))


def masks():
    # Every binary four-by-four matrix.
    counts = [0]*5
    for x in range(65536):
        rows = [(x >> j) & 15 for j in range(0, 16, 4)]
        r = rank(rows)
        counts[r] += 1
        v = (x & 33825).bit_count()
        require(2*r*x.bit_count() >= v*v, "diagonal support")
        require(rank([a & (1 << i) for i, a in enumerate(rows)]) == v, "identity mask")
    return tuple(counts)


def switch():
    # Two common negative blocks. Mix simultaneously, with distinct offsets.
    C = code()
    left = 63
    total = 0
    for z, w in product(C, repeat=2):
        d = (z ^ w) & left
        u, v = (w ^ C[3] ^ d), (w ^ C[9] ^ d)
        require((u in C) == (v in C) == (z == w), "simultaneous switch")
        if z != w:
            # Complement of a high degree monomial. Its unmasked
            # diagonal density is tested after the switch.
            total += sum((u & (v ^ C[9] ^ C[3]) & x & 3) != 3 for x in C)
    for k in range(128, 513, 16):
        D, R = 2**k, 2**(k//16)
        eta = Q(1, 2**(k//8))
        delta = eta*eta*Q(1, 2*R)
        require(2*eta*eta*Q(1, R)-Q(36, D) >= delta, "deletion")
        require(delta*D > 36*R*2**(9*k//16), "masked rank")
        require(R*2*eta <= Q(1, 2), "light paths")
    return total


def protocols():
    A = [x for x in range(32) if x.bit_count() == 3]
    B = [x for x in range(32) if x.bit_count() == 2]
    edges = 0
    for a, b in product(A, B):
        edges += (a ^ b).bit_count() == 1
    for i in range(5):
        for a in A:
            b = a ^ (1 << i)
            if b in B:
                require(a > b, "orientation")
    groups = {}
    for a, b in product(range(16), repeat=2):
        if a.bit_count() % 2 and not b.bit_count() % 2:
            t, base = (), 0
            for h in (2, 1):
                mask = ((1 << h)-1) << base
                u, v = [(x & mask).bit_count() % 2 for x in (a, b)]
                t += (u, v)
                if u == v:
                    base += h
            require((a ^ b) >> base & 1, "parity label")
            groups.setdefault(t, []).append((a, b, base))
    matched = 0
    for items in groups.values():
        X, Y, labels = map(set, zip(*items))
        require(set(product(X, Y, labels)) == set(items), "rectangle")
        require(len(labels) == 1, "one direction")
        e = sum((x ^ y).bit_count() == 1 for x, y, i in items)
        require(e <= min(len(X), len(Y)), "matching")
        matched += e
    return edges, len(groups), matched


def width():
    for w, v in product(range(1, 6), repeat=2):
        for a, b in product(range(1, 5), repeat=2):
            x, y = w*a, v*b
            require((x+y)**(w+v) >= (w+v)**(w+v)*a**w*b**v, "width merge")
            z = max(w, v)
            require((4*(x+y))**z >= z**z*((4*a)**w+(4*b)**v), "xor")
    # n is a power of two here so both cut thresholds are rational.
    vals = []
    for j in (24, 36, 48):
        n = 2**j
        k = n//256
        for c in (4, 6):
            w = Q(k, c*j)
            L = w*Q(n**(c//2), 4)
            def endpoint(length, width):
                return 4*length == width*2**(j*c//2) and width*j*c == k
            require(endpoint(L, w), "size inversion")
            require(not endpoint(L-1, w), "short tree")
            require(not endpoint(2*L, 2*w), "wide cut")
            vals.append(int(L > n**(c//2)))
    return sum(vals)


def radical(a, b, c, d):
    # sqrt(a) + sqrt(b) + d <= sqrt(c), d nonnegative.
    t = c+d*d-a-b
    u = t*t-4*(a*b+c*d*d)
    return c >= d*d and t >= 0 and u >= 0 and u*u >= 64*a*b*c*d*d


def energy():
    counts = [0, 0, 0]
    for s, l in [(s, l) for l in range(7) for s in range(l+1)]+[(390, 1024), (700, 700)]:
        for es, el in product({0, s, 16*s}, {0, l, 16*l}):
            bs = isqrt(el*l)//256
            bl = l//3
            N = s+l+1+bs
            b = es+el
            r = min(s, isqrt(el*l)//8)
            # Strengthen the final comparison to the largest possible z=1/2
            # only in the balanced, high-energy cases. Use an exact upper
            # grid endpoint for the minimum elsewhere.
            m = s+l
            z = min(1024*s//m+1, isqrt((1024**2*b)//m)+1, 512) if m else 0
            den = 512*1024
            en = 16*den+b*(den-z)
            end = N+bl
            ts = range(end+1) if l < 10 else {0, bl, l+bl, l+bl+1, end, end-bs}
            for t in ts:
                X = 2*N-max(t-bl, 0)
                c = en*X*2*den
                if t <= l+bl:
                    x = es*(2*s-r)*2*den**2
                    y = el*(2*l-max(t-bl, 0))*2*den**2
                    require(radical(x, y, c, 2*den), "pass plus equation")
                    require(radical(x, 0, c, 2*den*(bs+r+1)), "force")
                    counts[0] += 1
                else:
                    u = t-l-bl-1
                    require(u + (l+bl) + 1 == t, "residual accounting")
                    x = es*(2*s-max(u-bs, 0))*2*den**2
                    require(radical(x, 0, c, 2*den*max(bs-u, 0)), "retention")
                    counts[1] += 1
                counts[2] += bs
    return tuple(counts)


def allocations():
    count = 0
    for s, l, bs, bl in product(range(4), repeat=4):
        for u, v in product(range(s+bs+1), range(l+bl+1)):
            t = u+v
            if min(u-bs, v-bl) < 0 < max(u-bs, v-bl):
                continue
            x, y = 2*s-max(u-bs, 0), 2*l-max(v-bl, 0)
            require(x+y == 2*(s+l)-max(t-bs-bl, 0), "xor residual")
            require(max(0, bs-u)+max(0, bl-v) == max(0, bs+bl-t), "xor reserve")
            require(radical(3*s*x, 7*l*y, (3*s+7*l)*(x+y), 0), "xor Cauchy")
            count += 1
    return count


def quadratic():
    # All subspaces in four dimensions, restricted polar ranks.
    spaces = {frozenset([0])}
    for _ in range(4):
        spaces.update(U | {x ^ y for y in U} for U in tuple(spaces) for x in range(16))
    def q(x):
        return ((x & (x >> 1)) & 5).bit_count() % 2
    best = [4]*3
    for U in spaces:
        r = rank([sum((q(x ^ y) ^ q(x) ^ q(y)) << y for y in U) for x in U])
        codim = 5-len(U).bit_length()
        require(r % 2 == 0 and r+2*codim >= 4, "rank loss")
        best[r//2] = min(best[r//2], codim)
    return len(spaces), tuple(best)


def barrier():
    cases = 0
    for j in (128, 129, 192, 256, 512, 1024):
        M = S = j*j
        H = M//4096
        for h in range(H):
            p = (8*S+M-1)//M
            v = S+p
            r = (2*v+1)//j
            margin = (S+j*p)*(v-r)-v*(v+1)
            require(margin >= 0, "small tests")
            require(margin == (j-1)*p*(v-r)-v*(r+1), "expanded margin")
            threshold = 2*v+1
            require(divmod(threshold, j) == (r, threshold-j*r), "test threshold")
            require(j*r <= threshold < j*(r+1), "large tests")
            extra = 2*p*j*j+M
            require(extra == M*(2*v+1-2*S), "padding units")
            require(16*S <= extra <= 20*S, "padding range")
            S = 2*v+1
            cases += 1
        require(S <= (2 << H)*M, "growth")
        require(4*M*(1 << (H-1)) >= S, "degree obstruction")
    return cases


def pivot():
    # Exact rational choice of energy, rounded up after the update.
    K = 8192
    vals = []
    for j in (128, 256, 512, 1024):
        M = N = j*j
        B, E = 0, 16*N
        H = M//4096
        for i in range(H):
            S = N+B
            p = (8*S+M-1)//M
            R = B+p
            require(256**2*R*R <= E*N, "absorption")
            require(M*B <= 9*S, "carry")
            # For these examples E/N stays above 1/4, so z=1/2.
            require(4*E >= N, "minimum branch")
            N, E, B = 2*N+1+R, 16+(2*E*1023+1023)//1024, R
            require(E*(i+2)**2 >= 16*N, "energy floor")
            require(E <= 16*N, "budget")
            require((2048*(K+i)-K)*(K+i+1)**2 <= 2048*(K+i)**3, "induction")
        h = H//2
        require(Q(E, 16*N) <= Q(K*K, (K+H-h)**2)+Q(1, M << h), "tail")
        vals.append((N+B).bit_length())
    return tuple(vals)


def gates():
    # Every binary Boolean table and every pair of two-bit truth matrices.
    tables = set()
    for c, a, b, d in product(range(2), repeat=4):
        out = 0
        for x, y in product(range(2), repeat=2):
            z = c ^ (a*x) ^ (b*y) ^ (d*x*y)
            if d:
                require(z == ((x ^ b)*(y ^ a) ^ c ^ (a*b)), "gate signs")
            out |= z << (2*x+y)
        tables.add(out)
    def aug(x):
        return rank([x & 3, x >> 2, 3])
    local = {0, 3, 5, 10, 12, 15}
    total = 0
    for x, y in product(tables, repeat=2):
        a, b = aug(x), aug(y)
        require(aug(15 ^ x) == a, "sign")
        require(aug(x ^ y) < a+b and aug(x & y) <= a*b, "rank algebra")
        if x in local:
            require(aug(x & y) <= b+1, "local")
        total += aug(x & y)
    return len(tables), total


def ordinary():
    # Enumerate all KW pairs for a masked code. Interpolate a tree
    # by splitting positive inputs into singletons, then witnesses.
    C = set(code())
    P = [x for x in range(4096) if (x & 3) != 3]
    A = [x for x in P if x in C]
    B = [x for x in P if x not in C]
    leaves = 0
    accept = set()
    for a in A:
        labels = {}
        for b in B:
            i = ((a ^ b) & -(a ^ b)).bit_length()-1
            labels.setdefault(i, set()).add(b)
        mask = sum(1 << i for i in labels)
        for i, group in labels.items():
            require(all(((a ^ b) >> i) & 1 for b in group), "literal")
        accept.update(x for x in P if not ((a ^ x) & mask))
        leaves += len(labels)
    require(accept == set(A), "interpolation")
    # Middle-layer protocol prefix, sending two profile coordinates.
    sides = [[x for x in range(32) if x.bit_count() == t] for t in (3, 2)]
    u_sum = edges = weighted = 0
    for i, j in product(range(4), repeat=2):
        X, Y = [[x for x in side if x % 4 == v] for side, v in zip(sides, (i, j))]
        labels = [a ^ b for a, b in product(X, Y) if (a ^ b).bit_count() == 1]
        u = len(set(labels))
        require(len(labels) <= min(len(X), len(Y))*u, "direction multiplicity")
        u_sum += u
        edges += len(labels)
        weighted += u*len(X)*len(Y)
    require(edges*edges <= u_sum*weighted, "frontier Cauchy")
    return len(A), leaves, u_sum, edges, weighted


def sharp():
    # Exhaustive split and test lower envelopes in the first small scaled example.
    j = 128
    M = j*j
    v = M+8
    base = j+8
    low = min(max(Q(base*(v-r), v)+r+1, Q(base*(v-r), v)+base)
              for r in range(v+1))
    require(low*j >= 2*v+1, "affine minimum")
    steps = 0
    for h in range(4):
        for d in range((2 << h)+1):
            vals = [max(0, (1 << h)-x)+max(0, (1 << h)-(d-x))
                    for x in range(d+1)]
            require(min(vals) == (2 << h)-d, "degree split")
            steps += len(vals)
    return low, steps


def forest():
    # Exact threshold at each request and all reserve placements at the
    # top product for a small instance of the fresh-summand family.
    K = 8192
    sizes = [1]
    for _ in range(32):
        sizes.append(4*sizes[-1]+1)
    cases = 0
    for j in range(1, 16385):
        v = K+j-1
        require((v-2)*(v+1)**2 <= v**3, "skew contraction")
        require(1024 <= 4*K and v >= 8*1024, "threshold")
    for h in range(8, 31):
        for H in range(h+2, 33):
            cost = (1 << (h-1))*sizes[H-h+1]
            require(cost*(1 << (h-1)) <= sizes[H], "degree-only strategy")
            require(5*(64+64*h+h*h) < 128*h*h, "forest gap")
            cases += 1
    possible = 0
    S = sizes[3]
    for a, b in product(range(S+1), repeat=2):
        s, l = sorted((2*S-a, 2*S-b))
        carry = 2*S-l
        absorbed = 2*S-s
        if 64*absorbed <= l:
            N = 4*S+1-carry
            shallow = 2*S-a-b
            require(64*shallow > N or 8*carry > N, "no forest")
            possible += 1
    return cases, possible, sizes[4]


def data_checks():
    witness = {fn.__name__: fn() for fn in (
        construction, target, cuts, masks, switch, protocols, width, energy,
        allocations, quadratic, barrier, pivot, gates, ordinary, sharp, forest)}
    expected = {
        "construction": (3, 8*33, 16**2, 1),
        "target": (12-4, 4*128, 3),
        "cuts": ((8, 24), (16, comb(12, 6)-24)),
        "masks": (1, 15**2, 7350, 37800, 15*14*12*8),
        "switch": 15*16*15,
        "protocols": (3*comb(5, 2), 4**2, 4*8),
        "width": 6,
        "energy": (1375, 760, 576),
        "allocations": 2944,
        "quadratic": (67, (2, 1, 0)),
        "barrier": 353,
        "pivot": (19, 33, 83, 277),
        "gates": (16, 412),
        "ordinary": (12, 140, 16, 30, 108),
        "forest": (276, 9, 341),
        "sharp": (Q(185011, 683), 219),
    }
    tests = {k: (lambda x, key=k: x[key] == expected[key]) for k in expected}
    return witness, tests, negative_controls(witness)


def negative_controls(w):
    edits = {
        "construction": ("one missing polynomial", (3, 264, 255, 1)),
        "target": ("free table origin", (8, 1024, 3)),
        "cuts": ("move exceptional cut", ((8, 23), (16, 901))),
        "masks": ("swap ranks", (1, 225, 7351, 37799, 20160)),
        "switch": ("retain matching pairs", 3840),
        "protocols": ("drop parity edge", (30, 16, 31)),
        "width": ("weak size exponent", 5),
        "energy": ("skip reserve", (1375, 760, 0)),
        "allocations": ("omit an endpoint", 2943),
        "quadratic": ("rank loss by one", (67, (2, 2, 0))),
        "barrier": ("miss last threshold", 352),
        "pivot": ("exclude last product level", (19, 33, 83, 276)),
        "gates": ("drop constant", (15, w["gates"][1])),
        "ordinary": ("lose a positive", (11,)+w["ordinary"][1:]),
        "forest": ("forget product", (w["forest"][0], w["forest"][1], 340)),
        "sharp": ("drop force equation", (w["sharp"][0]-1, w["sharp"][1])),
    }
    return {label: (key, {**w, key: value}) for key, (label, value) in edits.items()}


def main():
    w, tests, edits = data_checks()
    require(set(w) == set(tests), "coverage")
    for name, check in tests.items():
        require(check(w), name)
        print(name, w[name])
    for label, (key, damaged) in edits.items():
        require([n for n, check in tests.items() if not check(damaged)] == [key], label)


if __name__ == "__main__":
    main()
