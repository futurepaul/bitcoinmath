#!/usr/bin/env python3
"""Finite, exact and dependency-free replay for Seam 53F."""
from fractions import Fraction as F
from functools import reduce
from itertools import combinations, permutations, product
from math import comb, factorial, isqrt, prod
from operator import xor


def par(values):
    return reduce(xor, values, 0)


def dot(x, y):
    return (x & y).bit_count() & 1


def values(n):
    return range(1 << n)


def bit(x, i):
    return (x >> i) & 1


def floor_ok(x, n, d):
    return d > 0 and x*d <= n < (x+1)*d


def lp(rows, point, prices):
    # Primal feasibility and exact dual equality for the first coordinate.
    def inner(u, v):
        return sum(x*y for x, y in zip(u, v, strict=True))
    return (len(rows) == len(prices) and min(prices) >= 0
            and all(inner(row[:-1], point) <= row[-1] for row in rows)
            and tuple(inner(col, prices) for col in zip(*rows, strict=True))
            == (1,) + (0,)*(len(point)-1) + (point[0],))


def budgets(fault, check):
    rows = [(1,-1,-1,0,0,0), (1,-1,0,-1,-1,0), (0,1,1,0,0,1),
            (0,0,0,1,0,1), (0,0,0,0,1,1)]
    check("A01", lp(rows, (1,1,0,1,1), (1,0,int(fault != "drop_input"),0,0)))
    # Average a live leaf multiset, including multiplicities on both sides.
    blocks = [[2,5,2], [1,3,7], [2,5], [4,1], [6,5]]
    loads = [sum(x[:2])*12 + sum(x[2:]) for x in product(*blocks)]
    rhs = F(12*20, 3) + F(23, 3 if fault == "same_width" else 2)
    check("A02", F(sum(loads), len(loads)) == rhs)
    # Merge duplicate leaves within a piece by OR, then XOR the resulting
    # distinct ports. A nonzero derivative can have either sign at each port.
    pieces = [(0,0,1,2,3), (1,2,4), (0,2,5,5), (6,7)]
    ports = [(u,j) for u,p in enumerate(pieces) for j in sorted(set(p))]
    conflicts = set()
    for j in range(8):
        copies = [i for i,(_,v) in enumerate(ports) if v == j]
        signs = {((x ^ (1 << i)).bit_count() % 2) - (x.bit_count() % 2)
                 for i in copies for x in values(len(ports)) if not bit(x,i)}
        if len(copies) >= 2 and signs == {-1,1}:
            conflicts.add(j)
    used = [len((set(p) & conflicts) if fault != "all_shared" else conflicts)
            for p in pieces]
    check("A03", conflicts == {0,1,2} and used == [3,2,2,0] and
          sum(used) <= sum(map(len, pieces)))
    # Exact two-replica control: four prescribed positions, four free.
    tables = [3 + (x << 4) for x in values(4) if x.bit_count() == 2]
    v = [1-F((g ^ h).bit_count(), 4) for g,h in product(tables, repeat=2)]
    check("A04", F(sum(v), len(v)) == F(0 if fault == "center" else 4, 8))
    weights = [sum(all(bit(g, x) for x in xs) for g in tables)
               for xs in product(range(8), repeat=3)]
    direct = sum(F(8*n, len(tables))**2 for n in weights)/512
    moment = sum((1+z)**(2 if fault == "short_power" else 3) for z in v)/len(v)
    check("A05", direct == moment and direct >= F(3,2)**3)
    # D=2^(4h). Test both the growing lower bound and the two costs.
    margins = []
    for h in range(1, 6):
        d, m, b = 1 << (4*h), 1 << (2*h), 1 << (3*h)
        scale = m if fault == "root_budget" else isqrt(m)
        margins.append(m*m == d and b*scale == d and (d+b)**m >= (1 << (1 << h))*d**m)
    check("A06", all(margins))
    return len(loads), used, str(direct)


def affine(fault, check):
    # The omitted-coordinate witnesses are inverse images of the unit vectors.
    cases, missing, ranks = [], [], []
    for r in range(3 if fault == "skip_two" else 2, 9):
        for c in range(r):
            first = [(1 << i) ^ (1 << (r-1)) for i in range(r-1)]
            rows = first + [par(first) ^ (0 if fault == "omit_target" else 1 << c)]
            y = [sum(dot(row, x) << i for i, row in enumerate(rows)) for x in values(r)]
            cases.append((r,c))
            ranks.append(len(set(y)) == 1 << r and
                         all(dot(z, (1 << r)-1) == bit(x,c) for x,z in enumerate(y)))
            for j in range(r - int(fault == "skip_last")):
                if any(z == 1 << j and bit(x,c) for x,z in enumerate(y)):
                    missing.append((r,c,j))
    check("B01", cases == [(r,c) for r in range(2,9) for c in range(r)])
    check("B02", all(ranks))
    check("B03", missing == [(r,c,j) for r in range(2,9)
                             for c,j in product(range(r), repeat=2)])
    # Linear parts on the even flat and the graph killing x.y.
    linear, graph = [], []
    for r in range(2, 10):
        parts = [1 << j for j in range(r-1)] + [(1 << (r-1))-1]
        linear.append(par(parts) == 0 and
                      (len(set(parts)) == r) == (r >= (2 if fault == "alias" else 3)))
    for h in range(3, 9):
        eye = [1 << i for i in range(h)]
        mat = [((1 << h)-1) ^ (u if fault != "diagonal" else 0) for u in eye]
        graph.append(len(set(eye+mat)) == 2*h and
                     all(dot(x, sum(dot(v,x) << i for i,v in enumerate(mat))) == 0
                         for x in values(h)))
    check("B04", all(linear))
    check("B05", all(graph))
    # Truth-table products on translated flats are independent of the constants.
    counts = []
    for t in range(1, 6):
        forms = [sum(dot(u,x) << x for x in values(t)) for u in values(t)]
        mask = (1 << (1 << t))-1
        aff = set(forms) | {mask ^ f for f in forms}
        for a,b in product((0,mask), repeat=2):
            count = sum(((u ^ a) & (v ^ b)) in aff for u,v in product(forms, repeat=2))
            counts.append((t,count))
    check("B06", all(n == 3*(1 << t) - (1 if fault == "zero_pair" else 2)
                     for t,n in counts))
    factors = [F(((1 << t)-1)*(3*(1 << t)-2)*(1 if fault == "single_output" else 2),
                 1 << (3*t)) for t in range(1, 41)]
    check("B07", factors[:2] == [1,F(15,16)] and max(factors) == 1)
    # Actual translated affine restrictions in three payload dimensions.
    # Exhaust every injective ordered basis of directions and every translation.
    flats = 0
    for t in range(1,4):
        for basis in product(range(1,8), repeat=t):
            span = [par(v for i,v in enumerate(basis) if bit(x,i)) for x in values(t)]
            if len(set(span)) != 1 << t:
                continue
            for a in values(3):
                flats += 1
                pts = [a ^ x for x in span]
                mask = (1 << len(pts))-1
                forms = [sum(dot(j,x) << i for i,x in enumerate(pts)) for j in values(3)]
                # Remove the output sign and take one index per class.
                targets = {u ^ (mask if u & 1 else 0) for u in (forms[1],forms[2],forms[4])}
                targets.discard(0)
                hits = 0
                for u,v,w in product(forms, repeat=3):
                    z = u ^ (v & w)
                    z ^= mask if z & 1 and fault != "lost_shift" else 0
                    hits += len(targets) if z == 0 else int(z in targets)
                expected = F(len(targets)*2*(3*(1 << t)-2), 1 << (3*t))
                if F(hits,512) != expected or hits > 512:
                    flats = -100000
    check("B08", flats == 8*(7+7*6+7*6*4))
    return len(cases), len(missing), flats, str(factors[1])


def support(table, n):
    return {i for i in range(n) if any(table[x] != table[x ^ (1 << i)] for x in values(n))}


def minimal(table, x, n):
    for b in range(n+1):
        for indices in combinations(range(n), b):
            mask = sum(1 << i for i in indices)
            if all(table[y] == table[x] for y in values(n) if not ((x ^ y) & mask)):
                return mask
    raise RuntimeError("no certificate")


def conditioned(tables, words, count):
    # Per table and per label, count every sample matrix with replacement.
    return {g: [[xs for xs in product(words, repeat=count)
                 if all(bit(g,x) == bit(c,i) for i,x in enumerate(xs))]
                for c in values(count)] for g in tables}


def certificates(fault, check):
    # Different cellwise maximizing labels, including endpoint ties.
    laws = conditioned([3,5,6,9,10,12], range(4), 2)
    trials = []
    for g, fibers in laws.items():
        # Ignore row two, so the maximizing labels may collide.
        for template in (lambda x: x[0], lambda x: bit(x[0],0) ^ bit(x[1],1)):
            chosen, score = [], 0
            for j in range(4):
                hits = [sum(template(x) == j for x in fiber) for fiber in fibers]
                chosen.append(hits.index(max(hits)))
                score += max(hits)
            correct = sum(chosen[template(x)] == z for z,fiber in enumerate(fibers)
                          for x in fiber)
            trials.append((score,correct,len(set(chosen))))
    check("C01", all(a == b for a,b,_ in trials) and
          any(t < (1 if fault == "injective" else 4) for _,_,t in trials))
    # Largest fibers of masks. Enumerate every off-fiber extension on three bits.
    changes = stable = 0
    forced, bridge, survival = [], [], []
    for mask in (1,3,7):
        fiber = [x for x in values(3) if not dot(mask,x)]
        other = [x for x in values(3) if x not in fiber]
        for c in range(3):
            for alt in values(len(other)):
                table = [bit(x,c) if x in fiber else bit(alt,other.index(x)) for x in values(3)]
                cert = [minimal(table,x,3) for x in values(3)]
                d = max(1,max(y.bit_count() for y in cert))
                for x in fiber:
                    flip = 1 << c
                    y = x ^ flip
                    S = (cert[x] | (0 if fault == "one_run" else cert[y])) & ~flip
                    if table[y] == table[x]:
                        stable += 1
                        bridge.append(all(bit(z,c) == bit(x,c) for z in fiber
                                          if not ((x ^ z) & S)))
                    else:
                        changes += 1
                        rate = F(1,2*d+1)
                        chance = F(0)
                        for live in values(3):
                            if not live & flip or live & S:
                                continue
                            projection = all(table[(x & ~live) | (z & live)] ==
                                             (table[x] ^ bit(x ^ z,c)) for z in values(3))
                            if projection:
                                chance += rate**live.bit_count() * (1-rate)**(3-live.bit_count())
                        survival.append(chance >= F(1, (1 if fault == "free_pin" else 12)*d))
        for order in permutations(range(3)):
            for x in fiber:
                known, nforced = 0, 0
                for i in order:
                    nforced += all(bit(x,i) == bit(z,i) for z in fiber if not (x ^ z) & known)
                    known |= 1 << i
                forced.append(nforced)
    check("C02", all(bridge))
    check("C03", all(survival))
    check("C04", set(forced) == {0 if fault == "zero_redundancy" else 1})
    check("C05", (changes,stable) == ((576,0) if fault == "flip_inside" else (384,192)))
    # Exhaust the deepest-change step for every binary gate and both input pairs.
    steps = []
    for g in values(4):
        for x,y in product(values(2), repeat=2):
            if bit(g,x) == bit(g,y):
                continue
            candidates = [j for j in range(2) if bit(x ^ y,j)]
            if fault == "left_only":
                candidates = [j for j in candidates if j == 0]
            steps.append(bool(candidates))
    check("C06", len(steps) == 96 and all(steps))
    # Exact floor and first excluded multiple for both small-piece divisors.
    rounds = []
    for k in range(32, 138):
        n = 1 << k
        for div in (k*k,2048*k**3,4*k*k):
            q = n//div + int(fault == "upper_round" and n%div != 0)
            rounds.append(floor_ok(q,n,div))
    check("C07", all(rounds))
    return len(trials), changes, stable, len(steps)



def repairs(fault, check):
    # Check both the sharp sensitization term and the coarse pin guarantee.
    minima = {}
    for truth in values(8):
        table = [bit(truth,x) for x in values(3)]
        active = support(table,3)
        d = len(active)
        for c in active:
            count = sum(table[x] != table[x ^ (1 << c)] for x in values(3))
            rate = F(1,d) * (1-F(1,d))**(d-1) * F(count,8)
            minima[d] = min(minima.get(d,F(1)),rate)
    check("D01", minima == {1:1, 2:F(1,8), 3:F(1,27)} and
          all(p >= F(1,4*d*(1 if fault == "no_rare" else 1 << (d-1)))
              for d,p in minima.items()))
    # Seven inner-product coordinates, indexed by nonzero triples.
    indices = range(1,8)
    sets = {j: [(x,y) for x,y in combinations(indices,2) if x ^ y == j] for j in indices}
    if fault == "reuse_pair":
        sets[7][2] = sets[7][1]
    check("D02", all(sorted(a for pair in sets[j] for a in pair)
                     == [a for a in indices if a != j] for j in indices))
    check("D03", all(dot(z,j) == (dot(z,x) ^ dot(z, y if fault != "half_pair" else 0))
                     for z in values(3) for j in indices for x,y in sets[j]))
    histogram = [0]*8
    before = [0]*8
    for order in permutations(indices):
        pos = {j:i for i,j in enumerate(order)}
        recovered = [j for j in indices if any(max(pos[x],pos[y]) < pos[j] for x,y in sets[j])]
        for j in recovered:
            before[j] += 1
        histogram[len(recovered)] += 1
    # Integral of 1-(1-x^2)^3, not three independent events unconditionally.
    good = 1-F(2,3)**3 if fault == "independent" else sum(
        (-1)**(j+1)*F(comb(3,j),2*j+1) for j in range(1,4))
    check("D04", before == [0]+[factorial(7)*good]*7 and
          max(i for i,n in enumerate(histogram) if n) <= 4)
    # Greedy packing with a common heavy helper and nonuniform light loads.
    family = [{0,i,i+1} for i in range(1,33)]
    heavy = {j for j in range(34) if sum(j in s for s in family)*4 >= len(family)}
    pack = []
    for c in range(1,34):
        forbidden = {c}
        sets_c = []
        for group in family:
            light = group - (set() if fault == "keep_heavy" else heavy)
            if not light & forbidden:
                sets_c.append(light)
                forbidden |= light
        pack.append(len(sets_c))
    check("D05", heavy == {0} and set(pack) == {15,16})
    # Actual tree: XOR the selector with four disjoint copies of the same
    # mask along a chain. The second copy has a cancelling pair of leaves.
    # Each occurrence path identifies a separate leaf in the tree.
    dense = (((0,1),2),3)
    copies = [dense,(dense,(2,2)),dense,dense]
    tree = "selector"
    for t in copies:
        tree = (tree,t)

    def evaluate(t, x, c):
        if t == "selector":
            return bit(x,c)
        if isinstance(t,int):
            return bit(x,t)
        return evaluate(t[0],x,c) ^ evaluate(t[1],x,c)

    booked = []
    def leaves(t, path):
        if t == "selector":
            return set()
        if isinstance(t,int):
            return {path}
        ports = leaves(t[0],path+"0") | leaves(t[1],path+"1")
        if path.endswith("1") and ("1" not in path[:-1] or fault == "nested"):
            booked.append((ports,tuple(evaluate(t,x,0) for x in values(4))))
        return ports

    all_ports = leaves(tree,"")
    cost = sum(len(v) for v,_ in booked)
    count = len({name for _,name in booked})
    check("D06", cost == len(all_ports) == 18 and count == 1 and
          set.union(*(v for v,_ in booked)) == all_ports and
          all(evaluate(tree,x,c) == bit(x,c) for x,c in product(values(4),range(4))))
    duals = []
    for j,beta,lam in product((0,1,2),(0,1),range(1,6)):
        b = lam-beta-5+j
        opt = F(b,2)
        duals.append(lp([(1,-1,0),(1,1,b)],(opt,opt),
                        (F(1,2), F(1,3 if fault == "product_price" else 2))))
    check("D07", all(duals))
    # Exact greedy and priority margins in the extended size range.
    k = 1024
    n = 1 << k
    a = 4*(1 << (k//8))*k**4*(k//8)
    b = 1 << (k//16)
    v = 3*a*(1 << (k//4))
    J = (1 << 16)-17
    R = n//(J*k)
    s = R//(256*k)
    K = 2*(1 << (k//16))
    check("D08", b**16 == n and 2*v*K < isqrt(n) and
          1+b*v < (b if fault == "few_fresh" else isqrt(n))
          and k < 32*a and b >= 1 << (k//32))
    # Two-way mux. Opposing certificates for every sensitive neighbor.
    # For each pair check every surviving completion, even off the test fiber.
    mux = [bit(x,1+bit(x,0)) for x in values(3)]
    cert = [minimal(mux,x,3) for x in values(3)]
    d = max(c.bit_count() for c in cert)
    supp = support(mux,3)
    check("D09", len(supp) == 3 and d == (len(supp) if fault == "support_size" else 2))
    certs = []
    for j in sorted(supp):
        for x in values(3):
            y = x ^ (1 << j)
            if mux[x] == mux[y]:
                continue
            both = cert[x] | (0 if fault == "discard_second" else cert[y])
            common = both & ~(1 << j)
            valid = [z for z in values(3) if not ((x ^ z) & common)]
            certs.append(common.bit_count() <= 2*d-2 and all(
                mux[z] == mux[x] ^ bit(x ^ z,j) for z in valid))
    check("D10", len(certs) == 12 and all(certs))
    # Exact probabilities of isolating an essential bit for all 3-input tables.
    exact = []
    for truth in values(8):
        table = [bit(truth,x) for x in values(3)]
        d = max(1,max(minimal(table,x,3).bit_count() for x in values(3)))
        p = F(1,2*d+1)
        masses = [F(0)]*3
        for live in values(3):
            for base in values(3):
                out = [table[(x & live) | (base & ~live)] for x in values(3)]
                local = support(out,3)
                if len(local) == 1:
                    masses[min(local)] += p**live.bit_count() * (1-p)**(3-live.bit_count())/8
        denom = 1 if fault == "cheap_witness" else 12*d*(1 << (2*d-2))
        exact.append(sum(masses) <= 1 and all(masses[j] >= F(1,denom)
                                               for j in support(table,3)))
    check("D11", all(exact))
    # A strength-4 covering array on five bits. The test column hides a change
    # at 11111, so a test-compatible candidate need not be a certificate there.
    tests = [x for x in values(5) if x.bit_count() % 2 == 0]
    if fault == "missing_test":
        tests.pop()
    parts = [(mask,x) for mask in values(5) if mask.bit_count() <= 2
             for x in values(5) if x & mask == x]
    check("D12", all({x & mask for x in tests} == {x & mask for x in values(5)}
                     for mask in values(5) if mask.bit_count() <= 4))
    table = [bit(x,1+bit(x,0)) ^ int(x == 31) for x in values(5)]
    candidates = [(mask,x,v) for mask,x in parts for v in range(2)
                  if all(table[y] == v for y in tests if y & mask == x)]
    opposite = [(m,x,n,y) for m,x,v in candidates for n,y,w in candidates if v != w]
    check("D13", bool(opposite) and all((m & n & (x ^ y)) != 0 for m,x,n,y in opposite)
          and any(any(table[t] != v for t in (tests if fault == "true_candidate" else values(5))
                      if t & mask == x) for mask,x,v in candidates))
    fiber = [x for x in values(5) if minimal(table,x,5).bit_count() <= 2]
    trace = []
    for x in values(5):
        seen = 0
        for step in range(3):
            left = [(m,v) for m,y,v in candidates if not (x ^ y) & seen & m]
            signs = {v for _,v in left}
            if len(signs) < 2:
                break
            seen |= next(m for m,v in left if v)
        out = int((0 if fault == "opposite_sign" else 1) in signs)
        trace.append(step <= 2 and seen.bit_count() <= 4 and len(signs) <= 1
                     and all(table[z] == out for z in fiber if not (x ^ z) & seen))
    check("D14", len(fiber) == 24 and all(trace))
    check("D15", floor_ok(R,n,J*k) and floor_ok(s,R,256*k) and (J*k)**2 <= n and
          R*J*k <= n and 128*k*s <= R and
          (K if fault != "tight_leak" else 1)**16 >= 32*(1 << (4*s).bit_length()))
    return [str(minima[j]) for j in sorted(minima)], histogram, (min(pack),max(pack))


def adaptive(fault, check):
    # Actual laws: choose a table once, then draw each coordinate from its own fiber.
    tables = [3,5,6,9,10,12]
    words = range(4)
    r = 3
    xs = list(product(words,repeat=r))
    labels = list(values(r))
    fibers = conditioned(tables, words, r)
    def cell(x):
        return 2*bit(x[0],0) + (bit(x[1],1) ^ bit(x[2],0))
    # Distinguish stable table-wise maximization from a single common label.
    choices = []
    scores = []
    for g in tables:
        dist = [[sum(cell(x) == y for x in group) for group in fibers[g]] for y in values(2)]
        choices.append([row.index(max(row)) for row in dist])
        scores.append(F(sum(map(max,dist)),8))
    check("E01", len(set(map(tuple,choices))) > 1 and
          all(F(sum(sum(cell(x) == y for x in fibers[g][choices[
              0 if fault == "fixed_answer" else i][y]]) for y in values(2)),8) == scores[i]
              for i,g in enumerate(tables)))
    # Compute the mixture per cell from individual table weights in two ways.
    table_ok, mixture_ok, moments, row_ok = [], [], [], []
    measured = F(0)
    for y in values(2):
        targets = {g:choices[i][y] for i,g in enumerate(tables)}
        weights = {}
        for g in tables:
            z = targets[g]
            weights[g] = [prod(1 + (-1)**(bit(z,i) ^ bit(g,w)) for i,w in enumerate(x))
                          for x in xs]
            idx = z ^ int(fault == "wrong_fiber" and g == 10)
            reference = [F(len(xs),len(fibers[g][idx])) if x in fibers[g][idx] else 0
                         for x in xs]
            table_ok.append(weights[g] == reference and sum(reference) == len(xs))
        mix = [F(sum(w),len(tables)) for w in zip(*weights.values(), strict=True)]
        direct = []
        for x in xs:
            if fault == "resample":
                den = prod(F(sum(2*int(bit(g,u) == bit(targets[g],i)) for g in tables),6)
                           for i,u in enumerate(x))
            else:
                den = F(8*sum(x in fibers[g][targets[g]] for g in tables),6)
            direct.append(den)
        mixture_ok.append(mix == direct)
        measured += sum(w for x,w in zip(xs,mix,strict=True) if cell(x) == y)/len(xs)
        for p in (2,3):
            replicas = F(0)
            for gs in product(tables,repeat=p):
                row_terms = []
                for i in range(r):
                    body = F(1)
                    for t in range(2,p+1):
                        for subset in combinations(range(p),t):
                            v = F(sum((-1)**par(bit(gs[j],u) for j in subset) for u in words),4)
                            sign = (-1)**par(bit(targets[gs[j]],i) for j in subset)
                            body += v*(1 if fault == "common_sign" else sign)
                    truth = F(sum(prod(2*int(bit(g,u) == bit(targets[g],i)) for g in gs)
                                  for u in words),4)
                    row_ok.append(body == truth and truth >= 0)
                    row_terms.append(body)
                replicas += prod(row_terms)
            replicas /= (len(tables)**p - int(fault == "without_replacement"))
            moments.append((p,sum(v**p for v in mix)/len(xs),replicas))
    check("E02", all(table_ok))
    check("E03", all(mixture_ok))
    check("E04", all(row_ok))
    check("E05", all(direct == replica for _,direct,replica in moments))
    check("E06", measured == sum(scores)/(5 if fault == "bad_mean" else 6))
    # Noise inequality at rho=1/3, so 2/(1+rho)=3/2.
    # Check every nonempty balanced subfamily and every fixed sign flip.
    noise = []
    for subset in range(1,64):
        group = [g for i,g in enumerate(tables) if bit(subset,i)]
        for v in values(4):
            m = sum(4**(4-(g ^ h ^ v).bit_count()) * 2**(g ^ h ^ v).bit_count()
                    for g,h in product(group,repeat=2))
            kernel = F(m,3**4 * 16**(1 if fault == "one_density" else 2))
            noise.append(kernel**2 <= F(len(group),16)**3)
    check("E07", all(noise))
    # Erase two untouched rows, retaining order and a repeated reference to row 3.
    erased = []
    for g,groups in conditioned(tables,words,4).items():
        for z,group in enumerate(groups):
            observed = [sum(cell((x[3],x[1],x[3])) == j for x in group) for j in values(2)]
            sub = bit(z,3) + 2*bit(z,0 if fault == "wrong_row" else 1)
            reduced = conditioned([g],words,2)[g][sub]
            erased.append(observed == [4*sum(cell((x[0],x[1],x[0])) == j for x in reduced)
                                       for j in values(2)])
    check("E08", all(erased))
    return str(measured), [str(v) for _,v,_ in moments[:2]], len(row_ok), len(noise)



def game(fault, check):
    alpha = [F(2,5),F(1,2),F(3,5),F(2,3),F(4,5),1,F(3,2)]
    bounds = []
    for a in alpha:
        for j in (1,F(1,2)):
            v = 1-(1+j)*a
            bounds.append(lp([(1,-1,0,0),(0,1,-1,-a),(0,0,1,1-j*a)],
                             (v,v,1-j*a),(1,1,1)))
        v = 1-a
        bounds.append(lp([(1,-1,0,0),(0,1,-1,0),(0,0,1,v)], (v,v,v),(1,1,1)))
    half = F(1,2)
    bounds.append(lp([(1,-1,0,0),(0,1,-1,0),(0,1,1,1)],
                     (half,half,half),(1,half,1 if fault == "row_price" else half)))
    check("F01", all(bounds))
    # Largest integer log surplus certified by (13), including all floors.
    runs = []
    for k,m,best in [(648,None,282),(625,1 << 240,322)]:
        D = 1 << (k-1)
        rad = k if m else k//2
        p = isqrt(rad)
        J = (1 << p)-p-1
        r = m or isqrt(D)//J + int(fault == "extra_row")
        R = D//(J*r) - int(fault == "short_R")
        s = R//(256*k) + int(fault == "short_divisor") if m else r
        q = (4*s).bit_length() - int(fault == "short_cell")
        # Exact comparisons at both endpoints, never just a coarse logarithm.
        runs.append((p*p <= rad < (p+1)**2 and (J*r)**2 <= D and
                     (bool(m) or D < (J*(r+1))**2),
                     floor_ok(R,D,J*r),
                     (not m or floor_ok(s,R,256*k)) and 128*k*s <= R,
                     (1 << (q-1)) < 4*s+1 <= 1 << q,
                     s**p,32*(1 << q),p,best))
    check("F02", all(a[0] for a in runs))
    check("F03", all(a[1] for a in runs))
    check("F04", all(a[2] for a in runs))
    check("F05", all(a[3] for a in runs))
    bests = []
    for *_,power,h,p,best in runs:
        coeff = 24 if fault == "half_cut" else 48
        bests.append(h*(coeff << best)**p <= power < h*(coeff << (best+1))**p)
    check("F06", all(bests))
    # A real grouped game, g the identity, two banks of two positions.
    # Alice sends the name. Bob accepts equality or sends his input.
    # Alice then sends the least differing raw position.
    def name(x):
        return (x & (x >> 2)) & 3
    raw = []
    rectangles = []
    branches = []
    for j in values(2):
        alice = [x for x in values(4) if name(x) == j]
        bob = [y for y in values(4) if name(y) == j]
        rectangles.append((alice,bob))
        children = []
        for y in values(4):
            if y in bob:
                continue
            leaves = []
            for i in range(4):
                group = [x for x in alice if (x ^ y) & ((1 << (i+1))-1) == 1 << i]
                if group:
                    rectangles.append((group,[y]))
                    oriented = bit(y,i) ^ int(fault != "invert_raw")
                    raw.append((group,y,i,oriented))
                    leaves.append((i,oriented))
            children.append(leaves)
        branches.append(children)
    pairs = [(x,y) for a,b in rectangles for x in a for y in b]
    check("F07", sorted(pairs) == list(product(values(4),repeat=2)) and
          all(all(bit(x,i) == orient != bit(y,i) for x in group)
              for group,y,i,orient in raw))
    selector = []
    for x,P in product(values(4),values(4)):
        # OR at Alice, AND at Bob. Each Bob node includes its reject leaf.
        aggregate = any(bit(P,j) and all(
            (all if fault == "and_alice" else any)(bit(x,i) == sign for i,sign in leaf)
            for leaf in branch) for j,branch in enumerate(branches))
        selector.append(aggregate == bit(P,name(x)))
    check("F08", all(selector))
    banks = []
    for bank in range(2):
        outside = 3 << (2*bank if fault == "bad_bank" else 2*(1-bank))
        free = [x for x in values(4) if x & outside == outside]
        live = {i for group,y,i,_ in raw if y in free and set(group) & set(free)}
        banks.append({name(x) for x in free} == set(values(2)) and
                     live == {2*bank,2*bank+1})
    check("F09", all(banks))
    # Encode a nontrivial subset of the labels into short private names.
    labels = [11,9,30,5,17,6,21,3,0]
    coded = []
    for pos,j in enumerate(labels):
        for sign in range(2):
            base = sign if fault != "unsigned" else 0
            tests = [sum(bit(code,i) << index for code,index in enumerate(labels))
                     for i in range(4)]
            decoded = sum((bit(P,j) ^ sign ^ base) << i for i,P in enumerate(tests))
            coded.append(pos == decoded)
    check("F10", all(coded))
    return [a[-1] for a in runs], len(raw), len(pairs), len(selector)


# The execution manifest and the fault oracle are separate fixed records.
# Duplicate IDs, accidental failure at a different check, and silent omissions
# of normal checks or mutants must all fail the replay.
MANIFEST = (
    (budgets, "drop_input same_width all_shared center short_power root_budget"),
    (affine, "skip_two omit_target skip_last alias diagonal zero_pair single_output lost_shift"),
    (certificates, "injective one_run free_pin zero_redundancy flip_inside left_only upper_round"),
    (repairs, "no_rare reuse_pair half_pair independent keep_heavy nested product_price few_fresh "
              "support_size discard_second cheap_witness missing_test true_candidate "
              "opposite_sign tight_leak"),
    (adaptive, "fixed_answer wrong_fiber resample common_sign without_replacement bad_mean "
               "one_density wrong_row"),
    (game, "row_price extra_row short_R short_divisor short_cell half_cut invert_raw "
           "and_alice bad_bank unsigned"),
)
ORACLE = (
    ("same_width","A02"), ("all_shared","A03"), ("root_budget","A06"),
    ("center","A04"), ("drop_input","A01"), ("short_power","A05"),
    ("diagonal","B05"), ("skip_last","B03"), ("zero_pair","B06"),
    ("omit_target","B02"), ("alias","B04"), ("lost_shift","B08"),
    ("skip_two","B01"), ("single_output","B07"),
    ("zero_redundancy","C04"), ("free_pin","C03"), ("left_only","C06"),
    ("injective","C01"), ("flip_inside","C05"), ("one_run","C02"), ("upper_round","C07"),
    ("reuse_pair","D02"), ("no_rare","D01"), ("independent","D04"),
    ("product_price","D07"), ("keep_heavy","D05"), ("few_fresh","D08"),
    ("half_pair","D03"), ("nested","D06"),
    ("support_size","D09"), ("cheap_witness","D11"), ("discard_second","D10"),
    ("tight_leak","D15"), ("true_candidate","D13"), ("missing_test","D12"),
    ("opposite_sign","D14"), ("wrong_row","E08"), ("resample","E03"), ("common_sign","E04"),
    ("bad_mean","E06"), ("wrong_fiber","E02"), ("one_density","E07"),
    ("fixed_answer","E01"), ("without_replacement","E05"),
    ("short_divisor","F04"), ("row_price","F01"), ("and_alice","F08"),
    ("short_R","F03"), ("bad_bank","F09"), ("half_cut","F06"),
    ("unsigned","F10"), ("invert_raw","F07"), ("extra_row","F02"), ("short_cell","F05"),
)


class Mismatch(RuntimeError):
    """Only a named false mathematical predicate is a mutant rejection."""


def main():
    faults = [key for _,spec in MANIFEST for key in spec.split()]
    expected = dict(ORACLE)
    ids = {f"{letter}{i:02d}" for letter,n in zip("ABCDEF",(6,8,7,15,8,10),strict=True)
           for i in range(1,n+1)}
    if (len(faults) != len(set(faults)) or set(faults) != set(expected)
            or len(ORACLE) != len(expected) or len(ORACLE) != len(ids)
            or set(expected.values()) != ids or len({s for s,_ in MANIFEST}) != 6):
        raise RuntimeError("invalid fault manifest or oracle")
    baseline, rejected = set(), set()
    for suite,spec in MANIFEST:
        local = {expected[key] for key in spec.split()}
        for mutant in [""]+spec.split():
            seen = set()

            def check(identifier, ok):
                if identifier not in local or identifier in seen or type(ok) is not bool:
                    raise RuntimeError(("invalid check",identifier))
                seen.add(identifier)
                if not ok:
                    raise Mismatch(identifier)
            try:
                result = suite(mutant,check)
            except Mismatch as error:
                if not mutant or error.args != (expected[mutant],) or mutant in rejected:
                    raise RuntimeError((suite.__name__,mutant,error.args)) from error
                rejected.add(mutant)
            else:
                if mutant or seen != local or baseline & seen:
                    raise RuntimeError(("survivor or coverage gap",mutant,seen ^ local))
                baseline.update(seen)
                normal = result
        print(suite.__name__, normal, "rejected",len(local))
    if baseline != ids or rejected != set(faults):
        raise RuntimeError("incomplete replay")
    print("unique checks",len(baseline),"named mutant rejections",len(rejected))


if __name__ == "__main__":
    main()
