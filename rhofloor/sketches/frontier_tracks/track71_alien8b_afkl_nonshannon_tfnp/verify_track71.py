"""Exact independent checks of Track 71. Requires only the standard library."""

import argparse
from collections import Counter, defaultdict, deque
from fractions import Fraction as Q
from itertools import chain, combinations, permutations, product
from math import factorial, prod
from random import Random


def check(ok, label):
    if not ok:
        raise AssertionError(label)


def edge(x, y):
    return tuple(sorted((x, y)))


def loads(graph, routes, rate):
    use = Counter()
    for (s, t), paths in routes.items():
        check(sum(w for _, w in paths) == rate, "demand mass")
        for path, w in paths:
            check(path[0] == s and path[-1] == t and w >= 0, "path endpoints")
            for x, y in zip(path, path[1:]):
                use[edge(x, y)] += w
    check(use.keys() <= graph and max(use.values()) <= 1, "unit capacity")
    return use


def butterfly():
    for k in (2, 4, 8):
        for x in product(range(2), repeat=k):
            bit = sum(x) % 2
            for i, xi in enumerate(x):
                check(bit ^ ((sum(x) - xi) % 2) == xi, "XOR recovery")
    graph = {(0, 2), (1, 2), (2, 3), (3, 4), (3, 5), (0, 5), (1, 4)}
    paths = [(0, 2, 1, 4), (0, 5, 3, 4), (1, 2, 0, 5), (1, 4, 3, 5)]
    routes = defaultdict(list)
    for path in paths:
        routes[path[0], path[-1]].append((path, Q(1, 2)))
    use = loads(graph, routes, 1)
    check(use[2, 3] == 0 and len(use) == 6, "unused bridge")
    bank = {0, 5}
    check(sum((u in bank) != (v in bank) for u, v in graph) == 2, "butterfly cut")
    print("Butterfly k=2,4,8 XOR recovery, undirected B2 flow=cut=1")


def distances(adj, u):
    dist = {u: 0}
    todo = deque([u])
    while todo:
        v = todo.popleft()
        for w in adj[v]:
            if w not in dist:
                dist[w] = dist[v] + 1
                todo.append(w)
    return dist


def barrel(n, mutation):
    bits = n.bit_length() - 1
    gates = []
    wires = list(range(n))

    def gate(u, v, op):
        idx = n + bits + len(gates)
        gates.append((u, v, op))
        return idx

    for b in range(bits):
        shifted = []
        for j in range(n):
            a = gate(wires[j], n + b, lambda x, y: x & ~y)
            c = gate(wires[(j + (1 << b)) % n], n + b, lambda x, y: x & y)
            shifted.append(gate(a, c, lambda x, y: x | y))
        wires = shifted
    check(len(set(wires)) == n, "output injection")
    base = n + bits + len(gates)
    last = list(range(base))
    adj = defaultdict(set)
    copies = []
    for g, (a, b, _) in enumerate(gates):
        target = n + bits + g
        for offset, w in enumerate((a, b)):
            slot = base + 2 * g + offset
            parent = w if mutation == "comb" else last[w]
            for u in (parent, target):
                adj[u].add(slot)
                adj[slot].add(u)
            last[w] = slot
            copies.append(parent)
    check(max(map(len, adj.values())) == 3, "comb degree")
    check(sum(map(len, adj.values())) == 8 * len(gates), "handshake")
    # Bit-parallel evaluation of all basis inputs, one bit per independent test.
    for k in range(n):
        values = {i: 1 << i for i in range(n)}
        values.update({n + j: -((k >> j) & 1) for j in range(bits)})
        for g, (_, _, op) in enumerate(gates):
            slot = base + 2 * g
            for t in (slot, slot + 1):
                values[t] = values[copies[t - base]]
            values[n + bits + g] = op(values[slot], values[slot + 1])
        check(all(values[w] == 1 << ((j + k) % n) for j, w in enumerate(wires)), "shift")
    d = 0
    while 4 * 3 ** (d + 1) <= n:
        d += 1
    totals = [0] * n
    for i in range(n):
        dist = distances(adj, i)
        counts = Counter(dist.values())
        for t in range(1, max(counts) + 1):
            check(counts[t] <= 3 * 2 ** (t - 1), "Moore shell")
            check(sum(counts[s] for s in range(t + 1)) <= 3 * 2**t - 2, "Moore ball")
        for k in range(n):
            totals[k] += min(d + 1, dist[wires[(i - k) % n]])
    check(2 * max(totals) >= n * (d + 1), "shift average")
    print(f"Shift n={n} gates={len(gates)} edges={4*len(gates)} d={d} max clipped sum={max(totals)}")


def bipartite(m, missing, mutation):
    a, b = range(m), range(m, m + 3)
    graph = set(product(a, b))
    if missing:
        graph.remove((2, 5))
    rate = Q(2, 3) if missing else Q(3, 4)
    routes = defaultdict(list)
    for side, other in ((a, b), (b, a)):
        for u, v in combinations(side, 2):
            for w in other:
                if edge(u, w) not in graph or edge(v, w) not in graph:
                    continue
                weight = rate / len(other)
                if missing:
                    weight = Q(1, 3) if v == side[-1] or w == other[-1] else Q(1, 6)
                    if mutation == "mass":
                        weight = Q(1, 3)
                routes[u, v].append(((u, w, v), weight))
    use = loads(graph, routes, rate)
    check(2 * len(routes) * rate == len(graph) == sum(use.values()), "Shannon saturation")
    print(f"Bipartite edges={len(graph)} pairs={len(routes)} routing=Shannon={rate}")
    if m == 3 and not missing:
        # K3,3 adjacency has eigenvalues 3,-3,0,0,0,0. Compute every cut.
        cuts = []
        for mask in range(1, 63):
            s = {i for i in range(6) if mask >> i & 1}
            cross = sum((u in s) != (v in s) for u, v in graph)
            cuts.append(Q(cross, len(s) * (6 - len(s))))
        flow = Q(9, 9 + 2 * 6)
        mean = Q(9 + 2 * 6, 15)
        check(min(cuts) / flow >= Q(5, 6) * mean, "Fiedler")
        print(f"K3,3 all pairs mean={mean} min cut={min(cuts)} flow upper={flow}")


def vamos(mutation):
    for r, mode in ((Q(1), "Shannon"), (Q(33, 34), "ZY"), (Q(15, 16), "Ingleton")):
        if mode == "ZY" and mutation == "zy":
            r += Q(1, 1000)
        h = [0 if s == 0 else 2*r if s.bit_count() == 1 else
             3 if s in (3, 5, 6, 9, 10) else 4*r for s in range(16)]
        for a, b in product(range(16), repeat=2):
            check(h[a] <= h[a | b], "monotonicity")
            check(h[a] + h[b] >= h[a & b] + h[a | b], "submodularity")
        check(all(2*r <= h[s] <= 2 for s in (1, 2, 4, 8)), "singleton caps")
        check(all(h[s] == 4*r for s in (12, 7, 11, 13, 14, 15)), "recoveries")

        def info(a, b, c=0):
            return h[a | c] + h[b | c] - h[c] - h[a | b | c]

        zy, ing = [], []
        for a, b, c, d in permutations((1, 2, 4, 8)):
            z = info(c, d) + info(a, b, c) + info(a, b, d) - info(a, b)
            ing.append(z)
            zy.append(z + info(c, a | b) + 2 * info(a, b, c) - info(a, b))
        if mode == "Shannon":
            check(min(ing) < 0 and min(zy) < 0 and r == 1, "strict separation")
        elif mode == "ZY":
            check(min(zy) == 0 and 34 * r == 33, "ZY optimum")
        else:
            check(min(ing) == 0 and 16 * r == 15, "Ingleton optimum")
        print(f"Vamos {mode} R={r} min ZY={min(zy)} min Ingleton={min(ing)}")


def finite_search():
    oracles = 0
    for enc in product(range(4), repeat=2):
        for dec in product(range(2), repeat=4):
            if all(y not in enc or enc[dec[y]] == y for y in range(4)):
                oracles += 1
                check(all((y not in enc) == (enc[dec[y]] != y) for y in range(4)), "preimages")
            pad = [x + 1 for x in dec]
            collisions = [(i, j) for i, j in combinations(range(4), 2) if pad[i] == pad[j]]
            check(collisions and 0 not in pad, "PPP padding")
            for i, j in collisions:
                y = i if enc[dec[i]] != i else j
                check(enc[dec[y]] != y, "collision reduction")
    check(oracles == 112, "valid preimage oracle count")
    print(f"TFNP 256 encoder/decoder pairs, every padded collision and all {oracles} valid preimage oracles")


def core(mutation):
    points = list(range(16))
    images = set()
    moments = {0x1ee1: [0] * 11, 0x1be4: [0] * 11}
    weights = {0x0359: [Q(x, 2) for x in (3, -1, -1, -2, -2, -2, 2, -1, -1, 2, 1)],
               0x6aaa: [0, 2, 0, 0, 0, 1, 1, 1, 0, 0, 0]}
    if mutation == "ptf":
        weights[0x0359][6] *= -1
    check([sum(map(abs, w)) for w in weights.values()] == [9, 5], "norms")
    for x in points:
        bits = [(x >> j) & 1 for j in range(4)]
        a, b, c, d = bits
        t = (1 ^ a) + 2 * (1 ^ b ^ c) + 4 * b + 8 * d
        if mutation == "agl":
            t ^= 1
        images.add(t)
        check((0x1ee1 >> t) & 1 == (0x1be4 >> x) & 1, "affine collapse")
        for y in (0, 1):
            p = c ^ d
            cnf = (not a or p == y) and (not b or p == y) and (a ^ b or a ^ p != y)
            check(bool(cnf) == ((0x1ee1 >> x) & 1 == y), "P4 clauses")
            q = b ^ d
            cnf = (a or q == y) and (b ^ c or q == y) and (a ^ b ^ c or a ^ q == y)
            check(bool(cnf) == ((0x1be4 >> x) & 1 == y), "MUX clauses")
        z = [1 - 2*i for i in bits]
        row = [1] + z + [u*v for u, v in combinations(z, 2)]
        for f, on in ((0x1ee1, a == b), (0x1be4, b != c)):
            if on and not (mutation == "dual" and x == 0):
                for j, mon in enumerate(row):
                    moments[f][j] += Q(mon * (-1)**((f >> x) & 1), 8)
        for f, ws in weights.items():
            value = sum(u*v for u, v in zip(row, ws))
            check((-1)**((f >> x) & 1) * value >= 1, "PTF margin")
    check(len(images) == 16, "affine bijection")
    check(not any(chain.from_iterable(moments.values())), "dual moments")
    print("AGL and clauses 16 inputs, 22 zero moments, both PTF margins and norms")


def sequences(n, left, start=0):
    if left == 0:
        yield ()
    for h in range(start, n):
        for length in range(1, left + 1):
            for tail in product(range(h + 1, n), repeat=length - 1):
                for suffix in sequences(n, left - length, h + 1):
                    yield ((h,) + tail,) + suffix


def partner(seq, mutation):
    later = {}
    for j in reversed(range(len(seq))):
        active = seq[j]
        seen = {}
        for i, v in enumerate(active):
            if v in later:
                k = later[v]
                c = seq[k]
                t = 0 if mutation == "rotate" else c.index(v)
                merged = active[:i] + c[t:] + c[:t] + active[i:]
                return seq[:j] + (merged,) + seq[j+1:k] + seq[k+1:]
            if v in seen:
                t = seen[v]
                c = active[t:i]
                r = c.index(min(c))
                split = (active[:t] + active[i:], c[r:] + c[:r])
                return tuple(sorted(seq[:j] + split + seq[j+1:]))
            seen[v] = i
        later.update(dict.fromkeys(active, j))
    return seq


def arcs(seq):
    return Counter((u, v) for c in seq for u, v in zip(c, c[1:] + c[:1]))


def clows(mutation):
    for n in range(7):
        all_seq = set(sequences(n, n))
        covers = 0
        signed = unsigned = spurious = 0
        rng = Random(3030 + n)
        mat = [[int(i == j or rng.random() < 0.75) for j in range(n)] for i in range(n)]
        for s in all_seq:
            t = partner(s, mutation)
            check(t in all_seq and partner(t, mutation) == s, "clow involution")
            cover = len(set(chain.from_iterable(s))) == n
            check((s == t) == cover and arcs(s) == arcs(t), "clow arcs")
            covers += cover
            if not cover:
                check(abs(len(t) - len(s)) == 1, "clow parity")
            w = prod(mat[u][v] for u, v in arcs(s).elements())
            signed += (-1)**(n + len(s)) * w
            unsigned += w
            spurious += w * (not cover)
        det = perm = 0
        for p in permutations(range(n)):
            w = prod(mat[i][j] for i, j in enumerate(p))
            det += (-1)**sum(x > y for x, y in combinations(p, 2)) * w
            perm += w
        check(covers == factorial(n) and (len(all_seq) > covers) == (n >= 3), "clow count")
        check(signed == det and unsigned - spurious == perm, "Leibniz expansion")
        print(f"Clows n={n} total={len(all_seq)} covers={covers} seeded noncovers={spurious} det={det} perm={perm}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--mutate", choices=("comb", "mass", "zy", "agl", "dual", "ptf", "rotate"))
    mutation = parser.parse_args().mutate
    butterfly()
    for n in (4, 16, 64):
        barrel(n, mutation)
    for m, missing in ((2, False), (3, True), (3, False)):
        bipartite(m, missing, mutation)
    vamos(mutation)
    finite_search()
    core(mutation)
    clows(mutation)
    print("PASS")


if __name__ == "__main__":
    main()
