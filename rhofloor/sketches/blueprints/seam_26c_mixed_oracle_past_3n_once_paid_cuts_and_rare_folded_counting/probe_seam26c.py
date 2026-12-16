#!/usr/bin/env python3
"""Finite witnesses and adversarial checks for Seam 26C. See SEAM_REPORT.md."""
import os
import random
import resource
import sys
import warnings
from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, isqrt

if not __debug__:
    raise RuntimeError("assertions required")
assert sys.flags.optimize == 0 and sys.flags.dont_write_bytecode and sys.dont_write_bytecode
assert "error" in sys.warnoptions and warnings.filters[0][0] == "error"
assert os.nice(0) >= 10 and len(os.sched_getaffinity(0)) == 1
assert resource.getrlimit(resource.RLIMIT_AS)[0] == 1 << 30

R = random.Random(2603)


def lg(x):
    assert x >= 1
    return (x - 1).bit_length()


def ceildiv(a, b):
    return (a+b-1)//b


def bit(x, i):
    return (x >> i) & 1


def pack(bits):
    return sum(b << i for i, b in enumerate(bits))


def vec(n):
    return range(1 << n)


def truth(c, x, y, mask):
    return ((mask ^ (x | y) if c & 1 else 0)
            | (x & (mask ^ y) if c & 2 else 0)
            | (y & (mask ^ x) if c & 4 else 0)
            | (x & y if c & 8 else 0))


def cols(n, rows):
    return [pack(bit(x, j) for x in rows) for j in range(n)]


def params(N, power):
    s = 5*N
    if power:
        lo, hi = 0, N*N+1
        while hi-lo > 1:
            mid = (hi+lo)//2
            if mid**10 < N**11:
                lo = mid
            else:
                hi = mid
        s = hi
        assert (s-1)**10 < N**11 <= s**10
    a = lg(s+N+2)
    b = (2*s+1)*a+4*s
    d = lg(2*b)
    assert 4*s*a < 2*b <= 1 << d < 4*b
    return s, a, b, d


def excess(edges):
    return len(edges) - len({p for e in edges for p in e})


def bike(edges):
    adj = defaultdict(list)
    for i, (a, b) in edges.items():
        adj[a].append((b, i))
        adj[b].append((a, i))
    for root in adj:
        path = {root: ()}
        more, tree = set(), set()
        queue = deque([root])
        while queue:
            v = queue.popleft()
            for u, i in adj[v]:
                if u not in path:
                    path[u] = path[v]+(i,)
                    tree.add(i)
                    queue.append(u)
                elif i not in tree:
                    more.add(i)
                    if len(more) == 2:
                        out = more.union(*(path[x] for j in more for x in edges[j]))
                        assert excess([edges[j] for j in out]) == 1
                        return out
    return set()


def graph_checks():
    totals = Counter()
    def grow(edges):
        seen, chosen = set(), set()
        old = 0
        while True:
            contracted = {i: tuple(-1 if v in seen else v for v in e)
                          for i, e in enumerate(edges) if i not in chosen}
            lift = bike(contracted)
            if not lift:
                assert excess(edges) <= old + int(bool(chosen))
                return
            if chosen:
                totals["later"] += 1
            totals["rounds"] += 1
            chosen |= lift
            seen.update(v for i in lift for v in edges[i])
            new = len(chosen)-len(seen)
            assert new >= old+1
            old = new
    for length in range(1, 8):
        for edges in combinations_with_replacement(list(combinations_with_replacement(range(3), 2)), length):
            totals["graphs"] += 1
            grow(edges)
    for i in range(60):
        size = R.randrange(5, 50)
        edges = [(R.randrange(size), R.randrange(size)) for _ in range(2*size)]
        grow(edges)
    assert totals["later"]
    # A path has negative excess. Erasing the heads in the suffix changes this.
    for m in range(6, 70):
        path = [(i, i+1) for i in range(m)]
        r = m//2
        cut = [tuple(min(j, m-r+1) for j in e) for e in path]
        assert excess(path) == -1 and excess(cut) == r-2 and bike(dict(enumerate(cut)))
    for L in (40, 80, 160, 512):
        n = 1 << L
        assert F(1*L+1, L)**(16*L*L-1) > 3*(2*n+1)**2
        assert (4*L+1)*(64*L*L+2) < n//L
    print("graph", dict(totals))


# Constants are negative IDs. Keep physical occurrences, including repeated pins.
def eval_net(n, gates, x, oracle):
    v = {-1: 0, -2: 1, **{i: bit(x, i) for i in range(n)}}
    for i, (c, args) in gates.items():
        code = c if c is not None else oracle[len(args)]
        v[i] = bit(code, pack(v[j] for j in args))
    return v


def mixed_trial(n, gates, oracle, stats):
    out = max(gates)
    used = {out}
    for i in sorted(gates, reverse=True):
        if i in used:
            used.update(gates[i][1])
    gates = {i: row for i, row in gates.items() if i in used}
    if not all(i in used for i in range(n)):
        return
    stats["pruned"] += 1
    pins = [p for _, args in gates.values() for p in args]
    fan = Counter(pins)
    price = sum(len(a) if c is None else 1 for c, a in gates.values())
    calls = sum(c is None for c, _ in gates.values())
    stats["with oracle"] += bool(calls)
    branches = {i for i in used if i >= 0 and fan[i] >= 2}
    assert sum(fan[i]-1 for i in branches)+fan[-1]+fan[-2] == price-calls-n+1
    marks, private = {}, {}
    for i in range(n):
        (private if i in branches else marks)[i] = i
    for i, (_, args) in gates.items():
        got = [marks[j] for j in args if j in marks]
        if len(got) == 1 and i != out:
            (private if i in branches else marks)[i] = got[0]
    B = set(private)
    T = sorted((branches-B) | {out})
    S = sorted(i for i in B if fan[i] == 2)
    extra = sum(fan[i]-2-(i in B and fan[i] > 2) for i in branches)
    assert len(S)-len(T) >= 2*len(B)+n-price+calls+extra-2
    heads = defaultdict(list)
    owners = {}
    def expand(p, root):
        if p < 0:
            return ("c", -1-p)
        if p != root and p in branches:
            heads[p].append(root)
            return ("r", p)
        if p < n:
            assert p not in owners
            owners[p] = root
            return ("x", p)
        c, args = gates[p]
        return ("g", c if c is not None else oracle[len(args)], tuple(expand(j, root) for j in args))
    forms = {i: expand(i, i) for i in sorted(branches | {out})}
    assert all(len(heads[i]) == fan[i] for i in branches)
    assert all(owners[j] == i for i, j in private.items())
    values = [eval_net(n, gates, x, oracle) for x in vec(n)]
    tests = set()
    for r in {1, len(T), max(1, len(T)//2)}:
        tail = set(T[-r:])
        edges = {i: tuple(-1 if p in B | tail else p for p in heads[i]) for i in S}
        sub = bike(edges)
        if sub:
            stats["bikes"] += 1
            assert len(sub)-len({p for i in sub for p in heads[i]}-tail-B) >= 1
            tests.add((r, tuple(sorted(sub))))
        if B:
            tests.add((r, tuple(sorted(B))))
            tests.add((r, (min(B),)))
            if S:
                tests.add((r, tuple(S)))
    for r, subset in tests:
        U, tail = set(subset), set(T[-r:])
        dst = {p for i in U | tail for p in heads[i]}
        Y, Z = dst & (B-U), dst-B-tail
        assert Z == {p for i in U for p in heads[i]}-B-tail
        assert len(U | tail | Y | Z) <= len(U)+r+sum(fan[i] for i in U | tail)
        raw = {private[i] for i in U | Y}
        mask = sum(1 << j for j in raw)
        pins = R.randrange(1 << n) & ~mask
        test = sorted(Y | Z | {out})
        def transcript(x):
            return tuple(values[x][j] for j in test)
        rows = [x for x in vec(n) if x & ~mask == pins]
        guess, count = Counter(transcript(x) for x in rows).most_common(1)[0]
        assert count*(1 << len(test)) >= 1 << len(raw)
        frozen = dict(zip(test, guess))
        retained = U | Y | Z | tail
        fixed, compiled = {}, {}
        def apply(node, x, roots):
            ty, arg, *rest = node
            if ty == "c":
                return arg
            if ty == "x":
                return bit(x, arg)
            if ty == "r":
                return roots[arg]
            return bit(arg, pack(apply(w, x, roots) for w in rest[0]))
        def substitute(node):
            ty, a, *rest = node
            if ty == "r" and a in fixed:
                return ("c", fixed[a])
            if ty == "x" and a not in raw:
                return ("c", bit(pins, a))
            if ty == "g":
                return ("g", a, tuple(substitute(w) for w in rest[0]))
            return node
        for j, f in forms.items():
            if j in retained:
                compiled[j] = substitute(f)
            else:
                fixed[j] = apply(f, pins, fixed)
            if j in frozen:
                fixed[j] = frozen[j]
        for x in rows:
            roots = {}
            for j, f in compiled.items():
                roots[j] = apply(f, x, roots)
            ok = all(roots[j] == frozen[j] for j in test)
            assert ok == (transcript(x) == guess)
            if ok:
                assert values[x][out] == frozen[out]
        stats["replays"] += 1
        stats["nontrivial"] += count > 1
        stats["tail to private"] += any(p in Y for i in tail for p in heads[i])
        stats["tail to selected"] += any(p in U for i in tail for p in heads[i])
        stats["high"] += any(fan[i] > 2 for i in tail | U)
        stats["pays off"] += len(U) > len(Z)+1 and r > 1


def mixed():
    stats = Counter()
    for _ in range(340):
        n = R.randrange(3, 8)
        gates = {}
        oracle = {j: R.getrandbits(1 << j) for j in range(1, 6)}
        for i in range(n, 4*n):
            c = None if R.randrange(3) == 0 else R.randrange(16)
            k = R.randrange(1, 6) if c is None else 2
            gates[i] = (c, tuple(R.randrange(-2, i) for _ in range(k)))
        # Finish by combining all missing sources with a spine, some repeated.
        i = 4*n-1
        for j in range(n):
            gates[i+1] = (6, (i, j))
            i += 1
        mixed_trial(n, gates, oracle, stats)
    # Tail branch goes into the private path of a later selected source.
    mixed_trial(4, {4: (6, (0, 1)), 5: (6, (4, 2)), 6: (6, (4, 3)),
                    7: (None, (0, 1, 5, 6)), 8: (6, (5, 7)), 9: (6, (6, 8))},
                {4: 0x77e1}, stats)
    assert all(stats[k] for k in ("high", "pays off", "tail to selected", "tail to private", "bikes"))
    print("mixed", dict(sorted(stats.items())))


def tiny_avoid():
    # A toy four-bit description for a shared oracle, binary gates and a final flip.
    for oracle in vec(4):
        tables = []
        for h in vec(4):
            gates = {3: (None if h & 8 else 6, (h % 3, (h//3) % 3)), 4: (6, (3, -1-bit(h, 0)))}
            tables.append(pack(eval_net(3, gates, x, {2: oracle})[4] for x in range(5)))
        y = 0
        for j in range(5):
            prefix = y & ((1 << j)-1)
            if not any(all(z != t for t in tables) for z in vec(5) if z % (2 << j) == prefix):
                y |= 1 << j
        assert y not in tables
    print("nested search", 16)


def rank(rows):
    basis = {}
    for r in rows:
        while r:
            k = r.bit_length()
            if k not in basis:
                basis[k] = r
                break
            r ^= basis[k]
    return len(basis)


def combine(items, selector):
    result = 0
    for j, item in enumerate(items):
        if bit(selector, j):
            result ^= item
    return result


def factor_syndrome(packets, A, B, slack):
    past, gains = [], []
    for row in packets:
        gains.append(rank(past+row)-rank(past))
        past += row
    sizes = [min(B, g+slack) if g else 0 for g in gains]
    # For large ranks use a separate, untransformed library when g+slack >= B.
    for trial in range(1000):
        masks = [R.randrange(1 << B) for _ in range(B)]
        banks, live = [], []
        for row, t in zip(packets, sizes):
            bank = [1 << j for j in range(B)] if t == B else masks[:t]
            banks.append(bank)
            live += [combine(row, m) for m in bank]
        if rank(live) == rank(past):
            assert sum(sizes) <= rank(past)+slack*A
            return banks, live, trial
    raise AssertionError("mask library")


class Net:
    def __init__(self, d, q):
        self.d, self.q = d, q
        self.full = (1 << (1 << d))-1
        self.v = [0, self.full]+[(self.full//((1 << (1 << j))+1)) << (1 << j) for j in range(d)]
        self.gates = {}

    def gate(self, c, x, y):
        j = len(self.v)
        self.v.append(truth(c, self.v[x], self.v[y], self.full))
        self.gates[j] = (c, x, y)
        return j

    def xor(self, xs):
        out = None
        for x in xs:
            out = x if out is None else self.gate(6, out, x)
        return out if out is not None else 0

    def minterms(self, lo, hi):
        prev = [1]
        for j in reversed(range(lo, hi)):
            prev = [self.gate(c, x, j+2) for x in prev for c in (2, 8)]
        return prev

    def crossing(self, out):
        Q = 1 << self.q
        mask = (1 << Q)-1
        hits = defaultdict(list)
        for b in range(1 << (self.d-self.q)):
            seen, todo = set(), [out]
            while todo:
                j = todo.pop()
                if j in seen or j not in self.gates:
                    continue
                seen.add(j)
                val = (self.v[j] >> (b*Q)) & mask
                if val not in (0, mask):
                    hits[j].append(b)
                    todo.extend(self.gates[j][1:])
        cross = [j for j, uses in hits.items() if len(uses) > 1]
        return sum(self.gates[j][0].bit_count() % 2 for j in cross), len(cross)


def realize(d, q, low, banks, selectors):
    net = Net(d, q)
    high = net.minterms(low, d)
    blocks = net.minterms(q, d)
    private = [net.minterms(0, low) for _ in blocks]
    basis = [net.xor(net.gate(8, flags[j], b) for flags, b in zip(private, blocks))
             for j in vec(low)]
    masks = {}
    for bank in banks:
        for u in bank:
            if u not in masks:
                masks[u] = net.xor(x for j, x in enumerate(basis) if bit(u, j))
    outputs = []
    for h, bank, t in zip(high, banks, selectors):
        y = net.xor(masks[u] for j, u in enumerate(bank) if bit(t, j))
        outputs.append(net.gate(8, h, y))
    output = net.xor(outputs)
    w, cross = net.crossing(output)
    assert not w
    value = pack(bit(combine(bank, t), j) for bank, t in zip(banks, selectors) for j in vec(low))
    assert value == net.v[output]
    return value, cross, len(net.gates)


def syndrome_tests():
    count = shared = trials = 0
    for i in range(60):
        d, q, low = 4, 3, 2
        A, B, r = 4, 4, R.randrange(1, 7)
        packets = [[R.randrange(1 << R.randrange(1, r+1)) for j in range(B)] for a in range(A)]
        if i % 2:
            packets = [row if j else [0]*B for j, row in enumerate(packets)]
        rows = sum(packets, [])
        banks, live, trial = factor_syndrome(packets, A, B, 1)
        trials += trial
        right = {}
        for word in vec(len(live)):
            right.setdefault(combine(live, word), word)
        assert len(right) == 1 << rank(rows)
        for target, word in right.items():
            t = []
            for bank in banks:
                t.append(word % (1 << len(bank)))
                word >>= len(bank)
            value, c, _ = realize(d, q, low, banks, t)
            assert combine(rows, value) == target
            shared += c > 0
            count += 1
    # Nontrivial actual sizes and raw cut parameters for the same physical DAG test.
    actual = []
    for power in (False, True):
        N = 1024
        s, a, _, d = params(N, power)
        q = N.bit_length()-1
        A = 1 << (d-2)
        # A sparse syndrome. Build a smaller actual circuit with replicated low gates.
        net = Net(d, q)
        blocks = net.minterms(q, d)
        flags = [net.gate(8, net.gate(8, 2, 3), b) for b in blocks]
        wire = net.xor(flags)
        nonlinear, aff = net.crossing(wire)
        assert not nonlinear and aff > 0 and len(net.gates) <= s and A >= len(blocks)
        actual.append((N, s, d, len(blocks), len(net.gates), aff))
    print("syndromes", count, shared, trials, "actual", actual)


def rank_walk():
    # All 4 x 4 matrices, fixed order changes. Enumerate annihilating row tests.
    m = k = 4
    t, deficit = 2, 2
    test = [z for z in product(range(1, 16), repeat=t) if rank(z) == t]
    fam = []
    for _ in range(3):
        perm = list(range(16))
        R.shuffle(perm)
        fam.append((perm, R.randrange(1 << 16)))
    def transform(x, i):
        perm, flip = fam[i]
        w = pack(bit(x, p) for p in perm) ^ flip
        return [(w >> (j*k)) & 15 for j in range(m)]
    def witnesses(h):
        v = 1
        for j in range(t):
            v *= max(0, (1 << h)-(1 << j))
        return v
    for rows in product(vec(4), repeat=3):
        a = list(rows)+[rows[0] ^ rows[2]]
        assert witnesses(4-rank(a)) == sum(all(not combine(a, z) for z in zz) for zz in test)
    w = [sum(witnesses(m-rank(transform(x, i))) for i in range(len(fam))) for x in vec(16)]
    assert sum(w) == len(fam)*len(test)*(1 << (m*k-t*k))
    assert sum(w) < (1 << (m*k))*witnesses(deficit)
    x = 0
    for j in range(16):
        left = sum(w[x::2 << j])
        right = sum(w[x+(1 << j)::2 << j])
        if right < left:
            x |= 1 << j
    ranks = [rank(transform(x, i)) for i in range(len(fam))]
    assert min(ranks) >= 3 and not w[x]
    print("rank walk", len(test), sum(w), hex(x), ranks)


def budgets():
    bills = []
    for power in (False, True):
        s, a, b, d = params(1, power)
        assert (d, s) == ((5, 1) if power else (7, 5))
        assert d-1 > s  # parity, every block is a singleton here
        for N in (2, 3, 4, 8, 16, 32, 64, 128):
            s, a, b, d = params(N, power)
            cap = d+2+sum((16**j)*comb(2*j, j-1)*(j+d+2)**(j+1) for j in range(1, s+1))
            assert cap.bit_length() <= 1 << d
            if N == 16:
                bills.append((s, b, d, cap.bit_length()))
    ratios = []
    for exponent in (512, 1024, 2048, 4096):
        for power in (False, True):
            N = 1 << exponent
            s, a, b, d = params(N, power)
            B = 1 << lg(d**4)
            P = (1 << d)//N
            A = (1 << d)//B
            L = d-lg(d**16)
            c = 2*d
            t = s*(L-1)
            # Physical bound in the report, using two banks and balanced groups.
            bill = (2*A+2*P+d*2+P*(4*B+d)+2*B*B
                    +2*ceildiv(B, L)*L*(1 << L)+ceildiv(t+A*c, L)+3*A)
            assert bill < s
            ratios.append((d, (1000*t)//(s*d), (1000*bill)//s))
    print("static counts", bills, "synthesis", ratios)


def fold(z, m, modular):
    if z < m:
        return z
    return z % m if modular else 0


def needed(c):
    return tuple(j for j in (0, 1) if any(bit(c, z) != bit(c, z ^ (1 << j)) for z in vec(2)))


NEED = list(map(needed, range(16)))
assert Counter(map(len, NEED)) == {0: 2, 1: 4, 2: 10}


def folded_brute(d, a, length, mod):
    # Independent raw-string count, grouping the names of identical pointers.
    mask = (1 << length)-1
    initial = [0, mask]+cols(d, range(length))[::-1]
    full = Counter()
    size = Counter()
    active = Counter()
    D = 1 << a
    names = [list(map(lambda z: fold(z, d+2+i, mod), range(D))) for i in range(3)]
    assert d+4 <= D
    # Aggregate the pointer pairs, retaining exact raw multiplicities.
    pairs = [Counter(product(names[j], repeat=2)) for j in (0, 1)]
    weights = Counter(names[2])
    for (p, q), v in pairs[0].items():
        for c in range(16):
            wires = initial+[truth(c, initial[p], initial[q], mask)]
            n1 = int(all(wires[i] not in (0, mask) for i in (p, q)))
            for (r, t), w in pairs[1].items():
                n2 = int(all(wires[i] not in (0, mask) for i in (r, t)))
                for code in range(16):
                    out = truth(code, wires[r], wires[t], mask)
                    extra = int(any((r, t)[j] == d+2 for j in NEED[code]))
                    for slot, u in weights.items():
                        word = out if slot == d+3 else wires[slot]
                        mass = v*w*u
                        full[word] += mass
                        size[(word, int(slot >= d+2)+int(slot == d+3)*extra)] += mass
                        active[(word, n1+n2)] += mass
    assert sum(full.values()) == 1 << (5*a+8)
    return full, size, active


def fallback_hist(d, a, length, s, H):
    mask = (1 << length)-1
    orig = [0, mask]+cols(d, range(length))[::-1]
    D = 1 << a
    counts = {(tuple(sorted(orig)), 0): 1}
    for i in range(s):
        new = Counter()
        for (words, t), count in counts.items():
            W = Counter(words)
            W[0] += D-len(words)
            assert sum(W.values()) == D
            for x, u in W.items():
                for y, v in W.items():
                    j = t+int(x not in (0, mask) and y not in (0, mask))
                    if j > H:
                        continue
                    for c in range(16):
                        z = truth(c, x, y, mask)
                        key = tuple(sorted(words+(z,)))
                        assert len(set(key)) <= 2*d+2+2*j
                        new[(key, j)] += count*u*v
        counts = new
    ans = Counter()
    for (words, _), count in counts.items():
        W = Counter(words)
        W[0] += D-len(words)
        for x, u in W.items():
            ans[x] += count*u
    return ans


def mod_cone(d, a, length, s, H):
    D = 1 << a
    mask = (1 << length)-1
    fixed = [0, mask]+cols(d, range(length))[::-1]
    first = len(fixed)
    out = Counter()
    def go(root, todo, found, mult):
        if not todo:
            wires = dict(enumerate(fixed))
            for m, (c, p, q) in sorted(found.items()):
                wires[m] = truth(c, wires.get(p, 0), wires.get(q, 0), mask)
            out[wires[root]] += mult*(16*D*D)**(s-len(found))
            return
        if len(found) == H:
            return
        m = max(todo)
        for c, want in enumerate(NEED):
            choices = [Counter(z % m for z in range(D)) if j in want else {-1: D} for j in range(2)]
            for (p, u), (q, v) in product(*[k.items() for k in choices]):
                nxt = (todo-{m}) | {i for i in (p, q) if i >= first}
                go(root, nxt, {**found, m: (c, p, q)}, mult*u*v)
    for r, weight in Counter(z % (first+s) for z in range(D)).items():
        go(r, {r} if r >= first else set(), {}, weight)
    return out


def tails():
    # Discrete slot counts in the thinned modular lower bound.
    checks = 0
    for D in (16, 32, 64):
        for m in range(1, D+1):
            w = Counter(z % m for z in range(D))
            assert all(m*sum(w[j] for j in range(i)) >= i*D for i in range(1, m+1))
            alpha = F((D//m)*m, D)
            children = Counter()
            for c in range(16):
                n = len(NEED[c])
                for k in range(n+1):
                    children[k] += F(comb(n, k), 16)*alpha**k*(1-alpha)**(n-k)
            assert sum(children.values()) == 1
            mu = sum(k*t for k, t in children.items())
            assert mu == F(3, 2)*alpha
            p = F(1, m+1)
            for u in range(1, 10):
                avg, sec = 0, 0
                for b in range(u+1):
                    prob = comb(u, b)*p**b*(1-p)**(u-b)
                    for j, wgt in children.items():
                        v = u-b+j*int(b > 0)
                        avg += prob*wgt*v
                        sec += prob*wgt*v*v
                assert u*(1+(mu-1)*p)-F(3, 4)*u*u*p*p <= avg <= u*(1+p/2)
                assert sec <= u*u*(1+p+p*p)+u*p
                checks += 1
    # Generating function inequality, with a rational step rounded upwards.
    for h in range(2, 12):
        D = 32
        z = 1+F(isqrt((10**8*h)//D), 10000*1024)
        y = F(0)
        vals = [F(1)]*h
        for m in range(h, D):
            mean = sum(vals[j % m] for j in range(D))/D
            assert mean <= 1+y
            poly = lambda x: z*(2+4*x+10*x*x)/16
            current = poly(mean)
            # Valuation at the increasing uniform comparison, rounded as an upper bound.
            bound = poly(1+y)
            assert current <= bound and bound >= vals[-1]
            vals.append(F(ceildiv(bound.numerator*10**15, bound.denominator), 10**15))
            y = sum(vals)/len(vals)-1
            assert y*y <= 100*(z-1)**2*F(m+1, h)
    # Rising factorial inequality used for the fallback count.
    for D in (8, 16, 32):
        for x in range(1, D+1):
            for j in range(1, 8):
                base = comb(x+j-1, j)
                prob = min(1, F(2*x, D))
                assert base+prob*(comb(x+j, j)-base) <= base*(1+F(2*j, D))
    print("tail transitions", checks)


def folding():
    cases = 0
    for d in (1, 2):
        for length in range(1, (1 << d)+1):
            for mod in (False, True):
                full, size, active = folded_brute(d, 3, length, mod)
                for H in range(3):
                    if mod:
                        got = mod_cone(d, 3, length, 2, H)
                        expected = size
                    else:
                        got = fallback_hist(d, 3, length, 2, H)
                        expected = active
                    for p in vec(length):
                        assert got[p] == sum(expected[p, i] for i in range(H+1))
                        assert 0 <= full[p]-got[p] <= (1 << 23)-sum(got.values())
                        cases += 1
                    if H == 1 and length == 4:
                        print("fold", mod, "all zero", full[0], got[0], "discarded", (1 << 23)-sum(got.values()))
    for h in range(1, 8):
        # A chain using every predecessor as first pin and a free earlier second pin.
        histories = set(product(*(range(i+1) for i in range(h))))
        assert len(histories) == factorial(h)
    for m in range(2, 8):
        # The two common banks use disjoint row sets. Sorted histograms recover the permutation.
        h = lg(m+1)
        states = {tuple(sorted(x+(y << h) for x, y in enumerate(perm, 1)))
                  for perm in permutations(range(1, m+1))}
        assert len(states) == factorial(m)
    print("prefix counts checked", cases)


def placement():
    # The ordered pins and unique reachable root recover all layer permutations.
    layers = [[(0, 2), (1, 3), (2, 3)], [(4, 5), (4, 6)], [(7, 8)]]
    labels = [list(range(4, 7)), list(range(7, 9)), [9]]
    tables = set()
    for assignment in product(*(permutations(k) for k in labels)):
        rename = dict(zip(sum(labels, []), sum(assignment, ())))
        g = {}
        for ids, layer in zip(labels, layers):
            for i, (p, q) in zip(ids, layer):
                g[rename[i]] = (rename.get(p, p), rename.get(q, q))
                assert max(g[rename[i]]) < rename[i]
        tables.add(tuple(sorted(g.items())))
    assert len(tables) == factorial(3)*factorial(2)
    print("placements", len(tables))


def cycle_and_split():
    # B heads form a single cycle. Consecutive T vertices pass a twice-read value.
    cases = 0
    for n in range(4, 9):
        gates = {}
        def gate(x, y):
            i = n+len(gates)
            gates[i] = (14, (x, y))
            return i
        last = gate(0, 1)
        for i in range(1, n):
            last = gate(gate(i, (i+1) % n), gate(last, last))
        assert len(gates) == 3*n-2
        assert all(eval_net(n, gates, x, {})[last] == int(x != 0) for x in vec(n))
        e = [(i, (i+1) % n) for i in range(n)]
        assert excess(e) == 0 and not bike(dict(enumerate(e)))
        for r in range(2, n+1):
            after = [tuple(min(x, n-r) for x in edge) for edge in e]
            assert excess(after) == r-1
            assert bike(dict(enumerate(after)))
        stats = Counter()
        mixed_trial(n, gates, {}, stats)
        assert stats["nontrivial"] and stats["bikes"]
        cases += stats["replays"]
    # Small exact conditional expectations for overlapping cells.
    points = list(range(32))
    cells = [frozenset(x for x in points if ((mask & x).bit_count() % 2 == b))
             for mask in range(1, 32) for b in (0, 1)]
    def score(bits):
        return sum(F(1, 1 << sum(x >= len(bits) for x in c))
                   for c in cells for b in (0, 1) if all(bits[x] == b for x in c if x < len(bits)))
    bits = []
    assert score(bits) < 1
    for _ in points:
        a, b = score(bits+[0]), score(bits+[1])
        assert a+b == 2*score(bits)
        bits.append(int(b < a))
    assert score(bits) == 0
    print("cycle replay", cases, "cells", len(cells), hex(pack(bits)))


def bias_and_replication():
    # Toy dual distance four from degree-one evaluations on three bits.
    masks = [255]+cols(3, vec(3))
    space = [combine(masks, c) for c in vec(4)]
    mass = Counter()
    for x in space:
        for y in vec(8):
            mass[x ^ y] += 3**(8-y.bit_count())
    total = sum(mass.values())
    assert total == 16*4**8
    signs = []
    for z in vec(8):
        num = sum(w*(-1)**((x & z).bit_count()) for x, w in mass.items())
        predicted = 0 if any((z & t).bit_count() % 2 for t in masks) else F(1, 1 << z.bit_count())
        signs.append(predicted)
        assert F(num, total) == predicted
    assert max(signs[1:]) == F(1, 16)
    # All independent sign pairs and their four possible right sides.
    tests = 0
    for a, b in combinations(range(1, 32), 2):
        answers = Counter()
        for x, w in mass.items():
            answers[((a & x).bit_count() % 2, (b & x).bit_count() % 2)] += w
        for p, q in product((1, -1), repeat=2):
            prob = (1+p*signs[a]+q*signs[b]+p*q*signs[a ^ b])/F(4)
            assert prob <= F(1, 4)+F(1, 16)
            assert prob*total == answers[(int(p < 0), int(q < 0))]
            tests += 1
    count = 0
    for _ in range(160):
        d, q = 5, 3
        raw, routed = Net(d, q), Net(d, q)
        flags = routed.minterms(q, d)
        ids = list(range(d+2))
        extra = len(routed.gates)
        for _ in range(22):
            c = R.randrange(16)
            l, r = R.randrange(len(ids)), R.randrange(len(ids))
            node = raw.gate(c, l, r)
            assert node == len(ids)
            if c.bit_count() % 2:
                z = routed.xor(routed.gate(8, routed.gate(c, ids[l], ids[r]), f) for f in flags)
                extra += 3*len(flags)-2
            else:
                z = routed.gate(c, ids[l], ids[r])
            assert raw.v[node] == routed.v[z]
            ids.append(z)
        assert len(routed.gates) == len(raw.gates)+extra
        assert routed.crossing(ids[-1])[0] == 0
        count += int(bool(raw.crossing(node)[0]))
    assert count
    print("biased sign systems", tests, "replications", 160, "original crossings", count)


def support_and_route():
    # Independent ordinary truth-table reachability versus both truncated supports.
    widths = []
    for l in (5, 8):
        full = (1 << l)-1
        roots = [0, full]+cols(3, range(l))[::-1]
        def next_columns(v):
            return {truth(c, p, q, full) for c, p, q in product(vec(4), v, v)}
        one = next_columns(roots)
        two = set().union(*(next_columns(roots+[x]) for x in one))
        for H, reachable in ((1, one), (2, two)):
            assert set(fallback_hist(3, 3, l, 2, H)) == reachable
            assert set(mod_cone(3, 3, l, 2, H)) == reachable
            widths.append(len(reachable))
    # Legal fields only. Projection records read low pointer bits, then a verifier gate.
    for c in vec(4):
        for mod in (False, True):
            hits = 0
            for x in vec(2):
                v = [0, 1, 0, 0]
                for j in range(2):
                    v.append(bit(10, v[fold(bit(x, j), len(v), mod)]))
                v.append(bit(c, v[4]+2*v[5]))
                hits += v[fold(6, len(v), mod)]
            assert hits == c.bit_count()
    print("support", widths, "restricted routes", 32)


def small_quantifiers():
    # Tower multiplication. The trace-one element follows the construction in Theorem 8.
    def mul(x, y, w):
        if w == 1:
            return x & y
        h = w//2
        a, b = x % (1 << h), x >> h
        c, d = y % (1 << h), y >> h
        bd = mul(b, d, h)
        return ((mul(a, d, h) ^ mul(b, c, h) ^ bd) << h) ^ mul(a, c, h) ^ mul(bd, 1 << (h-1), h)
    for w in (1, 2, 4, 8):
        assert all(mul(x, x, w) ^ x != (1 << (w-1)) for x in vec(w))
    # Compute the 4-bit shift distribution by the rank of the linear map in v.
    k, w = 4, 8
    shifts = Counter()
    for u in vec(w):
        powers = [1]
        for j in range(1, k):
            powers.append(mul(powers[-1], u, w))
        rows = [pack(mul(1 << j, x, w) & 1 for x in powers) for j in range(w)]
        for v in vec(w):
            shifts[combine(rows, v)] += 1
    assert sum(shifts.values()) == 1 << (2*w)
    bias = max(abs(sum(amt*(-1)**((a & z).bit_count()) for z, amt in shifts.items()))
               for a in range(1, 1 << k))
    assert bias <= (k-1)*(1 << w)
    for uncovered in combinations(vec(4), 2):
        expected = sum(amt*sum((x ^ z) in uncovered for x in uncovered) for z, amt in shifts.items())
        assert F(expected, 16*sum(shifts.values())) <= F(1, 32)
        assert any(not any(x ^ z in uncovered for x in uncovered) for z in shifts)
    def toeplitz(b, t, key):
        return [pack(bit(key, i-j+b-1) for i in range(t)) for j in range(b)]
    # Exact uniformity of difference images for every nonzero four-bit vector.
    for t in range(1, 5):
        maps = [toeplitz(4, t, key) for key in vec(4+t-1)]
        for x in range(1, 16):
            assert Counter(combine(g, x) for g in maps) == Counter({y: 8 for y in vec(t)})
    # Exact test on all satisfying sets over three bits, using translation invariance.
    def accept(S, t):
        if t == 0:
            return bool(S)
        for key in vec(3+t-1):
            g = toeplitz(3, t, key)
            image = {combine(g, x) for x in S}
            if t < 3 and len(image) == 1 << t:
                return True
            if t == 3 and any(len(image | {x ^ z for x in image}) == 8 for z in {u % 8 for u in shifts}):
                return True
        return False
    for mask in vec(8):
        S = {x for x in vec(3) if bit(mask, x)}
        scores = [16 << t for t in range(4) if accept(S, t)]
        assert len(S) <= max(scores, default=0) <= 64*len(S)
    print("quantified tests", 256, "bias", F(bias, sum(shifts.values())))


def main():
    print("guarded", os.nice(0), len(os.sched_getaffinity(0)), resource.getrlimit(resource.RLIMIT_AS)[0])
    graph_checks()
    mixed()
    tiny_avoid()
    budgets()
    syndrome_tests()
    rank_walk()
    tails()
    folding()
    placement()
    cycle_and_split()
    bias_and_replication()
    support_and_route()
    small_quantifiers()
    print("Seam 26C checks passed")


if __name__ == "__main__":
    main()
