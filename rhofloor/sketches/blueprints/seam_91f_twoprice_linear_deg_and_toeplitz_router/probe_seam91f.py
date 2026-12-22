"""Finite checks for delayed restrictions and coupled routing."""
from itertools import product, combinations
from functools import lru_cache


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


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


def parity(x):
    return x.bit_count() & 1


def join(a, b, op):
    x, y = a
    z, w = b
    if op == 'X':
        return min(x+z, y+w), min(x+w, y+z)
    if op == 'A':
        return min(x, z), y+w
    if op == 'O':
        return x+z, min(y, w)
    raise RuntimeError('gate')


@lru_cache(None)
def profiles(n):
    if n == 1:
        return {((1, 1), ())}
    out = set()
    for k in range(1, n):
        for (a, u), (b, v), op in product(profiles(k), profiles(n-k), 'XAO'):
            c = join(a, b, op)
            fee = min(c) if op != 'X' else 0
            require(sum(c)+fee <= sum(a)+sum(b), 'local debt')
            if op != 'X':
                require(c[0]*c[1] <= a[0]*a[1]+b[0]*b[1], 'pair bound')
            levels = tuple((u[i] if i < len(u) else 0)+(v[i] if i < len(v) else 0)
                           for i in range(max(len(u), len(v))))
            if fee:
                levels = (fee,)+levels
            require(sum(levels)+sum(c) <= 2*n, 'layer charge')
            out.add((c, levels))
    return out


def degree(truth):
    a = list(truth)
    j = 1
    while j < len(a):
        for i in range(len(a)):
            if i & j:
                a[i] ^= a[i ^ j]
        j *= 2
    return max([0]+[i.bit_count() for i, v in enumerate(a) if v])


def segment_check():
    # Two dependent terminals, one product fork and three unary paths.
    truth = []
    for bits in range(256):
        x = [(bits >> i) & 1 for i in range(8)]
        u = parity(bits & 85)
        v = parity(bits & 170)
        left = lambda t: (t ^ x[0]) & (x[1] ^ x[2])
        right = lambda t: (t & x[3]) ^ x[4]
        top = lambda t: ((t ^ x[5]) & x[6]) ^ x[7]

        def replay(f, t):
            return f(0) ^ ((f(0) ^ f(1)) & t)
        z = replay(left, u) & replay(right, v)
        require(replay(top, z) == top(left(u) & right(v)), 'endpoint replay')
        truth.append(top(left(u) & right(v)))
    require((sum(truth), degree(truth)) == (120, 5), 'segment degree')
    return degree(truth)


def nand_costs():
    a = (1, 1)
    for h in range(1, 25):
        a = join(a, a, 'A' if h & 1 else 'O')
        require(min(a) == 1 << (h//2), 'alternating optimum')
        require(a[0]*a[1] == 1 << h, 'alternating product')
    # All affine cosets in dimension four, represented by point masks.
    spaces = {1}
    for x in range(1, 16):
        for mask in tuple(spaces):
            spaces.add(mask | sum(1 << (i ^ x) for i in range(16) if mask >> i & 1))
    ones = sum(1 << i for i in range(16) if i & 3 == 3 or i & 12 == 12)
    best = [0, 0]
    for mask in spaces:
        for x in range(16):
            flat = sum(1 << (i ^ x) for i in range(16) if mask >> i & 1)
            for t, target in enumerate((65535 ^ ones, ones)):
                if flat & target == flat:
                    best[t] = max(best[t], flat.bit_count())
    require((len(spaces), best) == (67, [4, 4]), 'affine optimum')
    return best


def bursts():
    out = []
    for q in (16, 17, 32, 64):
        s = q*q
        path = s
        for i in range(q*q):
            pad = (s+q-1)//q if i % q == 0 else 0
            path += pad
            if i == q*q-q:
                operand = s+pad
            s = 2*(s+pad)+1
        require(path << (q-1) <= s, 'zero path')
        require((operand+1) << q <= s+1, 'last burst')
        require(((operand+1)**2 << q) << (q-2) <= s*s, 'signed')
        out.append(s.bit_length())
    # Exhaust every setting off a fixed zero path for a small two-level tree.
    for x in range(1 << 13):
        v = x << 3
        bit = lambda i: v >> i & 1
        pair = lambda i: bit(i) & bit(i+1)
        require((bit(0) & bit(1)) ^ (bit(2) & bit(3)) == 0, 'fixed operand')
        require(((pair(0) ^ pair(2)) & (pair(4) ^ pair(6))) *
                ((pair(8) ^ pair(10)) & (pair(12) ^ pair(14))) == 0, 'path')
    return out


def guards():
    counts = []
    for n in range(1, 7):
        # Both choices of the common bit, all pairs of private settings.
        hits = 0
        for b in range(2):
            for x in range(1 << (2*n)):
                values = []
                for side in range(2):
                    t = b ^ side
                    running = 1
                    for i in range(n):
                        u = x >> (i+side*n) & 1
                        running &= u | (u ^ t)
                    values.append(running)
                require(values[1 ^ b] == 1, 'passing half')
                hits += values[0] ^ values[1]
        require(hits == 2*((1 << n)-1)*(1 << n), 'private bits')
        counts.append(hits)
    return counts


def vc():
    ans = [0]*5
    queries = range(4)
    for family in range(1, 65536):
        words = [x for x in range(16) if family >> x & 1]
        shattered = sum(1 for mask in range(16)
                        if len({x & mask for x in words}) == 1 << mask.bit_count())
        require(shattered >= len(words), 'shattered count')
        if family & (family-1) == 0:
            ans[0] += 1
        else:
            for d in reversed(queries):
                if any(len({x & mask for x in words}) == 1 << (d+1)
                       for mask in range(16) if mask.bit_count() == d+1):
                    ans[d+1] += 1
                    require(len(words) <= (1, 5, 11, 15, 16)[d+1], 'Sauer')
                    break
    require(ans == [16,1928,47596,15994,1], 'VC census')
    return ans


def sieve():
    # Three colors, two columns. A starts as e1,e2 except at the diagonal,
    # where e3 replaces e1 or e2. One full prefix and two isolated rows.
    rows = list(range(5))+[6, 12]
    def a(x, y):
        if x == y:
            return (4, 2) if x < 5 else (1, 4)
        return 1, 2
    def color(x, y):
        return 1 if x//5 != y//5 else (2 if x != y else 4)
    for x, y in product(rows, range(25)):
        require(color(x, y) in a(x, y), 'span')
    seen = []
    for i in range(2):
        alive = []
        for prefix in sorted({x//(5**(2-i)) for x in rows}):
            width = 5**(2-i)
            xx = [x for x in rows if x//width == prefix]
            yy = range(width*prefix, width*(prefix+1))
            removed = set()
            for index in combinations(range(3+i), 3):
                matrix = []
                for x in xx:
                    word = 0
                    for j, y in enumerate(yy):
                        columns = a(x, y)+(1, 2)[:i+1]
                        if rank(columns[k] for k in index) == 3:
                            require(x//(width//5) == y//(width//5), 'off-block')
                            word |= 1 << j
                    matrix.append(word)
                touched = {x//(width//5) for x, w in zip(xx, matrix) if w}
                require(len(touched) <= rank(matrix), 'block rank')
                removed.update(touched)
            alive.extend(x for x in xx if x//(width//5) not in removed)
        rows = alive
        seen.append(len(rows))
    require(seen == [2, 0], 'prefix sieve')
    return seen


def toeplitz(seed, rows, width):
    return [(seed >> j) & ((1 << width)-1) for j in range(rows)]


def seeds():
    for w, r in ((4, 2), (5, 3), (8, 2)):
        for u in range(1, 1 << r):
            counts = [0]*(1 << w)
            for s in range(1 << (w+r-1)):
                x = 0
                for j, a in enumerate(toeplitz(s, r, w)):
                    if u >> j & 1:
                        x ^= a
                counts[x] += 1
            require(set(counts) == {1 << (r-1)}, 'uniform combination')
    good = []
    for s in range(512):
        a = toeplitz(s, 2, 8)
        if rank(x & 15 for x in a) == rank(x >> 4 for x in a) == 2:
            good.append(s)
    require((0 in good, len(good)) == (False, 392), 'joint seed')
    return len(good)


def subspaces(n, left, basis=(), pivots=0):
    i = len(basis)+2-left
    if i == n:
        yield basis
        return
    if left:
        yield from subspaces(n, left-1, basis, pivots)
    for tail in range(1 << i):
        if not pivots & tail:
            yield from subspaces(n, left, basis+((1 << i) | tail,), pivots | (1 << i))


def routes():
    # Two chunks of four bits. Test every dimension >=6 space with both
    # chunks contributing at least two pivots. Same seed on both chunks.
    spaces = subspaces(8, 2)
    hist = {}
    for v in spaces:
        tally = 0
        for s in range(32):
            forms = toeplitz(s, 2, 4)
            cols = forms+[x << 4 for x in forms]
            images = [sum(parity(x & y) << i for i, y in enumerate(cols)) for x in v]
            tally += rank(images) == 4
        require(tally > 0, 'all subspaces')
        hist[tally] = hist.get(tally, 0)+1
    require((sum(hist.values()), min(hist)) == (11051, 12), 'space census')
    return sorted(hist.items())


def lookup():
    cases = 0
    for t, s, order in product(range(256), range(32), ((0, 1), (1, 0))):
        forms = toeplitz(s, 2, 4)
        output = [parity((t >> (4*j)) & row) for j in order for row in forms]
        for c in range(4):
            mask = forms[c % 2] << (4*order[c//2])
            got = sum(((mask >> i) & 1)*((t >> i) & 1) for i in range(8)) & 1
            require(got == output[c], 'position routing')
            cases += 1
    return cases


def data_checks():
    witness = dict(gate=(3, 6), replay=(1, 0, 1, 0), burst=(16, 20, 2),
                   flat=(4, 4), layer=(7, 2, 5), vc=(1, 5), block=(2, 3),
                   seed=5, comparison=(1, 3, 6), group=(9, 8, 2), pin=(1, 0, 1))
    obligations = {
        'gate': lambda w: w['gate'] == join((3, 4), (5, 2), 'A'),
        'replay': lambda w: (lambda a,b,t,y: y == a ^ ((a ^ b) & t))(*w['replay']),
        'burst': lambda w: (lambda q,s,p: (p-1)*q < s <= p*q)(*w['burst']),
        'flat': lambda w: list(w['flat']) == [4, 4],
        'layer': lambda w: (lambda n,c,t: c+t <= n)(*w['layer']),
        'vc': lambda w: (lambda d,m: m <= (1,5,11,15,16)[d])(*w['vc']),
        'block': lambda w: (lambda b,r: b <= r)(*w['block']),
        'seed': lambda w: rank(toeplitz(w['seed'], 2, 4)) == 2,
        'comparison': lambda w: rank(w['comparison']) == 3,
        'group': lambda w: (lambda p,k,t: p-k+1 == t)(*w['group']),
        'pin': lambda w: (lambda a,b,c: a ^ b == c)(*w['pin']),
    }
    broken = dict(gate=(4,6), replay=(1,0,1,1), burst=(16,20,1), flat=(8,4),
                  layer=(7,3,5), vc=(1,6), block=(4,3), seed=0,
                  comparison=(1,3,2), group=(9,8,1), pin=(0,0,1))
    return witness, obligations, {k: (k, dict(witness, **{k:v})) for k,v in broken.items()}


def main():
    witness, obligations, damaged = data_checks()
    for k, check in obligations.items():
        require(check(witness), k)
        item = damaged[k][1]
        require(not check(item), k)
        original, change = witness[k], item[k]
        if isinstance(original, tuple):
            require(sum(a != b for a,b in zip(original, change)) == 1, 'one field')
        require([j for j,f in obligations.items() if not f(item)] == [k], 'target')
    census = [len(profiles(n)) for n in range(1, 9)]
    require(census == [1,3,8,29,71,205,495,1270], 'profile census')
    print('profiles', census)
    print('paths', segment_check(), nand_costs(), bursts(), guards())
    print('signatures', vc(), sieve())
    print('coupling', seeds(), routes(), lookup())


if __name__ == '__main__':
    main()
