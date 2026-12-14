"""Independent finite checks for Track 65. Requires only the Python standard library."""

import ast
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import permutations, product
from pathlib import Path
from random import Random


def source_check():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    functions = {node.name for node in tree.body if isinstance(node, ast.FunctionDef)}
    called = {node.func.id for node in ast.walk(tree)
              if isinstance(node, ast.Call) and isinstance(node.func, ast.Name)}
    assert not functions - called, functions - called
    assert __debug__
    return len(functions)


def binary_rank(rows):
    basis = {}
    for row in rows:
        while row:
            key = row.bit_length()
            if key not in basis:
                basis[key] = row
                break
            row ^= basis[key]
    return len(basis)


def multiply(a, b, polynomial):
    c = 0
    while b:
        if b & 1:
            c ^= a
        b >>= 1
        a <<= 1
        if a.bit_length() == polynomial.bit_length():
            a ^= polynomial
    return c


def odd_permutation(values):
    assert sorted(values) == list(range(len(values)))
    return sum(v > w for j, v in enumerate(values) for w in values[j+1:]) % 2 == 1


def circuit():
    # Each tuple is target followed by the wires whose product is XORed into it.
    forward = []
    operands = [((0, 1), (2,)), ((1, 8), (3,)), ((0, 3), (0, 8)),
                ((0,), (2, 8, 9, 10)), ((0, 2), (0, 8, 9, 11))]
    for i, pair in enumerate(operands):
        for j, coeffs in enumerate(pair):
            forward.extend((13 + j, k) for k in coeffs)
        forward.append((8 + i, 13, 14))
        for j, coeffs in enumerate(pair):
            forward.extend((13 + j, k) for k in reversed(coeffs))
    sums = [(2, 9), (0, 2, 3, 10, 12), (0, 9, 10, 11), (1, 11)]
    copy = [(4 + i, k) for i, coeffs in enumerate(sums) for k in coeffs]
    swap = [g for i in range(4) for g in ((i, i+4), (i+4, i), (i, i+4))]
    half = forward + copy + forward[::-1]
    return forward + copy, half + swap + half


def execute(gates):
    # Truth vectors over all sixteen inputs in parallel.
    wires = [sum(((x >> i) & 1) << x for x in range(16)) for i in range(4)] + [0] * 11
    states = [wires.copy()]
    products = []
    for target, *controls in gates:
        assert target not in controls and len(set(controls)) == len(controls)
        value = wires[controls[0]]
        if len(controls) == 2:
            value &= wires[controls[1]]
            products.append(value)
        wires[target] ^= value
        if len(controls) == 2:
            states.append(wires.copy())
    return wires, states, products


def decode(wires):
    return [sum(((v >> x) & 1) << i for i, v in enumerate(wires)) for x in range(16)]


def check_fields():
    basis = (2, 12, 3, 10)
    coordinates = []
    for x in range(16):
        y = 0
        for i, v in enumerate(basis):
            if (x >> i) & 1:
                y ^= v
        coordinates.append(y)
    assert len(set(coordinates)) == 16
    inverse = [0] + [next(j for j, y in enumerate(coordinates)
                          if multiply(x, y, 0b10011) == 1) for x in coordinates[1:]]
    assert odd_permutation(inverse)
    dirty, clean = circuit()
    w, _, g = execute(dirty)
    assert len(g) == 5 and decode(w[4:8]) == inverse and any(w[8:])
    out, states, products = execute(clean)
    assert decode(out[:4]) == inverse and not any(out[4:]) and len(products) == 20
    bad = dirty.copy()
    bad.remove((4, 9))
    assert decode(execute(bad)[0][4:8]) != inverse
    first, last = [65535] + states[0][:4], [65535] + out[:4]
    dim = binary_rank(first + products)
    assert dim == 11 and binary_rank(last + products) == dim
    for i, state in enumerate(states):
        u, v, s = first + products[:i], last + products[i:], [65535] + state
        assert binary_rank(u + s) == binary_rank(u)
        assert binary_rank(v + s) == binary_rank(v)
        assert binary_rank(s) <= binary_rank(u) + binary_rank(v) - dim <= 5 + 20 - 5
    # The degree-three face coefficient matrix for this inverse has full rank.
    faces = []
    for bit in range(4):
        total = 0
        for x, y in enumerate(inverse):
            if not (x >> bit) & 1:
                total ^= y
        faces.append(total)
    assert binary_rank(faces) == 4
    for n in range(3, 13):
        assert odd_permutation([x ^ ((x >> 1) & (x >> 2) & 1) for x in range(1 << n)]) == (n == 3)
        order = (1 << n) - 1
        assert odd_permutation([(-i) % order for i in range(order)])
        if n % 2:
            assert odd_permutation([(3 * i) % order for i in range(order)])
    print("GF16: inverse, full cubic rank, dirty 5, clean 20, span 11, all 21 cuts OK")
    print("Parity: Toffoli threshold, inverse and odd-degree cube for 3..12 OK")


def mix(x, y, mask):
    return (x & mask) | (y & ~mask)


def protocol(x, mask, ops):
    r = [((x >> i) & 1) * 3 for i in range(5)]
    transcript = []
    for t, a, b in ops:
        p, q = r[a] & 1, r[b] >> 1
        left, right = ((mask >> a) ^ (mask >> t)) & 1, ((mask >> b) ^ (mask >> t)) & 1
        if left or right:
            transcript.append((p if left else 1) & (q if right else 1))
        r[t] = ((r[t] & 1) << 1) | ((r[t] >> 1) ^ (p & q) ^ (r[t] & 1))
    return sum((v & 1) << i for i, v in enumerate(r)), tuple(transcript)


def check_protocol():
    ops = [(3, 1, 2), (4, 3, 4), (0, 4, 1), (2, 0, 3), (1, 1, 1), (3, 0, 0)]
    for mask in range(32):
        data = [protocol(x, mask, ops) for x in range(32)]
        leaves = defaultdict(set)
        for x, (_, word) in enumerate(data):
            leaves[word].add(x)
        lengths = {len(word) for word in leaves}
        assert len(lengths) == 1
        maxima = [max(Counter((x & side, y & side) for x, (y, _) in enumerate(data)).values())
                  for side in (mask, 31 ^ mask)]
        bound = maxima[0] * maxima[1]
        for cell in leaves.values():
            assert len(cell) <= bound
            for x, y in product(cell, repeat=2):
                z = mix(x, y, mask)
                assert z in cell and data[z][0] == mix(data[x][0], data[y][0], mask)
        assert 32 <= (1 << lengths.pop()) * bound
    for d, side in [(1, 5), (2, 4), (3, 3)]:
        vertices = list(product(range(side), repeat=d))
        slices = [{v for v in vertices if v[i] < k} for i in range(d) for k in range(1, side)]
        edges = [(u, v) for u in vertices for v in vertices
                 if sum(abs(x-y) for x, y in zip(u, v)) == 1 and u < v]
        assert all(sum((u in cut) != (v in cut) for cut in slices) == 1 for u, v in edges)
        total = sum(tuple(side-1-x for x in v) not in cut for cut in slices for v in cut)
        assert total == d * side**(d-1) * (side**2 // 4)
        assert (side**d)*side*d <= 8*total
    print("Communication: 32 cuts x 32 inputs, transcript closure, all fibers and 3 grids OK")


def reduced(word):
    stack = []
    for letter in word:
        if stack and stack[-1] == -letter:
            stack.pop()
        else:
            stack.append(letter)
    return tuple(stack)


def inv(word):
    return tuple(-x for x in reversed(word))


def conjugate(word, body):
    return word + body + inv(word)


def tag(j, length):
    middle = ()
    for _ in range(length):
        middle += (1,) * (1 + j % 2) + (2,)
        j //= 2
    return (2, 2) + middle + (1, 1, 1)


def brooks(word, markers):
    counts = Counter()
    for target in markers:
        for key, weight in [(target, 1), (inv(target), -1)]:
            for i in range(len(word) - len(key) + 1):
                if word[i:i+len(key)] == key:
                    counts[target] += weight
    return counts


def walk(word, start=((), ())):
    # Compute twice the rational skew coordinates, independently, one letter at a time.
    first, second = start
    linear, skew, chain = Counter(), Counter(), Counter()
    for letter in word:
        positive = letter > 0
        a = abs(letter)
        weight = 1 if positive else -1
        if not positive:
            if a < 3:
                first = reduced(first + (letter,))
            else:
                second = reduced(second + (letter,))
        key = first, second, a
        chain[key] += weight
        if a < 3 and second:
            for idx, coeff in linear.items():
                skew[idx, key] += coeff * weight
                skew[key, idx] -= coeff * weight
            linear[key] += weight
        if positive:
            if a < 3:
                first = reduced(first + (letter,))
            else:
                second = reduced(second + (letter,))
    return ((first, second), *({k: v for k, v in z.items() if v}
                               for z in (linear, skew, chain)))


def check_words():
    rng = Random(6501)
    markers = [tag(i, 3) for i in range(8)]
    peak = 0
    for _ in range(1200):
        left, right = rng.choices(markers, k=2)
        i, j = rng.randrange(1, len(left)), rng.randrange(1, len(right))
        cancel = tuple(rng.choices((1, -1, 2, -2), k=6))
        u = reduced(left[:i] + cancel)
        v = reduced(inv(cancel) + left[i:] + right[:j])
        a, b, c = [brooks(w, markers) for w in (u, v, reduced(u + v))]
        defect = sum(abs(c[t] - a[t] - b[t]) for t in markers)
        peak = max(peak, defect)
        assert defect <= 2
    assert peak > 0
    x, y = (1, 3, -1, -3), (2, 4, -2, -4)
    comm = conjugate(x, y) + inv(y)
    for n in range(2, 9):
        tags = [tag(i, (n-1).bit_length()) for i in range(n)]
        places = [t * (2*n-3) for t in tags]
        target, fill = (), ()
        for w, t in zip(places, tags):
            assert brooks(w, tags) == Counter({t: 2*n-3})
            target += conjugate(w, comm)
            fill += conjugate(w+x, y) + conjugate(w, inv(y))
        assert reduced(fill) == reduced(target)
        pos, linear, skew, chain = walk(target)
        assert pos == ((), ()) and not linear and not chain
        expected = {}
        for w in places:
            a, b = (w, (3,), 1), (w, (4,), 2)
            expected[a, b], expected[b, a] = 2, -2
        assert skew == expected
        assert walk(target[:-1])[3]
    for _ in range(30):
        z = tuple(rng.choices((1, 2, 3, 4, -1, -2, -3, -4), k=28))
        start = ((1, -2), (4,))
        assert walk(z + inv(z), start) == (start, {}, {}, {})
        twist = conjugate(z, x)
        position = walk(z)[0][0]
        v, w = walk(conjugate(twist, twist + y))[1:3]
        active = {a[0] for a in v} | {a[0] for a, b in w if a[0] == b[0]}
        assert active <= {position, ()}
    for m in range(1, 65):
        forward = list(range(1, m + 1)) + [0]
        locked = list(range(1, m)) + [0, m]
        assert sorted(locked) == sorted(forward)
        a = b = 0
        for j in range(1, m+1):
            a, b = forward[a], locked[b]
            assert (a == b) == (j < m)
    print("Words: 1200 seams, n=2..8 skew and chains, 30 twists, 64 sector locks OK")


def leading(rows, diagonal, size):
    # Determinant by the permutation expansion, without elimination.
    return sum(all(((rows[i] ^ (diagonal & (1 << i))) >> j) & 1
                   for i, j in enumerate(perm)) for perm in permutations(range(size))) % 2


def greedy(rows):
    bits = 0
    for i in range(len(rows)):
        trial = [(row ^ (bits & (1 << j))) % (2 << i) for j, row in enumerate(rows[:i+1])]
        if binary_rank(trial) <= i:
            bits |= 1 << i
    return bits


def check_diagonal():
    matrices = 0
    for n in (1, 2, 3):
        for rows in product(range(1 << n), repeat=n):
            candidates = [d for d in range(1 << n)
                          if all(leading(rows, d, k) for k in range(1, n+1))]
            assert candidates == [greedy(rows)]
            matrices += 1
    n = 3
    ranks = [binary_rank([(a >> (i*n)) % (1 << n) for i in range(n)])
             for a in range(1 << (n*n))]
    for r in range(3):
        small = [i for i, s in enumerate(ranks) if s <= r]
        rig = [min((a ^ b).bit_count() for b in small) for a in range(len(ranks))]
        for d in range(1 << n):
            flip = sum(((d >> i) & 1) << ((n+1)*i) for i in range(n))
            assert all(abs(v - rig[a ^ flip]) <= d.bit_count() for a, v in enumerate(rig))
    print(f"Diagonal: {matrices} matrices with unique completions, exhaustive 3x3 rigidity OK")


def profile(b, top):
    n = 1 << b
    return [(a, max(1 << a, (3*n*3**(a-5)) // (10*8**(a-5)))) for a in range(5, top+1)]


def gate_cost(sizes):
    return sum(3 * m * (1 << a) for a, m in sizes)


def check_width():
    bad = profile(129, 66)
    assert gate_cost(bad) > 132 * (1 << 129)
    checked = 0
    for b in [128, 129, 130, 131, 158, 191, 255, 256, 257, 512, 1024]:
        n = 1 << b
        sizes = profile(b, b//2 + 1)
        assert 2*sum(m for _, m in sizes) <= n
        assert gate_cost(sizes) <= 132*n and all(m >= 1 << a for a, m in sizes)
        # One representative of each distinct minimum of two thresholds.
        for cut in range(1, b//2+3):
            r = sum(m for a, m in sizes if a >= cut)
            paths = sum(m << (3*a) for a, m in sizes if a < cut)
            if cut <= 5:
                assert 4*r > n and r**8 > n**7
            elif cut > b//2+1:
                assert paths > 4*n*n
            else:
                assert r > 0 and paths > 0
                h = (2*n//r).bit_length()-1
                assert 10*r*paths > 4*n*n*h
                if r**8 <= n**7:
                    assert 32*r*paths > 4*n*n*b*b
            checked += 1
    for m, degree in ((7, 3), (32, 32), (37, 32)):
        edges = {(u, (u+j) % m) for u in range(m) for j in range(degree)}
        assert len(edges) == m*degree
        rows, cols = Counter(u for u, _ in edges), Counter(v for _, v in edges)
        assert all(rows[j] == cols[j] == degree for j in range(m))
        assert sum(cols[v]*rows[u] for u, v in edges) == m*degree**3
    print(f"Width: {checked} cuts, regular graph capacities and B=129 cap regression OK")


def check_scales():
    count = 0
    for b in range(127, 513):
        n, lo, hi = 1 << b, b//16, b//3-1
        boxes, loss = hi-lo-1, b//32+1
        rank = lambda t: b * (1 << (t-2))
        for a, denom in [(Q(1, 32), 150), (Q(1, 64), 400)]:
            d = 2*a*b*n/rank(hi)
            assert d >= 1 and d*(1 << boxes) <= a*b*n/rank(lo)
            target = b + (denom == 400)
            assert a*boxes*b > Q(target**2, denom) + 2
        for t in range(lo, hi+1):
            k, r = 1 << t, rank(t)
            assert k >= b and k*(k-1) << loss < n
            assert r+1+8*k*(loss+1) <= (b-b//3)*k
            assert (2*k)**4 * (1 << (b-b//3)) <= n*n
            first = r if t == lo else rank(t-1)+1
            assert first * (Q(b*n*n, 112*k) - n) >= Q(n*n*b*b, 1024)
            count += 1
    # Small-prime exact correlations by direct quadratic residue enumeration.
    for p in (11, 19, 43):
        residues = {x*x % p for x in range(p)}
        rows = [sum((1 << y) for y in range(p) if (x+y) % p not in residues)
                for x in range(p)]
        assert binary_rank(rows) == p
        for s in range(p):
            for t in range(s):
                mask = (1 << s) | (1 << t)
                corr = sum((-1)**((row & mask).bit_count()) for row in rows)
                assert corr*corr <= 4*p
    print(f"Dyadic transfer: {count} scales, B=127..512, Paley p=11,19,43 OK")


def main():
    check_fields()
    check_protocol()
    check_words()
    check_diagonal()
    check_width()
    check_scales()
    print(f"PASS: {source_check()} top-level functions, zero unused")


if __name__ == "__main__":
    main()
