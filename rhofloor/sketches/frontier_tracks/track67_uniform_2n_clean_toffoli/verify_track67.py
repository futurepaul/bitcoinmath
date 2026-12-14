#!/usr/bin/env python3
"""Independent finite checks for Track 67. Only Python's standard library is used."""

import argparse
import ast
import itertools
import math
import os
import random
from pathlib import Path


def reachable():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    functions = {node.name: node for node in ast.walk(tree)
                 if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef))}
    todo, seen = ["main"], set()
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo.extend(node.func.id for node in ast.walk(functions[name])
                        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
                        and node.func.id in functions)
    unused = sorted(functions.keys() - seen)
    assert not unused, unused
    return len(seen)


def ceiling_log(n):
    return (n - 1).bit_length()


def boundaries(mutation):
    assert 129**129 <= 4 * 128**129
    assert 4 * 5**4 < 2**4 * 4**4
    sample = set(range(65536, 66561))
    for power in range(16, 65):
        sample.update(n for n in range(2**power - 1, 2**power + 2) if n >= 65536)
    for n in sorted(sample):
        r = n // 512
        k, log = 4*r, ceiling_log(n)
        m = 1 << ceiling_log(log)
        b = 13*k // m + 1
        width, salt = 1 << log, 1 << ceiling_log(r+k+2)
        assert 128*k <= n < 129*k and r >= 128 and k >= 512
        assert width < 2*n and log*2048 <= n and log <= m < 2*log and m <= r
        assert 2*k + m <= 9*r and 2*k+m+9*k+7+2 <= m*b
        assert 2*b <= width <= 1 << m and 4*(k+1) < m*b <= 13*k+m
        assert 8*m*b+k+1+2*salt <= n and r+k+1 < n
        assert 2*n+k-r-2 == 2*n+3*r-2 > 2*n
        if n <= 131073:
            assert math.comb(n, r) >= 512**r >= width * 2**(2*k)
            layer = count = 1
            for i in range(k+1):
                layer = layer * (n-i) // (i+1)
                count += layer
            assert layer == math.comb(n, k+1) and count <= 2**(9*k+7)
    small = {4097, 4098, 8191, 8192, 8193, 65535, 65536}
    for n in small:
        log = ceiling_log(n)
        m = 1 << ceiling_log(log)
        factor = 1025 if mutation == "rows" else 1024
        assert math.comb(n, 2) >= factor * (1 << log), "quadratic row capacity"
        assert 3*1024*(1 << log)*sum(math.comb(n, j) for j in range(7)) <= 1 << (10*m)
        assert 80*m + 6 + 32 <= n and 24 < 10*m
    floors = 2*min(sample) + 3*(min(sample)//512) - 2, 2*min(small) + 1
    assert floors == (131454, 8195)
    print(f"boundaries: {len(sample)} uniform widths, {len(small)} quadratic widths, "
          f"floors {floors[0]} and {floors[1]}")


def tower_mul(a, b, width):
    if width == 1:
        return a & b
    half = width // 2
    mask = (1 << half)-1
    p, q, x, y = a & mask, a >> half, b & mask, b >> half
    qy = tower_mul(q, y, half)
    lo = tower_mul(p, x, half) ^ tower_mul(qy, 1 << (half-1), half)
    hi = tower_mul(p, y, half) ^ tower_mul(q, x, half) ^ qy
    return lo | (hi << half)


def code_checks():
    for width in (1, 2, 4, 8):
        seed = 1 << (width-1)
        for x in range(1 << width):
            assert tower_mul(x, x, width) ^ x != seed
            y = x
            for _ in range(width):
                y = tower_mul(y, y, width)
            assert x == y
    # First 16 words of the greedy inner code and all 256 linear polynomials.
    inner = []
    for x in range(1 << 16):
        if all((x ^ y).bit_count() > 2 for y in inner):
            inner.append(x)
        if len(inner) == 16:
            break
    words = [sum(inner[a ^ tower_mul(b, i, 4)] << (16*i) for i in range(4))
             for a, b in itertools.product(range(16), repeat=2)]
    distance = min((x ^ y).bit_count() for x, y in itertools.combinations(words, 2))
    assert distance >= 9
    print(f"tower: widths 1/2/4/8, 256 concatenated tags, minimum distance {distance}")


def multiply(x, y, modulus):
    high, out = 1 << (modulus.bit_length() - 1), 0
    while y:
        if y & 1:
            out ^= x
        x <<= 1
        if x & high:
            x ^= modulus
        y >>= 1
    return out


def inverse(x, modulus):
    return next(i for i in range(1, 1 << (modulus.bit_length()-1))
                if multiply(x, i, modulus) == 1)


def moore(x, length, modulus):
    out = []
    for _ in range(length):
        out.append(x)
        x = multiply(x, x, modulus)
    return out


def minor(rows, columns, modulus):
    # In characteristic two the determinant is the permanent.
    total = 0
    for order in itertools.permutations(rows):
        term = 1
        for i, col in zip(order, columns, strict=True):
            term = multiply(term, col[i], modulus)
        total ^= term
    return total


def field_rank(rows, modulus):
    pivots = {}
    for row in rows:
        work = list(row)
        for i, a in enumerate(work):
            if a == 0:
                continue
            if i not in pivots:
                inv = inverse(a, modulus)
                pivots[i] = [multiply(b, inv, modulus) for b in work]
                break
            work = [b ^ multiply(a, c, modulus)
                    for b, c in zip(work, pivots[i], strict=True)]
    return len(pivots)


def binary_basis(rows):
    pivots = {}
    for row in rows:
        while row:
            k = row.bit_length()
            if k not in pivots:
                pivots[k] = row
                break
            row ^= pivots[k]
    return list(pivots.values())


def coordinate(i, n):
    return sum(((x >> i) & 1) << x for x in range(1 << n))


def leading(truth, n):
    coefficients = [(truth >> x) & 1 for x in range(1 << n)]
    for bit in range(n):
        for x in range(1 << n):
            if x & (1 << bit):
                coefficients[x] ^= coefficients[x ^ (1 << bit)]
    degree = max((x.bit_count() for x, c in enumerate(coefficients) if c), default=0)
    return degree, [s for s, c in enumerate(coefficients) if c and s.bit_count() == degree]


def affine_sample(rng, rows):
    out = 0
    for v in rows:
        if rng.randrange(2):
            out ^= v
    return out


def exterior(mutation):
    # The 31 hyperplanes of F2^5 contain all subspaces of dimension at most four.
    modulus, n = 0b100101, 5
    blocks = 0
    for mask in range(1, 32):
        basis = binary_basis(x for x in range(32) if (x & mask).bit_count() % 2 == 0)
        assert len(basis) == 4
        columns = [moore(x, 4, modulus) for x in basis]
        if mutation == "moore":
            for col in columns:
                col[3] = col[2]
        for d in range(1, 5):
            matrix = [[minor(rows, cols, modulus)
                       for cols in itertools.combinations(columns, d)]
                      for rows in itertools.combinations(range(4), d)]
            assert field_rank(matrix, modulus) == math.comb(4, d), "exterior rank"
            blocks += 1
    rng = random.Random(67001)
    detected = 0
    for _ in range(1024):
        wires = [(1 << (1 << n))-1] + [coordinate(i, n) for i in range(n)]
        for _ in range(2):
            wires.append(affine_sample(rng, wires) & affine_sample(rng, wires))
        d, masks = leading(affine_sample(rng, wires), n)
        if d == 0:
            continue
        assert d <= 3
        readings = []
        for rows in itertools.combinations(range(4), d):
            value = 0
            for mask in masks:
                cols = [moore(1 << i, 4, modulus) for i in range(n) if mask & (1 << i)]
                value ^= minor(rows, cols, modulus)
            readings.append(value)
        assert any(readings), "undetected nonconstant two-AND signal"
        detected += 1
    print(f"Moore: {blocks} full-rank exterior blocks over GF(32), {detected} nonconstant two-AND outputs detected")


def scatter(word, positions):
    return sum(((word >> j) & 1) << i for j, i in enumerate(positions))


def gather(word, positions):
    return sum(((word >> i) & 1) << j for j, i in enumerate(positions))


def prescription():
    # A two-row Moore matrix on four active coordinates of a 64-bit cube.
    variables = (0, 9, 50, 63)
    columns = [moore(1 << i, 2, 0b10011) for i in range(4)]
    table, degrees = [], {}
    for d in (1, 2):
        for rows in itertools.combinations(range(2), d):
            first = len(degrees)
            for j in range(4):
                degrees[first+j] = d
            for subset in itertools.combinations(range(4), d):
                value = minor(rows, [columns[i] for i in subset], 0b10011)
                face = tuple(variables[i] for i in subset)
                table.extend((first+j, face) for j in range(4) if value & (1 << j))
    return table, degrees


def slots(i, face, side):
    blocked = ((i,), face, ())[side]
    return tuple(j for j in range(50, 64) if j not in blocked)[:8]


def encode(table, key, side, p, q, z, mutation):
    i, face = table[key]
    tag = 3*key + (0 if mutation == "tag" else side)
    assert tag < 1024
    header = sum(31 << (5*j) for j in range(10) if tag & (1 << j))
    patch = (p << i, scatter(q, face), 0)[side]
    packed = p | (q << 1)
    payload = z | (multiply(z, packed, 0b10011) << 4)
    return header ^ patch ^ scatter(payload, slots(i, face, side))


def decode(table, word):
    tag = sum((((word >> (5*j)) & 31).bit_count() >= 3) << j for j in range(10))
    key, side = divmod(tag, 3)
    if key >= len(table):
        return None
    i, face = table[key]
    payload = gather(word, slots(i, face, side))
    z = payload & 15
    if not z:
        return None
    packed = multiply(payload >> 4, inverse(z, 0b10011), 0b10011)
    p, q = packed & 1, packed >> 1
    if q >= 1 << len(face) or encode(table, key, side, p, q, z, "") != word:
        return None
    return key, side, p, q, z


def tagged(mutation):
    table, degrees = prescription()
    mapping = {}
    for key, (_, face) in enumerate(table):
        for p, q, z in itertools.product(range(2), range(1 << len(face)), range(1, 16)):
            cycle = [encode(table, key, side, p, q, z, mutation) for side in range(3)]
            for side, word in enumerate(cycle):
                assert word not in mapping, "block collision"
                assert decode(table, word) == (key, side, p, q, z), "tag or payload recovery"
                mapping[word] = cycle[(side+1) % 3]
    assert set(mapping) == set(mapping.values())
    for word, image in mapping.items():
        assert mapping[mapping[image]] == word != image
        key, side, p, q, z = decode(table, image)
        assert encode(table, key, (side-1) % 3, p, q, z, "") == word, "inverse"
    assert decode(table, 0) is None and decode(table, (1 << 64)-1) is None
    # The identity contribution vanishes on the full cube. Contract just the
    # difference of the two tables on the union of all moved points.
    if mutation == "cycle":
        word = next(iter(mapping))
        mapping[word] = word
    xs = [sum(((x >> i) & 1) << pos for pos, x in enumerate(mapping)) for i in range(64)]
    ys = [sum(((y >> i) & 1) << pos for pos, y in enumerate(mapping.values())) for i in range(64)]
    checked = 0
    for i in range(64):
        for d in range(degrees.get(i, 2)+1):
            for face in itertools.combinations(range(64), d):
                before, after = xs[i], xs[i]
                for j in face:
                    before &= xs[j]
                    after &= ys[j]
                observed = (before ^ after).bit_count() & 1
                assert observed == int((i, face) in table), "mixed moment"
                checked += 1
    print(f"swaps: {len(table)} active entries, {len(mapping)} disjoint points, {checked} triangular moment checks")


def gates(width):
    return [(i, j, target) for target in range(width)
            for i, j in itertools.combinations((h for h in range(width) if h != target), 2)]


def apply_gate(state, gate):
    i, j, target = gate
    new = list(state)
    new[target] ^= state[i] & state[j]
    return tuple(new)


def scratch(mutation):
    start = tuple(coordinate(i, 3) for i in range(3))
    shortest = {start: ()}
    for depth in range(4):
        for state, path in list(shortest.items()):
            if len(path) == depth:
                for gate in gates(3):
                    shortest.setdefault(apply_gate(state, gate), path + (gate,))
    clean = tight = live = total = 0
    for t in range(5):
        for path in itertools.product(gates(4), repeat=t):
            total += 1
            states = [start + (0,)]
            for gate in path:
                states.append(apply_gate(states[-1], gate))
            if states[-1][-1]:
                continue
            clean += 1
            output = states[-1][:3]
            dim = len(binary_basis([255, *itertools.chain.from_iterable(states)]))
            bound = dim-4 + int(mutation == "scratch")
            budget = t-bound
            assert budget >= 0, "scratch budget"
            tight += int(budget == 0)
            live += int(any(state[-1] for state in states))
            for cut, state in enumerate(states):
                forward = binary_basis([255, *itertools.chain.from_iterable(states[:cut+1])])
                backward = binary_basis([255, *itertools.chain.from_iterable(states[cut:])])
                overlap = len(forward) + len(backward) - dim
                assert len(binary_basis([255, *state])) <= overlap <= 4+budget
            compressed = shortest[output]
            assert len(compressed) <= t
            state = start
            for gate in compressed:
                state = apply_gate(state, gate)
            assert state == output
    assert tight > 1 and live > 0
    print(f"scratch: {total} traces, {clean} clean, {live} using scratch, {tight} tight, all resynthesized on three wires")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--mutate", choices=("rows", "moore", "tag", "cycle", "scratch"), default="")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    os.sched_setaffinity(0, {1})
    assert os.sched_getaffinity(0) == {1}
    print(f"AST: {reachable()} reachable functions, 0 unused helpers, CPU 1")
    boundaries(args.mutate)
    code_checks()
    exterior(args.mutate)
    tagged(args.mutate)
    scratch(args.mutate)
    print("PASS Track 67")


if __name__ == "__main__":
    main()
