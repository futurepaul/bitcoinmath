"""Finite witnesses for the compatibility report. Standard library only."""

from itertools import product
from math import prod


def rank(words):
    basis = {}
    for value in words:
        while value:
            pivot = value.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = value
                break
            value ^= basis[pivot]
    return len(basis)


def histories():
    def excess(rows, width):
        n = len(rows)
        cols = [sum(row[i] << j for j, row in enumerate(rows))
                for i in range(len(rows[0]))]
        return rank([(1 << n) - 1, *cols]) - width - 1

    def row(a, b, c, d):
        return a, b, c, d, b & c, (a ^ (b & c)) & d, a & d

    before = [row(*z) for z in product(range(2), repeat=4)]
    after = [row(b & c, b, c, d)[1:] for b, c, d in product(range(2), repeat=3)]
    assert (excess(before, 4), excess(after, 3)) == (3, 2)
    assert all(r[4] == 0 and r[5] == prod(r[:3]) for r in after)
    print("Substitution a=bc: history 3 -> 2, coupled ad -> bcd")


def cylinders():
    # Toy predicate on two bits. This tests the wiring, not the disperser theorem.
    n, r = 16, 12
    table = {}
    for i in range(n):
        tag = sum((7 << (3 * j)) for j in range(4) if (i >> j) & 1)
        for key in {tag, tag ^ ((1 << i) if i < r else 0)}:
            assert key not in table
            table[key] = i

    def toggle(word):
        i = table.get(word % (1 << r))
        if i is None:
            return word
        a, b = [j for j in range(r, n) if j != i][:2]
        return word ^ ((((word >> a) & (word >> b)) & 1) << i)

    p = [toggle(x) for x in range(1 << n)]
    assert all(p[y] == x for x, y in enumerate(p))
    swaps = sum(y > x for x, y in enumerate(p))
    assert swaps % 2 == 0
    differences = {x ^ y for x, y in enumerate(p)}
    assert differences == {0} | {1 << i for i in range(n)}
    print(f"Guarded involution: {len(p)} inputs, {swaps} swaps, all {n} directions")


def phase(a, b):
    dot = 0
    while a and b:
        dot += (a % 3) * (b % 3)
        a //= 3
        b //= 3
    return (1, 2, 3)[dot % 3]


def times4(a, b):
    # F4 = F2[w]/(w^2+w+1), encoded low coefficient first.
    if not a or not b:
        return 0
    return 1 + ((a + b - 2) % 3)


def xor_all(terms):
    result = 0
    for term in terms:
        result ^= term
    return result


def ternary():
    def add(a, b):
        return (a % 3 + b % 3) % 3 + 3 * ((a // 3 + b // 3) % 3)

    def transform(x):
        return tuple(xor_all(times4(v, phase(i, f)) for i, v in enumerate(x))
                     for f in range(9))

    for x in product(range(2), repeat=9):
        y = transform(x)
        for shift in range(9):
            moved = tuple(times4(v, phase(f, shift)) for f, v in enumerate(y))
            z = tuple(x[add(i, add(shift, shift))] for i in range(9))
            assert transform(z) == moved
    unit = (1,) + (0,) * 8
    assert transform(unit) == (1,) * 9
    # One lift carries all 81 independent messages in 9 lanes.
    delivered = {(i, add(i, a)) for a in range(9) for i in range(9)}
    assert len(delivered) == 81
    print("Fourier glue: 4,608 binary cases, 81 ordered pairs, unit -> weight 9")


def packed():
    # Two trits per half, w = 2. Pack 18 F4 samples in one Python integer.
    cols = {(a, b): sum(times4(phase(a, f), phase(b, g)) << (2 * (9 * j + f))
                        for j, g in enumerate((1, 3)) for f in range(9))
            for a in range(4) for b in range(4)}

    def sketch(tags, data):
        return xor_all(cols[pair] for pair in zip(tags, data, strict=True))

    lists = list(product(range(4), repeat=4))
    ref = {sketch(range(4), v): v for v in lists}
    assert len(ref) == len(lists)
    assert len({s % (1 << 18) for s in ref}) < len(ref)  # Losing a trit.
    matches = 0
    for tags in lists:
        for data in lists:
            match = ref.get(sketch(tags, data))
            if len(set(tags)) != 4:
                assert match is None
            else:
                assert match == tuple(data[tags.index(i)] for i in range(4))
                matches += 1
    assert matches == 24 * 256
    print(f"Packed profiles: {len(lists)**2} lists x 256 references, {matches} matches")


def times16(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a & 16:
            a ^= 0b10011  # x^4+x+1
    return result


def syndromes():
    def odd_coefficients(xs):
        coeff = [1]
        for x in xs:
            coeff = [a ^ times16(b, x)
                     for a, b in zip(coeff + [0], [0] + coeff, strict=True)]
        return coeff[1], coeff[3]

    col = [x | (times16(times16(x, x), x) << 4) for x in range(16)]
    wrong, accepted = 0, 0
    for xs in product(range(16), repeat=4):
        signatures = [0]
        for x in xs:
            signatures += [s ^ col[x] for s in signatures]
        even = not xor_all(1 << x for x in xs)
        assert even == (signatures[-1] == 0) == (odd_coefficients(xs) == (0, 0))
        selected = [z for z, v in enumerate(signatures) if not v]
        parity = sum(z.bit_count() % 2 == 0 for z in selected) % 2
        assert parity == (len(set(xs)) == 4)
        wrong += parity != len(selected) % 2
        accepted += parity
    assert (accepted, wrong) == (43680, 10920)
    print(f"GF16: 65,536 lists, {accepted} distinct, {wrong} errors without parity pin")


def main():
    histories()
    cylinders()
    ternary()
    packed()
    syndromes()


if __name__ == "__main__":
    main()
