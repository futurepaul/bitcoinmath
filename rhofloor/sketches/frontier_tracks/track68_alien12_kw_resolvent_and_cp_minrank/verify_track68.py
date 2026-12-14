#!/usr/bin/env python3
"""Deterministic, independent Track 68 checks. Run with taskset -c 5 python3 -W error -B."""
import argparse
import ast
from itertools import permutations, product
from operator import xor
from functools import reduce
import os
from pathlib import Path


def parity(values):
    return reduce(xor, values, 0)


def bit(x, i):
    return (x >> i) & 1


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def live_helpers():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    nodes = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
    pending, seen = ["main"], set()
    while pending:
        name = pending.pop()
        if name not in seen:
            seen.add(name)
            pending.extend(n.id for n in ast.walk(nodes[name])
                           if isinstance(n, ast.Name) and n.id in nodes)
    require(seen == nodes.keys(), f"unreachable functions {nodes.keys() - seen}")
    return len(seen)


def eliminate(vectors):
    """Dictionary of pivots with lifts to the original generators."""
    pivots = {}
    for i, v in enumerate(vectors):
        c = 1 << i
        while v:
            p = v.bit_length()
            if p not in pivots:
                pivots[p] = v, c
                break
            w, u = pivots[p]
            v, c = v ^ w, c ^ u
    return pivots


def solve(pivots, v):
    c = 0
    while v:
        p = v.bit_length()
        if p not in pivots:
            return None
        w, u = pivots[p]
        v, c = v ^ w, c ^ u
    return c


def det(matrix):
    rows = [sum((v & 1) << j for j, v in enumerate(row)) for row in matrix]
    return int(len(eliminate(rows)) == len(matrix))


def dual_mul(x, y):
    return ((x & 1) * y) ^ ((x & 2) * (y & 1))


def jacobi(matrix):
    # Direct cofactor expansion of the first variation, including at singular points.
    d = 0
    for i, row in enumerate(matrix):
        for j, a in enumerate(row):
            if a & 2:
                d ^= det([r[:j] + r[j + 1:] for s, r in enumerate(matrix) if s != i])
    return det(matrix) | (d << 1)


def wall(mutation):
    checks = 0
    for n in range(1, 4):
        points = range(1 << n)
        for truth in range(1 << len(points)):
            for x, y in product(points, repeat=2):
                diff = bit(truth, x) ^ bit(truth, y)
                eq = [1 ^ bit(x ^ y, k) for k in range(n)]
                prefix = 1
                total = 0
                for k in range(n):
                    # Natural order from the output toward the input. Reversal gives lower form.
                    weights = [diff] + [z for e in eq[:-1] for z in (e, 1)]
                    diagonal = [[0] * (2 * n) for _ in range(2 * n)]
                    diagonal[0][1] = int(mutation != "wall")
                    for i, w in enumerate(weights, 1):
                        diagonal[i][i] = 1
                        if i + 1 < 2 * n:
                            diagonal[i][i + 1] = w
                        diagonal[i][0] = w * (i == 2 * k + 1)
                    general = [[0] * (n + 1) for _ in range(n + 1)]
                    general[0][1] = diff
                    general[k + 1][0] = 1
                    for i in range(n):
                        general[i + 1][i + 1] = 1
                        if i + 1 < n:
                            general[i + 1][i + 2] = eq[i]
                    target = prefix * diff
                    require(det(diagonal) == target == det(general), "wall determinant")
                    total ^= bit(x ^ y, k) * target
                    prefix *= eq[k]
                    checks += 1
                require(total == diff, "telescoping identity")
    print(f"Wall  n=1..3, 276 functions, {checks} pairs of determinants")


def port(n, t, mask):
    return [bit(mask, i) for i in range(1 + n + t)]


def value(row, inputs, wires):
    return row[0] ^ parity(dual_mul(a, b) for a, b in zip(row[1:], inputs + wires, strict=True))


def evaluate(circuit, inputs):
    wires = [0] * (len(circuit) // 2)
    ports = []
    for j in range(len(wires)):
        a, b = (value(r, inputs, wires) for r in circuit[2*j:2*j+2])
        ports.append((a, b))
        wires[j] = dual_mul(a, b)
    return value(circuit[-1], inputs, wires), ports


def kernels(circuit, n, x, y, left, right):
    t = len(left)
    a, b = [u[0] for u in left], [u[1] for u in right]
    coeff = [[dual_mul(a[j], v) ^ dual_mul(b[j], u)
              for u, v in zip(circuit[2*j], circuit[2*j+1], strict=True)]
             for j in range(t)]
    core = [[coeff[j][n+1+i] ^ (j == i) for i in range(t)] for j in range(t)]
    require(jacobi(core) == 1, "core determinant")
    result = []
    for k in range(n):
        z = [0] * t
        for j in range(t):
            z[j] = coeff[j][k+1] ^ parity(dual_mul(core[j][i], z[i]) for i in range(j))
        answer = circuit[-1][k+1] ^ parity(dual_mul(circuit[-1][n+1+i], z[i]) for i in range(t))
        border = [[circuit[-1][k+1]] + circuit[-1][n+1:]]
        border.extend([coeff[j][k+1]] + core[j] for j in range(t))
        require(answer == jacobi(border), f"Jacobi at {(x,y,k)}")
        result.append(answer)
    return result


def table(circuit, n, mutation=""):
    points = range(1 << n)
    evaluations = [evaluate(circuit, [bit(x, i) for i in range(n)]) for x in points]
    values = {}
    for x, y in product(points, repeat=2):
        fx, left = evaluations[x]
        fy, right = evaluations[y]
        vals = kernels(circuit, n, x, y, left, right)
        require(parity(v for k, v in enumerate(vals) if bit(x ^ y, k)) == fx ^ fy,
                "dual KW contraction")
        values[x, y] = vals
    if all(v < 2 for row in circuit for v in row):
        for x, k in product(points, range(n)):
            seed = [bit(x, i) + 2 * (i == k) for i in range(n)]
            slope = evaluate(circuit, seed)[0] >> 1
            slope ^= mutation == "diagonal"
            require(values[x, x][k] == slope, "dual diagonal")
            y = x ^ (1 << k)
            jump = values[x, x][k] ^ values[x, y][k]
            require(jump == slope ^ evaluations[x][0] ^ evaluations[y][0], "ghost jump")
    return values, [e[0] for e in evaluations]


def span(n, vals, truth):
    points = range(1 << n)
    stacked = [sum(vals[x, y][k] << (len(points)*k+y) for y, k in product(points, range(n)))
               for x in points]
    basis = [v for v, _ in eliminate(stacked).values()]
    zeros = [y for y in points if not truth[y]]
    for x in points:
        rows = [sum((bit(x ^ y, k) & bit(v, len(points)*k+y)) << i
                    for i, y in enumerate(zeros)) for k, v in product(range(n), basis)]
        accepted = solve(eliminate(rows), (1 << len(zeros)) - 1) is not None
        require(accepted == truth[x], "span acceptance")
    return len(basis)


def circuits(mutation):
    # Bit zero is the affine constant. Gate masks occupy positions 1+n and above.
    n = 3
    for name, masks, formula in (("affine", [15], True), ("ghost", [2, 2, 16], True),
                                 ("tree", [6, 12, 16, 14, 32], True),
                                 ("rejoin", [2, 4, 18, 24, 32], False)):
        t = len(masks) // 2
        circ = [port(n, t, m) for m in masks]
        vals, truth = table(circ, n, mutation)
        rank = span(n, vals, truth)
        require(not formula or rank <= t+1, "formula rank")
        if name == "ghost":
            require(vals[0, 0][0] == 0 and vals[0, 1][0] == 1, "missing square ghost")
        params = anomalies = 0
        for i in range(len(circ)):
            for j in range(1+n+i//2):
                def changed(delta):
                    perturbed = [r[:] for r in circ]
                    perturbed[i][j] ^= delta
                    return table(perturbed, n)[0]
                deriv, flip = changed(2), changed(1)
                params += 1
                anomalies += any((deriv[p][k] >> 1) != vals[p][k] ^ flip[p][k]
                                 for p, k in product(vals, range(n)))
        require((anomalies == 0) == formula, "anomaly expectation on fixture")
        print(f"Circuit  {name}, rank {rank}, parameter anomalies {anomalies}/{params}")


def cyclic(mutation):
    points = range(32)
    states = []
    for x in points:
        a = [bit(x, 0), bit(x, 1), bit(x, 0) ^ bit(x, 1)]
        solutions = [w for w in product(range(2), repeat=3)
                     if all(w[i] == a[i] * (bit(x, i+2) ^ w[i-1]) for i in range(3))]
        require(len(solutions) == 1, "cyclic fixed point")
        w, = solutions
        states.append((a, [bit(x, i+2) ^ w[i-1] for i in range(3)], parity(w)))
    for x, y in product(points, repeat=2):
        a, _, fx = states[x]
        _, b, fy = states[y]
        core = [[int(i == j) ^ (a[i] * (j == (i-1) % 3)) for j in range(3)] for i in range(3)]
        require(det(core), "cyclic singularity")
        total = 0
        for k in range(5):
            v = [(a[i] * (k == i+2)) ^ (b[i] * bit((1, 2, 3)[i], k)) for i in range(3)]
            border = [[0, 1, 1, int(mutation != "cycle")]] + [[v[i]] + core[i] for i in range(3)]
            total ^= bit(x ^ y, k) * det(border)
        require(total == fx ^ fy, "cyclic contraction")
    print("Cyclic  32 unique fixed points, 1024 nonsingular pairs")


def rot(x, s):
    s %= 5
    return ((x << s) | (x >> (5-s))) & 31


def inner_product():
    n = 6
    pts = range(1 << n)
    truth = [(x & (x >> 3) & 7).bit_count() % 2 for x in pts]
    vals = {}
    for x, y in product(pts, repeat=2):
        row = [bit(x, i+3) for i in range(3)] + [bit(y, i) for i in range(3)]
        require(parity(det([[row[k]]]) for k in range(n) if bit(x ^ y, k)) ==
                truth[x] ^ truth[y], "affine inner product")
        vals[x, y] = row
    require(span(n, vals, truth) == 4, "IP6 span conversion")
    print("IP6  4096 pairs, affine size 1, witness rank 4")


def obstructions():
    actions = [[sum(bit(x, i) << p[i] for i in range(5)) for x in range(32)]
               for p in permutations(range(5))]
    for name, f, count in (("AND5", lambda x: x == 31, 30),
                            ("MAJ5", lambda x: x.bit_count() >= 3, 140)):
        bad = 0
        for x, y in product(range(32), repeat=2):
            if f(x) == f(y):
                continue
            stabilizer = [a for a in actions if a[x] == x and a[y] == y]
            bad += all(len({g[1 << i] for g in stabilizer}) % 2 == 0
                       for i in range(5) if bit(x ^ y, i))
        require(bad == count, "stabilizer count")
        print(f"S5  {name}, {bad} obstructed ordered pairs")


def gf16(a, b):
    c = 0
    while b:
        if b & 1:
            c ^= a
        b >>= 1
        a <<= 1
        if a & 16:
            a ^= 31
    return c


def block_rank(cols, freq):
    # Project the output rows onto one character, then eliminate over the splitting field.
    roots = [1, 2, 4, 8, 15]
    pivots = {}
    for c in set(cols):
        row = [parity(roots[(freq*g) % 5] for g in range(5) if bit(c, rot(x, g)))
               for x in range(32)]
        for i in range(32):
            if row[i] == 0:
                continue
            if i not in pivots:
                inv = next(a for a in range(1, 16) if gf16(a, row[i]) == 1)
                pivots[i] = [gf16(inv, b) for b in row]
                break
            row = [u ^ gf16(row[i], v) for u, v in zip(row, pivots[i], strict=True)]
    return len(pivots)


def cycle5(mutation):
    pts = range(32)
    reps = [x for x in pts if x == min(rot(x, g) for g in range(5))]
    orbits = [sum(1 << i for i in {rot(x, g) for g in range(5)}) for x in reps]
    seed = [sum(1 << rot(x, g) for x in reps if x not in (0, 31)) for g in range(5)]
    basis = orbits + seed
    # Solve all y independently and then average the solution to enforce covariance.
    labels = [(k, v) for k in range(5) for v in basis]
    masks = [[sum(bit(x ^ y, k) << x for x in pts) for k in range(5)] for y in pts]
    systems = [eliminate(v & masks[y][k] for k, v in labels) for y in pts]
    shifts = [[rot(x, g) for x in pts] for g in range(5)]
    max_nontrivial = 0
    for code in range(256):
        f = parity(v for i, v in enumerate(orbits) if bit(code, i))
        cols = []
        for y in pts:
            witness = solve(systems[y], f ^ (bit(f, y) * 0xffffffff))
            require(witness is not None, "C5 completion")
            cols.append([parity(v for i, (j, v) in enumerate(labels) if k == j and bit(witness, i))
                         for k in range(5)])
        sym = []
        for y in pts:
            out = []
            for k in range(5):
                col = 0
                for g in range(5):
                    v = cols[shifts[g][y]][(k+g) % 5]
                    col ^= sum(bit(v, shifts[g][x]) << x for x in pts)
                out.append(col)
            require(parity(v & masks[y][i] for i, v in enumerate(out)) ==
                    f ^ (bit(f, y) * 0xffffffff), "averaged KW")
            sym.extend(out)
        for y, k in product(pts, range(5)):
            v = sym[y*5+k]
            target = sym[rot(y, 1)*5+(k+1) % 5]
            require(sum(bit(v, x) << rot(x, 1) for x in pts) == target, "C5 covariance")
        trivial, other = block_rank(sym, 0), block_rank(sym, 1)
        multiplicity = 3 if mutation == "fourier" else 4
        require(trivial + multiplicity*other == len(eliminate(sym)), "Fourier reconstruction")
        require(other <= 1, "C5 nontrivial rank")
        max_nontrivial = max(max_nontrivial, other)
    print(f"C5  all 256 functions, maximum nontrivial rank of witnesses {max_nontrivial}")


def counting():
    # The source's claim about nonfixed y fails for y = 01111 in the orbit hull of 00011.
    x, y = 3, 15
    orb = {rot(x, g) for g in range(5)}
    require(y not in orb and rot(y, 1) != y, "distinct nonfixed orbits")
    require(any(len(s) % 2 == 1 and parity(s) == y
                for s in ([v for i, v in enumerate(sorted(orb)) if bit(mask, i)]
                          for mask in range(32))), "affine hull collision")
    p = 101
    require({pow(2, i, p) for i in range(100)} == set(range(1, p)), "order of two")
    width = 1 + 4*p**4
    necklaces = ((1 << (p-1)) - 1) // p
    require(necklaces > width**2, "counting contradiction")
    print(f"C101  {necklaces} free bits > {width**2} code bits")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--mutate", choices=("wall", "diagonal", "cycle", "fourier"), default="")
    mutation = parser.parse_args().mutate
    require(os.sched_getaffinity(0) == {5}, "run on CPU 5")
    circuits(mutation)
    cyclic(mutation)
    inner_product()
    obstructions()
    counting()
    cycle5(mutation)
    wall(mutation)
    print(f"PASS  CPU 5, {live_helpers()} reachable top-level functions, 0 unused")


if __name__ == "__main__":
    main()
