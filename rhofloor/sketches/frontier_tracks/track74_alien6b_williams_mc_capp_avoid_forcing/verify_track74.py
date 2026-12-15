"""Recompute Track 74 examples independently. Only the Python standard library is used."""

import argparse
import ast
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations
from math import isqrt
from pathlib import Path
from random import Random
import re


ROOT = Path(__file__).resolve().parents[3]
ORDER = """Degree Affine Dickson Radical Helper Tax Walsh Smoothing Viola Powering
Generator Parameters Dense Polar Avoid Bounds Williams Seeds Opening Oracle Discount Consequences""".split()
MUTATIONS = ("pivot", "helper", "tax", "walsh", "viola", "bits", "degree", "span",
             "wire", "permutation", "discount", "capstone")
STAGE_ONE = {
    "ALIEN_HUNT_6B.md": "aefa16dafd2eea4a4a4f94c45c75179e81fbcf91fdb58007a480627a553b2d0f",
    "WILLIAMS_PROOFS_6B.md": "955d019b92a40dfc7cbcb8f712794d35a90a6a5142e789e9b490d644cd71fc7c",
    "probe_alien6b.py": "758cd78a8d4889306f9488c058eb67b407f2ea62359eb65812eafd60a4795af6",
}


def check(ok, name):
    if not ok:
        raise AssertionError(name)


def sources(mutation):
    for name, digest in STAGE_ONE.items():
        path = ROOT / "sketches/blueprints/alien_hunter_6b" / name
        check(sha256(path.read_bytes()).hexdigest() == digest, name)
    folder = ROOT / "RhoFloor/Frontier"
    files = {p.stem[7:]: p.read_text() for p in folder.glob("Track74*.lean")}
    check(set(files) == {"", *ORDER}, "module list")
    for key, text in files.items():
        check(len(text.splitlines()) < 1500, key)
        check(not re.search(r"sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|"
                            r"maxheartbeats|maxrecdepth|linter\.", text, re.I), key)
        for dep in re.findall(r"^(?:public )?import (.*)", text, re.M):
            check(dep.startswith(("Mathlib.", "RhoFloor.Frontier.Track74")), dep)
    groups = [re.findall(r"^(?:@\[simp\] )?theorem (\S+)", files[key], re.M) for key in ORDER]
    names = [name for group in groups for name in group]
    if mutation == "capstone":
        names.reverse()
    check(len(names) == len(set(names)) == 189, "component count")
    statement, proof = files[""].split("track74_master_capstone :", 1)[1].split(":=", 1)
    check(re.findall(r"type_of% @([^\)]+)", statement) == names, "capstone statement")
    check(re.findall(r"@([\w.]+)", proof) == names, "capstone proof")
    return groups


def emit_audit(groups):
    print("""module
import Lean
import all RhoFloor.Frontier.Track74
open Lean Meta
run_meta do
  let groups : Array (Array Name) := #[""")
    print(",\n".join("    #[" + ", ".join("`RhoFloor.Track74." + name
                                             for name in group) + "]" for group in groups))
    print("""  ]
  let cap ← getConstInfo `RhoFloor.Track74.track74_master_capstone
  let mut rest := cap.type
  let mut count := 0
  for h : i in [:groups.size] do
    let group := groups[i]
    let mut part := rest
    if i+1 < groups.size then
      unless rest.isAppOfArity ``And 2 do throwError "missing module"
      part := rest.getAppArgs[0]!
      rest := rest.getAppArgs[1]!
    for h' : j in [:group.size] do
      let mut ty := part
      if j+1 < group.size then
        unless part.isAppOfArity ``And 2 do throwError "missing component"
        ty := part.getAppArgs[0]!
        part := part.getAppArgs[1]!
      let c ← getConstInfo group[j]
      unless ← isDefEq ty c.type do throwError "type mismatch at {c.name}"
      count := count + 1
  logInfo m!"PASS {groups.size} groups, {count} isDefEq comparisons"
""")


def parity(x):
    return x.bit_count() & 1


def dickson(q, flat, mutation):
    """Eliminate a crossing pair. Reconstruct the signed sum and radical size."""
    base = flat[0]
    directions = [x ^ base for x in flat]
    for u in directions:
        du = q[base] ^ q[base ^ u]
        for v in directions:
            if q[base ^ v] ^ q[base ^ u ^ v] != du:
                tail = [x for x in flat if q[x] == q[x ^ u] == q[x ^ v]]
                check(4 * len(tail) == len(flat), "pivot volume")
                bias, rank = dickson(q, tail, mutation)
                return (3 if mutation == "pivot" else 2) * bias, rank + 2
    return (0 if any(q[x] != q[base] for x in flat) else (-1)**q[base] * len(flat)), 0


def quadratics(mutation):
    terms = [m for m in range(16) if m.bit_count() <= 2]
    flat = list(range(16))
    for mask in range(1 << len(terms)):
        active = [m for i, m in enumerate(terms) if mask >> i & 1]
        q = [sum(x & m == m for m in active) % 2 for x in flat]
        bias, rank = dickson(q, flat, mutation)
        radical = [u for u in flat if len({q[x] ^ q[x ^ u] for x in flat}) == 1]
        check(len(radical) << rank == 16, "polar rank")
        check((bias == 0) == any(q[0] != q[r] for r in radical), "polar variation")
        check(bias == 16 - 2 * sum(q), "Dickson sign")
    print("Dickson: all 2048 four-bit quadratics, signed sums and radical indices")


def circuit_checks(mutation):
    rng = Random(7401)
    total = 0
    for n in range(2, 7):
        points = list(range(1 << n))
        for h in range(n + 3):
            def gate(i):
                return tuple(rng.randrange(1 << (n + 1 + i)) for _ in range(2))

            helpers = [gate(i) for i in range(h)]
            terminals = [gate(h) for _ in range(3*n)]

            def linear(a, x, w):
                return parity(a & (x | 1 << n | w << (n+1)))

            def step(pair, x, w):
                return linear(pair[0], x, w) & linear(pair[1], x, w)

            def finish(x, w):
                return sum(step(pair, x, w) for pair in terminals) % 2

            def trace(x):
                w = 0
                for i, pair in enumerate(helpers):
                    w |= step(pair, x, w) << i
                return w

            def branch(flat, i):
                if i == h:
                    bias, _ = dickson(answers, flat, mutation)
                    return (len(flat) - bias) // 2, 1
                sides = [[], []]
                for x in flat:
                    sides[linear(helpers[i][0], x, trace(x))].append(x)
                parts = [branch(side, i+1) for side in sides if side]
                return sum(v for v, _ in parts), sum(k for _, k in parts)

            answers = [finish(x, trace(x)) for x in points]
            result, calls = branch(points, 0)
            check(result == sum(answers) and calls <= 2**min(h, n), "helper count")
            for x in points:
                fiber = [w for w in range(1 << h) if all(
                    (w >> i & 1) == (step(pair, x, w) ^ (mutation == "helper" and i == 0))
                    for i, pair in enumerate(helpers)
                ) and finish(x, w)]
                expected = [trace(x)] if answers[x] else []
                check(fiber == expected, "Tseitin fiber")
                total += 1
    print(f"Helpers: 35 circuits and {total} MQ fibers including h > n")


def arithmetic(mutation):
    rates = [Q(8765, 10000), Q(804, 1000), Q(6943, 10000)]
    if mutation == "tax":
        rates[-1] = Q(1, 2)
    for rate in rates:
        cutoff = 1 / rate - 1
        check(0 < cutoff < Q(45, 100), "MQ cutoff")
        check(rate * (1 + cutoff) == 1, "MQ boundary")
    for k in range(1, 65):
        D = 2**k
        cap = Q(D-1, 2*D-1)
        check(cap < Q(1, 2) and (1-Q(1, 2*D)) * (1+cap/(D-1)) == 1, "checkpoint")
    logs = [12*k for k in range(3, 7)] + [12**4, 4096]
    w = 6 if mutation == "discount" else 48
    check([w < ell and w*w < ell for ell in logs] == [False]*4+[True]*2, "discount")
    for n in range(1, 257):
        check(25*3*(8*n//25) <= 24*n, "depth one width")
        for d in range(5):
            D = 2**d
            scale = D * 2**D
            M = 3 * (n // (4 * scale))
            k = n.bit_length() + (M+4)*2**(D-1)
            check(2*D*k == 2*D*n.bit_length() + (M+4)*scale, "seed bits")
            check(4*M*scale <= 3*n and M*D < n, "seed saving")
    print("Tax, checkpoint, width, seed and witness inequalities passed")


def walsh(mutation):
    rng = Random(7402)
    n, m = 6, 4
    points, top = list(range(2**n)), list(range(2**m))
    for _ in range(24):
        gates = [[(rng.choice(points), rng.choice(points)) for _ in range(7)] for _ in top[:m]]
        y = [sum((sum(parity(a & x)*parity(b & x) for a, b in gate) % 2) << i
                 for i, gate in enumerate(gates)) for x in points]
        G = [rng.randrange(2) for _ in top]
        coeffs = [sum((-1)**(G[z] ^ parity(z & a)) for z in top) for a in top]
        check(sum(c*c for c in coeffs) == len(top)**2, "Parseval")
        weighted = 0
        for a, c in enumerate(coeffs):
            bias, _ = dickson([parity(a & v) for v in y], points, mutation)
            weighted += c*bias
        weighted += int(mutation == "walsh")
        check(weighted == len(top)*(len(points) - 2*sum(G[v] for v in y)), "Walsh count")
    print("Walsh: 24 arbitrary tops with 16 character sums each")


def gf16(a, b):
    out = 0
    for _ in range(4):
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a & 16:
            a ^= 19
    return out


def viola(mutation):
    n = 6
    points = list(range(2**n))
    sample = Counter()
    for a in range(16):
        for b in range(16):
            x, p = 0, b
            for i in range(n):
                x |= (p & 1) << i
                p = gf16(p, a)
            sample[x if mutation != "viola" else 0] += 1
    delta = max(abs(Q(sum(w*(-1)**parity(a & x) for x, w in sample.items()), 256))
                for a in points[1:])
    check(delta <= Q(n-1, 16), "powering bias")
    rng = Random(7403)
    cur = Counter({0: 1})
    for d in range(1, 5):
        nxt = Counter()
        for x, u in cur.items():
            for y, v in sample.items():
                nxt[x ^ y] += u*v

        def error(f, dist):
            return abs(Q(sum(f[x]*dist[x] for x in points), sum(dist.values()))
                       - Q(sum(f), len(points)))

        for _ in range(8):
            masks = [m for m in points if m.bit_count() <= d and rng.randrange(2)]
            f = [(-1)**sum(m & x == m for m in masks) for x in points]
            # Every pair of shifts, including a common translation.
            weights = [cur[x]*len(points)-sum(cur.values()) for x in points]
            worst = max(abs(sum(f[x ^ a]*f[x ^ b]*w for x, w in enumerate(weights)))
                        for a, b in combinations(points, 2))
            eps = Q(worst, sum(cur.values())*len(points))
            err = error(f, nxt)
            check(err**2 <= delta**2 + 3*eps, "Viola square")
            check((err/4)**(2**(d-1)) <= delta, "Viola exponent")
        cur = nxt
    print(f"Viola: 256 seeds, bias {delta}, 32 tests through degree 4")


def anf_degree(values):
    coeffs = list(values)
    bit = 1
    while bit < len(coeffs):
        for i in range(len(coeffs)):
            if i & bit:
                coeffs[i] ^= coeffs[i ^ bit]
        bit *= 2
    return max((i.bit_count() for i, c in enumerate(coeffs) if c), default=0)


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def generators(mutation):
    for n in range(2, 129):
        s = max(0, isqrt(1 << n) - n - 2)
        bits = sum(2*(n+i+1) for i in range(s)) if n <= 28 else 2*n*s + s*(s+1)
        bits += n+s+1+int(mutation == "bits")
        check(bits == s*s+(2*n+2)*s+n+1 < 2**n, "generator count")
    for n in range(3, 10):
        columns = [sum(((x >> i) & 1) << x for x in range(2**n)) for i in range(n)]
        rows = [a & b for a in columns for b in columns if mutation != "span" or a != b]
        check(rank(rows) == n*(n+1)//2, "polar rank")
        rows.append((1 << (2**n))-1)
        check(rank(rows) == n*(n+1)//2 + 1 < 2**n and rank(rows+[1]) > rank(rows), "avoid")
    for d in range(1, 4):
        for selectors in (False, True):
            size = 2**(d+1)-2 if selectors else 2**d

            def tree_value(w):
                bits = iter((w >> i) & 1 for i in range(size))
                terms = [next(bits)*next(bits) for _ in range(2**(d-1))]
                while len(terms) > 1:
                    if selectors and mutation != "degree":
                        terms = [t*next(bits) for t in terms]
                    terms = [a*b for a, b in zip(terms[::2], terms[1::2])]
                return terms[0]

            check(anf_degree(map(tree_value, range(2**size))) == size, "parameter degree")
    tables = [[parity(m & x) for x in range(16)] for m in range(16)]
    hits = 0
    for a in tables:
        for b in tables:
            for c in tables:
                for bit in (0, 1):
                    hits += all((bit ^ u*v ^ w) == int(x == 15)
                                for x, (u, v, w) in enumerate(zip(a, b, c)))
    check(hits == 0, "dense image")
    print("Generators: 127 lengths, ranks n=3..9, 6 ANFs, 0 hits in 8192 descriptions")


def killer(x):
    a, b, c, d, e, f = [(x >> i) & 1 for i in range(6)]
    u = (1 ^ a ^ c ^ d ^ f) & (1 ^ a ^ b ^ e)
    v = (a ^ b) & d
    w = (1 ^ a ^ c ^ f) & (e ^ f ^ u ^ v)
    t = (d ^ f ^ u ^ v) & (c ^ e ^ f ^ v ^ w)
    y = (a ^ t, b ^ w, c ^ v, d ^ u, e ^ u ^ t, f ^ v ^ w)
    return sum(bit << i for i, bit in enumerate(y)), u + 2*v + 4*w + 8*t


def forcing(mutation):
    masks = [24, 36, 34, 17]
    if mutation == "wire":
        masks[-1] ^= 1
    shifts = [0] * 16
    for g in range(16):
        for i, mask in enumerate(masks):
            if g >> i & 1:
                shifts[g] ^= mask
    images = set()
    active = set()
    for x in range(64):
        y, g = killer(x)
        images.add(y)
        active.add(g)
        w = y
        for i in range(4):
            w ^= masks[i]*((g >> i) & 1)
        check(w == x == y ^ shifts[g], "wire recovery")
    check((len(images), len(active), len(set(shifts))) == (46, 14, 16), "branch counts")
    cover = [{y for y in range(64) if killer(y ^ c)[0] == y} for c in shifts]
    check(set.union(*cover) == images and sum(map(bool, cover)) == 14, "cover")
    minimum = next(k for k in range(1, 17)
                   if any(set.union(*part) == images for part in combinations(cover, k)))
    check(minimum == 11, "minimum cover")
    perm = list(range(64))
    Random(60606).shuffle(perm)
    if mutation == "permutation":
        perm.sort()
    source = (ROOT / "RhoFloor/Frontier/Track74Oracle.lean").read_text()
    table = source.split("let p : List Word := ", 1)[1].split("\n  p[", 1)[0]
    check(ast.literal_eval(table) == perm, "oracle data")
    counts = Counter(x ^ y for x, y in enumerate(perm))
    check(sum(max(v-2, 0) for v in counts.values()) == 8, "excess")
    check(sum(v for _, v in counts.most_common(16)) == 40, "opaque optimum")
    print("Opening: 46/46, 14 active, minimum cover 11, four replies, oracle 40/64")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--mutate", choices=MUTATIONS)
    parser.add_argument("--emit-audit", action="store_true")
    args = parser.parse_args()
    groups = sources(args.mutate)
    if args.emit_audit:
        emit_audit(groups)
        return
    tree = ast.parse(Path(__file__).read_text())
    definitions = {t.name for t in tree.body if isinstance(t, ast.FunctionDef)}
    loads = {t.id for t in ast.walk(tree) if isinstance(t, ast.Name) and isinstance(t.ctx, ast.Load)}
    check(not definitions - loads, f"unused functions {definitions - loads}")
    print(f"Stage 1 intact, 189 components, {len(definitions)} functions, 0 unused")
    quadratics(args.mutate)
    circuit_checks(args.mutate)
    arithmetic(args.mutate)
    walsh(args.mutate)
    viola(args.mutate)
    generators(args.mutate)
    forcing(args.mutate)
    print("PASS")


if __name__ == "__main__":
    main()
