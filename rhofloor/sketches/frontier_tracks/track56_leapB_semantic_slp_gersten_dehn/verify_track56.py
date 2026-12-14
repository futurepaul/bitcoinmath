#!/usr/bin/env python3
"""Track 56. Run with taskset -c 1 python3 -W error -B. Add --kernel to replay Lean."""
import ast
import hashlib
import itertools as it
import re
import subprocess
import sys
import tempfile
from collections import Counter, deque
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRONT = ROOT / "RhoFloor/Frontier"
STAGE1 = {
    "SKETCH.md": "cfc52a3ec31a8e8db4f8fb6dfa07a05172b3f19e54c0bc53543ed71348e039e4",
    "WISH_PROOFS.md": "b30ebe6d517531fc230649e5005041e28a0f6b061472080f347d3ac69602dd3d",
    "probe_track56.py": "59eb26d70af7168599d51be84a97cd2f32378f49402ad23d49d439b8b72c280a",
}
LEAN = {
    "Track56SlpDehnRetraction": "a0b9cf674781669926fca18e9e45d564cc7b23ab6085b2db74a8f8d04c4055bb",
    "Track56HydraTowerSlpDehn": "490f4f51c1ad3d53199bb67139c5eb9db4a583fd7314db408f5e258cb0366179",
    "Track56SemanticHolonomyHypercube": "aa6468a96adfa6499b25449eb60061f1bfa2e48cf76bec45326c5b90058ffe87",
    "Track56CircuitCurvatureAndRimWall": "f7e727952b6aed7d543294d76b4fd3c4151f8e5894d9139f6a1b3e68ac554433",
    "Track56": "b55059ba16862a0bbf56146e9edb365cda03ec697bd3990c6dc5927fafa2cfb2",
}
PUBLIC = dict(zip(LEAN, (178, 114, 100, 91, 1), strict=True))
BUILD_HASH = "8b97d9c94801434aa9e29a8eaf0fe173acb77d2b4365b61149cd90012cfedc16"
AUDIT_HASH = "07346283f187d3ae950b045626e68c6c11074ad0a80aa66d21a5641d3ccebd7d"
WRAP = "systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 "
STRICT = WRAP + "lake env lean -DwarningAsError=true "
ENUM = "import RhoFloor.Frontier.Track56\nimport Lean\nopen Lean in\nrun_cmd do\n  let env ← getEnv\n  for mod in env.header.moduleNames, data in env.header.moduleData do\n    if mod.toString.startsWith \"RhoFloor.Frontier.Track56\" then\n      for c in data.constants do\n        if !isPrivateName c.name && !c.name.isInternal then\n          IO.println s!\"{mod} {c.name}\""
PRE = "import RhoFloor.Frontier.Track56\nimport Lean\nset_option format.width 240\nopen Lean in\nmacro \"auditGenerated \" s:str : command => `(#print axioms $(mkIdent s.getString.toName))\n"
ALIGN = "import RhoFloor.Frontier.Track56\nimport Lean\nopen Lean Meta Elab Command in\nrun_cmd do\n  let expected : Array Name := #[$NAMES]\n  liftTermElabM do\n    let mut t := (← getConstInfo ``RhoFloor.Track56.track56_master_capstone).type\n    for i in [:expected.size] do\n      let name := expected[i]!\n      let mut conjunct := t\n      if i + 1 < expected.size then\n        unless t.isAppOfArity ``And 2 do throwError \"missing conjunct at {i}\"\n        conjunct := t.getAppArgs[0]!\n        t := t.getAppArgs[1]!\n      unless ← isDefEq conjunct (← getConstInfo name).type do\n        throwError \"type mismatch at {name}\"\n    IO.println s!\"capstone alignment: {expected.size}/{expected.size} definitionally equal\"\n"
DECL = re.compile(r"^(?:@\[[^]]*\] )?(private )?(theorem|def|abbrev|structure|inductive|instance) +([\w.']*)")
BAD = re.compile(r"sorry|admit|axiom|native_decide|unsafe|implemented_by|extern |maxHeartbeats|maxRecDepth|linter\.", re.I)


def mul(*words):
    result = []
    for s in it.chain.from_iterable(words):
        if result and result[-1] == -s:
            result.pop()
        else:
            result.append(s)
    return tuple(result)


def inv(w):
    return tuple(-i for i in w[::-1])


def shift(g, w):
    return mul(g, w, inv(g))


def comm(a, b):
    return mul(shift(a, b), inv(b))


def heisenberg(m):
    x, y, z = (1,), (2,), (3,)
    words = [x, y, z]
    log = []
    rels = (mul(comm(x, y), inv(z)), comm(x, z), comm(y, z))

    def cat(a, b):
        assert a in words and b in words
        words.append(mul(a, b))
        return words[-1]

    def emit(w, area, depth):
        assert area <= 2**depth <= 2**len(log)
        log.append((w, area, depth))
        return log[-1]

    def lift(g, p):
        assert g in words and p in log
        return emit(shift(g, p[0]), *p[1:])

    def times(p, q):
        assert p in log and q in log
        return emit(mul(p[0], q[0]), p[1]+q[1], max(p[2], q[2])+1)

    def rev(p):
        assert p in log
        return emit(inv(p[0]), *p[1:])

    def diagonal(v, w, p):
        u = times(lift(v, p), p)
        return times(u, lift(w, u))

    for a, h in ((x, m), (y, m), (z, 2*m)):
        for _ in range(h):
            a = cat(a, a)
    words.extend(inv(x*(2**k)) for k in range(m+1))
    p, left, right = [emit(w, 1, 0) for w in rels]
    end = left
    for j in range(m):
        end = times(lift(x*(2**j), end), end)
    for j in range(2*m):
        end = times(end, lift(z*(2**j), end))
        right = times(right, lift(z*(2**j), right))
        if j == m-1:
            mid = right
    for j in range(m):
        a, b = x*(2**j), z*(2**j)
        p = times(times(lift(a, p), lift(cat(cat(a, b), inv(a)), p)), left)
        if j+1 < m:
            left = diagonal(a, b, left)
    for j in range(m):
        a, b = y*(2**j), z*(2**(m+j))
        p = times(times(p, lift(cat(b, a), p)), lift(b, mid))
        if j+1 < m:
            mid = diagonal(a, b, mid)
    r = 2**m
    out = times(times(p, rev(end)), lift(x*r, rev(p)))
    target = comm(comm(x*r, y*r), x*r)
    assert out[0] == target != comm(comm(x*r, y*r), y*r)
    assert (len(log), len(words), out[1]) == (26*m, 8*m+4, 3*r**3)

    def beta(w, state):
        a, b, u = state
        fee = 0
        for s in w:
            if abs(s) == 1:
                fee += u if s > 0 else -u-b
                a, u = a+s, u-s*b
            elif abs(s) == 2:
                b += s//2
            else:
                u += s//3
        assert (a, b, u) == state
        return fee

    assert beta(target, (0, 0, 0)) == 8**m > 2**(3*m-1)
    assert all(abs(beta(w, g)) <= 1 for w in rels for g in it.product(range(-1, 2), repeat=3))


def bs():
    def walk(word, s=Fraction(0), t=0):
        edges = Counter()
        fee = 0
        for a in word:
            d = 1 if a > 0 else -1
            if abs(a) == 1:
                base = s if d > 0 else s-Fraction(2)**t
                if t > 0 and base.denominator == 1:
                    fee += d * (-1 if base.numerator % 2 else 1) * (2**t-1)
                edges[base, t, 1] += d
                s += d * Fraction(2)**t
            else:
                edges[s, min(t, t+d), 2] += d
                t += d
        return (s, t), fee, edges

    rel = (2, 1, -2, -1, -1)
    vals = set()
    for s, t in it.product((Fraction(i, 4) for i in range(-12, 13)), range(-3, 7)):
        end, f, _ = walk(rel, s, t)
        assert end == (s, t)
        vals.add(f)
    assert vals == {-1, 0, 1} and walk(rel[:-1])[0] != (0, 0)
    for n in range(10):
        w = comm(shift((2,)*n, (1,)), (1,))
        end, f, target = walk(w)
        sheets = Counter()
        for t in range(n):
            for a in range(0, 2**n, 2**(t+1)):
                sheets.update(walk(rel, Fraction(a), t)[2])
                sheets.subtract(walk(rel, Fraction(a+1), t)[2])
        assert end == (0, 0) and sheets == target and f == 2*(2**n-1)


def extension():
    x, y, z = (1,), (2,), (3,)
    images = {1: x, 2: y}
    compiled = [x, y]

    def translate(w):
        return mul(*(images[i] if i > 0 else inv(images[-i]) for i in w))

    defs = []
    for j in range(3, 14):
        v = 1 if j == 3 else j-1
        images[j] = translate((v, v))
        defs.append((j, -v, -v))
        compiled.append(images[j])
        assert translate(defs[-1]) == () and translate(defs[-1][:-1])
    assert len(images[13]) == 2048 and len(compiled) == 13
    r = comm(x, y)
    program = [r, None, None, defs[0], None, None, None, None, defs[-1], None, None, None]
    ops = {1: ("@", x, 0), 2: ("*", 1, 0), 4: ("-", 3), 5: ("@", y, 4), 6: ("*", 3, 2),
           7: ("*", 6, 5), 9: ("@", (13,), 8), 10: ("-", 9), 11: ("*", 9, 10)}
    out = []
    kept = 0
    for i, w in enumerate(program):
        if w is not None:
            v = translate(w)
            assert (not v) == (w in defs)
            kept += bool(v)
        else:
            op, *args = ops[i]
            if op == "*":
                a, b = args
                w, v = mul(program[a], program[b]), mul(out[a], out[b])
                kept += bool(out[a] and out[b])
            elif op == "-":
                w, v = inv(program[args[0]]), inv(out[args[0]])
                kept += bool(v)
            else:
                g, a = args
                w, v = shift(g, program[a]), shift(translate(g), out[a])
                kept += bool(out[a])
            program[i] = w
            assert translate(w) == v
        out.append(v)
    assert program[7] == comm(z, y) and out[7] == comm(x*2, y)
    assert not out[-1] and kept == 3 < len(program)-2
    assert translate(mul(r, defs[-1])) == r != translate(mul(r, defs[-1][:-1]))


def hydra():
    # Alphabet shift by one so an integer's sign always records orientation.
    pos = {1: (1,), 2: (2,)}
    neg = dict(pos)
    for i in range(3, 7):
        pos[i] = (i, i-1)
        neg[i] = (i,) + inv(neg[i-1])

    def apply(w, sub):
        return mul(*(sub[i] if i > 0 else inv(sub[-i]) for i in w))

    def reduced(k, depth):
        row = [()]
        for _ in range(depth):
            row = [w+(i,) for w in row for i in range(-k, k+1)
                   if i and (not w or w[-1] != -i)]
            yield from row

    checked = 0
    for w in reduced(6, 5):
        v = apply(w, neg)
        assert apply(v, pos) == w == apply(apply(w, pos), neg)
        j, r = -w[0], 0
        if j > 1:
            while r+1 < len(w) and w[r+1] == -j-r-1:
                r += 1
        prediction = -j-1 if r % 2 else (j-1 if j >= 3 else w[0])
        assert v[0] == prediction
        checked += 1
    assert checked == 193260 and apply((-2, -3), neg)[0] != -2

    def act(a, u):
        if abs(a) == 1:
            return mul((a,), u)
        if a > 0:
            return mul((a,), apply(u, neg))
        return apply(mul((a,), u), pos)

    def bucket(w):
        if not w or w[0] >= -1:
            return w[0] if w else None
        t = apply(w, neg)[0]
        return t if t < 0 else None

    for w in reduced(4, 4):
        u = ()
        for a in reversed(w):
            u = act(a, u)
            assert bucket(u) == a
    assert act(3, act(-3, ())) == ()

    def dist(u, height):
        for k in range(201):
            if not u:
                return k if not height else 0
            a = bucket(u)
            if a is None:
                return 0
            u = act(-a, u)
            if abs(a) > 1:
                height -= 1 if a > 0 else -1
        raise AssertionError("distance decoder did not terminate")

    def phi(w, start=((), 0)):
        u, height = start
        value = 0
        for a in w:
            if abs(a) == 6:
                value += (1 if a > 0 else -1)*dist(u, height)
            elif abs(a) == 5:
                height += 1 if a > 0 else -1
            else:
                v = (a,)
                for _ in range(abs(height)):
                    v = apply(v, neg if height > 0 else pos)
                u = mul(u, v)
        return (u, height), value

    t, s = (5,), (6,)
    assert phi(s) == (((), 0), 0)
    assert phi(s, ((3,), 0)) == (((3,), 0), 0)
    assert phi(s, ((3,), 1)) == (((3,), 1), 1)
    rels = [comm(t, (i,)) for i in (1, 2)] + [mul(shift(inv(t), (i,)), inv(pos[i])) for i in (3, 4)]
    rels += [comm(s, g) for g in ((1,), (2, 5), (3, 5), (4, 5))]
    assert len(set(rels)) == 8
    values = set()
    for g in [((), 0), ((), 1), ((3,), 0), ((1,), 0), ((3,), 1), ((-1,), 0), ((4,), 1)]:
        for r in rels:
            end, f = phi(r, g)
            assert end == g
            values.add(f)
    assert values == {-1, 0, 1}
    assert phi(rels[2][:-1])[0] != ((), 0)
    seq = [0]
    for _ in range(4):
        seq.append(3*(1 << seq[-1])-2)
    assert seq == [0, 1, 4, 46, 211106232532990]
    for n in (1, 2, 3):
        u = (4,)*n
        output = []
        while u:
            output.append(u[0])
            u = apply(u[1:], pos)
        assert len(output) == seq[n] and 1 not in output
        built = mul(*((i, 5) for i in output))
        assert phi(built)[0] == ((4,)*n, seq[n])
        middle = shift((4,)*n, (1,))
        assert phi(shift(built, (1,))) == phi(middle)
        w = comm(s, middle)
        assert len(w) == 4*n+4 and phi(w) == (((), 0), -2*seq[n]-1)
    bounds = [1+(2*x).bit_length() for x in seq[1:]]
    assert bounds[0] == 3 < seq[0]+4
    assert bounds[1:] == [seq[i]+4 for i in (1, 2, 3)]
    assert seq[4]+4 == 211106232532994


def cone():
    group = tuple(it.permutations(range(3)))
    a, b = (1, 0, 2), (0, 2, 1)

    def solutions(edges):
        return sum(all(tuple(h[t][i] for i in e) == h[(t+1) % 4]
                       for t, e in enumerate(edges)) for h in it.product(group, repeat=4))

    assert (solutions((a, b, a, b)), solutions((a, a, a, a))) == (0, 6)


def reduce_mask(w, basis):
    while w and w.bit_length() in basis:
        w ^= basis[w.bit_length()]
    return w


def span(rows):
    basis = {}
    for r in rows:
        v = reduce_mask(r, basis)
        if v:
            basis[v.bit_length()] = v
    return basis


def cube(d, missing, count):
    n = 2**d

    def edge(x, i):
        return 1 << (d*(x & ~(1 << i))+i)

    def path(x, y, reverse=False):
        z = 0
        for i in sorted(range(d), reverse=reverse):
            if (x ^ y) >> i & 1:
                z ^= edge(x, i)
                x ^= 1 << i
        return z

    cups = {(i, j): sum(edge(x, i) for x in range(n) if not (x >> i & 1) and x >> j & 1)
            for i, j in missing}
    rows = []
    for i, j in it.combinations(range(d), 2):
        for x in range(n):
            if x & ((1 << i) | (1 << j)):
                continue
            face = edge(x, i) ^ edge(x, j) ^ edge(x ^ (1 << i), j) ^ edge(x ^ (1 << j), i)
            for pair, mask in cups.items():
                assert (face & mask).bit_count() % 2 == (pair == (i, j))
            if (i, j) not in missing:
                rows.append(face)
    basis = span(rows)
    outside = detected = reverse_failures = 0
    for o, u, v in it.product(range(n), repeat=3):
        z = path(o, u) ^ path(u, v) ^ path(v, o)
        bad = bool(reduce_mask(z, basis))
        outside += bad
        a, b = o ^ u, o ^ v
        hit = False
        for (i, j), mask in cups.items():
            q = ((((a ^ b) >> i) & (a >> j)) ^ ((b >> i) & (b >> j))) & 1
            assert (z & mask).bit_count() % 2 == q
            hit |= bool(q)
            if d == 2:
                rev = path(o, u, True) ^ path(u, v, True) ^ path(v, o, True)
                reverse_failures += (rev & mask).bit_count() % 2 != q
        assert not hit or bad
        detected += hit
    assert outside == count
    if len({v for pair in missing for v in pair}) == 2*len(missing):
        assert detected*8**len(missing) == n**3*(8**len(missing)-5**len(missing))
    if d == 2 and missing:
        assert reverse_failures > 0
    if d == 4 and len(missing) == 2:
        assert detected == outside == 2496


def circuits():
    def potential(rows):
        n = len(rows)
        return sum(len(span(x >> r for x in rows[:r])) +
                   len(span(x & ((1 << r)-1) for x in rows[r:])) for r in range(1, n))

    def cnot(rows, i, j):
        out = list(rows)
        out[i] ^= rows[j]
        return out

    for n in range(1, 21):
        identity = [1 << j for j in range(n)]
        rows = [(2**(i+1)-1) << (n-1-i) for i in range(n)]
        assert len(span(rows)) == n and potential(rows) == 2*(n*n//4)
        assert potential(identity) == 0
        for i, j in it.permutations(range(n), 2):
            if abs(i-j) == 1:
                assert abs(potential(cnot(rows, i, j))-potential(rows)) <= 1
            if n <= 8:
                for k in set(range(n)) - {i, j}:
                    v = identity
                    for a, b in [(j, k), (i, j)]*2:
                        v = cnot(v, a, b)
                    assert v == cnot(identity, i, k) != identity
        if n >= 3:
            assert potential(cnot(identity, n-1, 0)) == n-1 > 1
    for rows in it.product(range(8), repeat=3):
        for i, j in ((0, 1), (1, 0), (1, 2), (2, 1)):
            assert abs(potential(cnot(rows, i, j))-potential(rows)) <= 1

    def flip(x, i, j, k):
        return x ^ (((x >> j) & (x >> k) & 1) << i)

    for n in range(5, 10):
        changed = 0
        for x in range(2**n):
            y = x
            for gate in [(1, 3, 4), (0, 1, 2)]*2:
                y = flip(y, *gate)
            assert y == x ^ int((x & 28) == 28)
            changed += y != x
        assert changed == 2**(n-3) != 0


def walls():
    edges = {}

    def edge(a, b):
        return 0 if a == b else 1 << edges.setdefault(tuple(sorted((a, b))), len(edges))

    def path(a, b):
        c = b[0], a[1]
        return edge(a, c) ^ edge(c, b)

    vertices = list(it.product(range(4), repeat=2))
    faces = set()
    for (a, b), (c, d) in it.product(it.combinations(range(4), 2), repeat=2):
        faces.add(path((a, c), (b, d)) ^ path((b, d), (a, c)))
    basis = span(faces)
    counts = Counter()
    for a, b, c in it.product(vertices, repeat=3):
        z = path(a, b) ^ path(b, c) ^ path(c, a)
        if not reduce_mask(z, basis):
            assert not z or z in faces
            counts[z] += 1
    assert len(faces) == 36 and sum(counts.values()) == 1600 < 4096
    assert {counts[f] for f in faces} == {24} and Fraction(24, 16**2) == Fraction(3, 32)

    def girth(stride):
        adj = {i: set() for i in range(16)}
        for i in range(8):
            for u, v in ((i, (i+1) % 8), (i+8, 8+(i+stride) % 8), (i, i+8)):
                adj[u].add(v)
                adj[v].add(u)
        assert all(len(xs) == 3 for xs in adj.values())
        result = 17
        for origin in adj:
            q, dist, prev = deque([origin]), {origin: 0}, {origin: None}
            while q:
                u = q.popleft()
                for v in adj[u]:
                    if v not in dist:
                        q.append(v)
                        dist[v], prev[v] = dist[u]+1, u
                    elif v != prev[u]:
                        result = min(result, dist[v]+dist[u]+1)
        return result

    assert (girth(3), girth(1)) == (6, 4)


def witnesses():
    for m in range(1, 8):
        heisenberg(m)
    bs()
    extension()
    hydra()
    cone()
    cube(2, [], 0)
    cube(2, [(0, 1)], 24)
    cube(3, [(0, 2)], 192)
    cube(4, [(0, 2), (1, 3)], 2496)
    cube(4, [(0, 2), (0, 3), (1, 3)], 2880)
    circuits()
    walls()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def inventory():
    for name, expected in STAGE1.items():
        assert digest((HERE/name).read_bytes()) == expected, name
    lines = ["| Module | Lines | Source | Public source | Theorems | Audited | SHA-256 |",
             "| --- | ---: | ---: | ---: | ---: | ---: | --- |"]
    index, names, anchors = [], [], {}
    for stem, expected in LEAN.items():
        raw = (FRONT/(stem+".lean")).read_bytes()
        assert digest(raw) == expected and not BAD.search(raw.decode()), stem
        source = raw.decode().splitlines()
        assert len(source) < 1500 and raw.endswith(b"\n")
        total = public = thm = 0
        index.append("### "+stem+"\n")
        for n, line in enumerate(source, 1):
            match = DECL.match(line)
            if not match:
                continue
            total += 1
            private, kind, name = match.groups()
            public += not private
            if private or kind != "theorem":
                continue
            thm += 1
            if name.startswith("sound_"):
                name = "SemanticHolonomyGraph."+name
            assert name not in anchors
            anchors[name] = f"../../../RhoFloor/Frontier/{stem}.lean#L{n}"
            index.append(f"- [`{name}`]({anchors[name]})")
            if stem != "Track56":
                names.append(name)
        index.append("")
        lines.append(f"| {stem} | {len(source)} | {total} | {public} | {thm} | {PUBLIC[stem]} | `{expected}` |")
    umbrella = "\n".join(source)
    assert re.findall(r"type_of% \(@([\w.']+)\)", umbrella) == names
    assert re.findall(r"@([\w.']+)", umbrella.split(" :=\n  ⟨")[1]) == names
    assert len(names) == 87 and len(anchors) == 88
    return "\n".join(lines), "\n".join(index), names, anchors


def audit_records(audit, anchors):
    assert digest(audit.encode()) == AUDIT_HASH
    records = []
    for line in audit.replace(",\n ", ", ").splitlines():
        match = re.fullmatch(r"'([^']+(?:'[^']*)*)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])", line)
        assert match, line
        name, raw = match.groups()
        deps = set(raw.split(", ")) if raw else set()
        assert deps <= {"propext", "Classical.choice", "Quot.sound"}, line
        records.append((name, deps))
    assert len(records) == len(dict(records)) == sum(PUBLIC.values())
    assert all("RhoFloor.Track56."+x in dict(records) for x in anchors)
    assert Counter(len(d) for _, d in records) == {0: 114, 1: 64, 2: 156, 3: 150}
    return [name for name, _ in records]


def check_artifacts():
    table, index, names, anchors = inventory()
    status = (HERE/"TRACK56_LEAN_STATUS.md").read_text()
    assert table in status and index in status
    for doc in ("BRIEF.md", "PROOF_DRAFT.md", "TRACK56_LEAN_STATUS.md"):
        text = (HERE/doc).read_text()
        links = re.findall(r"\[`([\w.']+)`\]\(([^)]+#L\d+)\)", text)
        assert len(links) == text.count("#L") > 0, doc
        assert all(anchors.get(k) == path for k, path in links), doc
        if doc != "TRACK56_LEAN_STATUS.md":
            assert "WL56-B1" in text and "WL56-B2" in text and "open" in text.lower()
    for f in [HERE/x for x in ("BRIEF.md", "PROOF_DRAFT.md", "TRACK56_LEAN_STATUS.md", "verify_track56.py")] + [
            FRONT/(x+".lean") for x in LEAN]:
        assert "file:"+"//" not in f.read_text().lower()
    blocks = re.findall(r"^```text\n(.*?)^```$", status, re.S | re.M)
    build, audit, verifier = blocks
    assert digest(build.encode()) == BUILD_HASH
    commands = [WRAP+"lake env lean --version", WRAP+"lake build "+" ".join(
        "RhoFloor.Frontier."+x for x in LEAN)]
    commands += [STRICT+"RhoFloor/Frontier/"+x+".lean" for x in LEAN]
    commands.append(STRICT+"/tmp/Track56Alignment.lean")
    assert re.findall(r"^\$ (.+)$", build, re.M) == commands
    assert build.count("exit 0\n") == len(commands)
    assert "Lean (version 4.36.0" in build and "Build completed successfully" in build
    assert "87/87 definitionally equal" in build and not re.search(r"warning:|error:", build, re.I)
    records = audit_records(audit, anchors)
    return commands, names, records, audit, verifier


def replay(commands, names, records, audit):
    def run(cmd):
        p = subprocess.run(cmd.split(), cwd=ROOT, check=True, capture_output=True, text=True)
        assert not re.search(r"warning:|error:", p.stdout+p.stderr, re.I)
        return p.stdout

    for cmd in commands[:-1]:
        run(cmd)
    with tempfile.TemporaryDirectory(prefix="track56-") as folder:
        def lean(name, text):
            path = Path(folder)/(name+".lean")
            path.write_text(text)
            return run(STRICT+str(path))

        expected = ",\n    ".join("``RhoFloor.Track56."+x for x in names)
        assert lean("Alignment", ALIGN.replace("$NAMES", expected)) == (
            "capstone alignment: 87/87 definitionally equal\n")
        pairs = [line.split() for line in sorted(lean("Names", ENUM).splitlines())]
        assert Counter(m.split(".")[-1] for m, _ in pairs) == PUBLIC
        assert [name for _, name in pairs] == records
        script = PRE+"".join(('auditGenerated "'+x+'"' if ".match_" in x else "#print axioms "+x)
                             +"\n" for x in records)
        assert lean("Audit", script) == audit


REPORT = """Track 56 independent verification
PASS  3 provenance hashes, 5 module hashes, sizes, source inventory and anchor targets
PASS  87 capstone types and terms, 484 public declaration reports, allowed dependencies only
PASS  wrapped build, alignment, full audit and verifier transcripts
PASS  Heisenberg programs m=1..7, area doubling, cubic cochain, two sheets in BS(1,2) n=0..9
PASS  depth-11 retraction, signed cells, register sharing and deletion
PASS  193260 reduced prefix cases, 3200 ping-pong words, 8 relators, Hydra lengths and costs
PASS  1296 spoke assignments per cycle, five cube complexes including 2496/4096
PASS  adjacent cuts through N=20, all binary 3x3 matrices, gate commutators and controls
PASS  36 squares used 24 times each, GP(8,3) girth 6, GP(8,1) girth 4
PASS  negative controls, forbidden text, URL scan, no unused top-level helpers
"""


def main():
    if not __debug__:
        raise RuntimeError("Run without optimization so all assertions execute")
    assert sys.argv[1:] in ([], ["--kernel"])
    tree = ast.parse(Path(__file__).read_text())
    helpers = {node.name for node in tree.body if isinstance(node, ast.FunctionDef)}
    calls = {node.func.id for node in ast.walk(tree)
             if isinstance(node, ast.Call) and isinstance(node.func, ast.Name)}
    assert not helpers-calls, helpers-calls
    commands, names, records, audit, verifier = check_artifacts()
    assert verifier == REPORT
    witnesses()
    if sys.argv[1:]:
        replay(commands, names, records, audit)
    print(REPORT, end="")


if __name__ == "__main__":
    main()
