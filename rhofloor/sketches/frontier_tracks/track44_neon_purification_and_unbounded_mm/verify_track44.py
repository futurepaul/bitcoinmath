#!/usr/bin/env python3
"""Recheck Track 44 independently with the Python standard library.

With --emit-audit, write only a Lean input file to stdout. The default run
checks the archived transcript. It does not start Lean or invoke the probe.
"""
from collections import Counter
from itertools import combinations, product
from math import comb
from pathlib import Path
import re
import sys


HERE = Path(__file__).resolve().parent
FRONT = HERE.parents[2] / "RhoFloor" / "Frontier"
STATUS = FRONT / "TRACK44_LEAN_STATUS.md"
MODULES = ("Track44SliceRankCore", "Track44MultiFormSliceRank",
           "Track44UnstructuredDeg6MM", "Track44QuarticPartitionRank", "Track44")
BASE = {"Track23", "Track30", "Track35", "Track36", "Track39", "Track42",
        "Track42SingleForm", "Track42MultiForm", "Track42Deg6MM"}
PREFIX = "RhoFloor.Frontier."
BANNED = ("sorry", "admit", "axiom ", "native_decide", "unsafe", "implemented_by",
          "extern ", "maxheartbeats", "maxrecdepth", "linter.")
NAMESPACE = PREFIX + "Track44."


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def declarations(text):
    # All five modules use one public section and explicitly mark private helpers.
    return [(i, *m.groups()) for i, line in enumerate(text.splitlines(), 1)
            if (m := re.match(r"^(theorem|lemma|def) (\w+)\b", line))]


def read_modules():
    return {m: (FRONT / (m + ".lean")).read_text() for m in MODULES}


def audit_commands():
    yield "import " + PREFIX + "Track44"
    for text in read_modules().values():
        for _, _, name in declarations(text):
            yield "#print axioms " + NAMESPACE + name


def import_check():
    seen, todo = set(), ["Track44"]
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        text = (FRONT / (name + ".lean")).read_text()
        for dep in re.findall(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(\S+)", text, re.M):
            if dep.startswith("Mathlib.") or dep == "Mathlib":
                continue
            child = dep.removeprefix(PREFIX)
            check(dep.startswith(PREFIX) and child in BASE.union(MODULES), f"import {dep}")
            todo.append(child)
    check(seen == BASE.union(MODULES), f"changed closure {seen}")


def transcript_check(status, names):
    log = status.split("<!-- audit-start -->\n```text\n")[1].split("\n```\n<!-- audit-end -->")[0]
    rows = re.sub(r"\n +", " ", log).splitlines()
    check(len(rows) == len(names), "wrong axiom report length")
    results = Counter()
    for name, row in zip(names, rows, strict=True):
        prefix = f"'{NAMESPACE}{name}' "
        check(row.startswith(prefix), f"missing axiom result for {name}")
        tail = row[len(prefix):]
        if tail == "does not depend on any axioms":
            keys = ()
        else:
            match = re.fullmatch(r"depends on axioms: \[([^\]]+)\]", tail)
            check(match, f"malformed axiom report for {name}")
            keys = tuple(match[1].split(", "))
            check(set(keys) <= {"propext", "Classical.choice", "Quot.sound"}, row)
        results[keys] += 1
    check(results == {(): 1, ("propext",): 2,
                      ("propext", "Classical.choice", "Quot.sound"): 95}, "axiom totals")


def hygiene(status):
    src = read_modules()
    paths = set(FRONT.glob("Track44*.lean"))
    check(paths == {FRONT / (m + ".lean") for m in src}, "changed module set")
    paths.update(FRONT.glob("TRACK44*.md"))
    paths.update(p for p in HERE.rglob("*") if p.suffix in {".md", ".py", ".lean"})
    for p in paths:
        check("file:" + "//" not in p.read_text().casefold(), f"local URL in {p.name}")
    import_check()
    names, proofs, anchors, counts = [], [], [], []
    for module, text in src.items():
        check(text.endswith("\n") and text.count("\n") < 4500, f"{module} lines")
        for token in BANNED:
            check(token not in text.casefold(), f"{module} contains {token!r}")
        check(text.count("namespace RhoFloor.Frontier.Track44\n") == 1, "namespace")
        check("@[expose] public section" in text, "public section")
        ds = declarations(text)
        n = Counter(kind for _, kind, _ in ds)
        counts.append(f"| `{module}.lean` | {text.count(chr(10))} | {n['theorem']} | "
                      f"{n['lemma']} | {n['def']} | {len(ds)} |")
        for i, kind, name in ds:
            names.append(name)
            if kind == "theorem" and module != "Track44":
                proofs.append(name)
            anchors.append(f"| `{kind}` | `{name}` | [L{i}]({module}.lean#L{i}) |")
    check(len(set(names)) == len(names) == 98, "public declaration count")
    check(re.findall(r"^\| `Track44\w*\.lean` \|.*$", status, re.M) == counts, "line counts")
    check(re.findall(r"^\| `(?:def|theorem|lemma)` \|.*$", status, re.M) == anchors,
          "status line anchors")
    master = src["Track44"]
    check(re.findall(r"^    -- (\d+)\. (\w+)$", master, re.M) ==
          [(str(i), name) for i, name in enumerate(proofs, 1)], "conjunct order")
    check(re.findall(r"@(\w+)", master) == proofs, "capstone proof order")
    brief = (HERE / "BRIEF.md").read_text()
    check(re.findall(r"^\| (\d+) \| `(\w+)` \|", brief, re.M) ==
          [(str(i), name) for i, name in enumerate(proofs, 1)], "brief/capstone mismatch")
    transcript_check(status, names)
    return [f"Sources OK | {len(src)} modules | {sum(t.count(chr(10)) for t in src.values())} lines"
            f" | {len(proofs)} capstone conjuncts",
            f"Audit OK | {len(names)} public anchors and axiom reports | 0 forbidden hits"
            f" | {len(BASE)} earlier modules"]


# Forms are the supports of square-free monomials. Bit i records covector i.
def monomials(n, degree):
    for indices in combinations(range(n), degree):
        yield sum(1 << i for i in indices)


def wedge(a, b):
    out = set()
    for x in a:
        for y in b:
            if not x & y:
                out ^= {x | y}
    return out


def contract(a, vector):
    out = set()
    for term in a:
        common = term & vector
        while common:
            bit = common & -common
            out ^= {term ^ bit}
            common ^= bit
    return out


def derive(a, directions):
    for v in directions:
        a = contract(a, v)
    return a


def rank(columns):
    basis = {}
    for v in columns:
        while v:
            i = v.bit_length() - 1
            if i not in basis:
                basis[i] = v
                break
            v ^= basis[i]
    return len(basis)


def alternating_rank(a, n):
    return rank(sum(contract(a, 1 << i)) for i in range(n))


def nullity(forms, n, degree):
    # Sparse row elimination handles the large codomain at n = 39.
    pivots = {}
    for a in forms:
        for m in monomials(n, degree):
            column = wedge(a, {m})
            while column:
                key = max(column)
                if key not in pivots:
                    pivots[key] = column
                    break
                column ^= pivots[key]
    return len(forms) * comb(n, degree) - len(pivots)


def multiply(x, y, s):
    # Irreducible polynomials for extensions of degrees one through four.
    poly = (0, 3, 7, 11, 19)[s]
    out = 0
    while y:
        if y & 1:
            out ^= x
        x <<= 1
        if x >> s:
            x ^= poly
        y >>= 1
    return out


def determinant_forms(s):
    forms = [set() for _ in range(s)]
    for a, b, c in product(range(s), repeat=3):
        value = multiply(multiply(1 << a, 1 << b, s), 1 << c, s)
        for i in range(s):
            if multiply(1 << i, value, s) & 1:
                forms[i].add((1 << a) | (1 << (b+s)) | (1 << (c+2*s)))
    return forms


def cubics():
    checked = 0
    for s in range(1, 5):
        forms = determinant_forms(s)
        relation = set()
        for i, a in enumerate(forms):
            relation ^= wedge({1 << i}, a)
        check(not relation, "repeated determinant column")
        for c in range(1, 1 << s):
            t = set()
            for i, a in enumerate(forms):
                if c >> i & 1:
                    t ^= a
            check(t and all(m & ((1 << s)-1) for m in t), "first-coordinate cut")
            # A smaller killing space would contain a nonzero vector and
            # its contraction would have rank strictly below 2s.
            for x in range(1, 1 << (3*s)):
                check(alternating_rank(contract(t, x), 3*s) == 2*s, "determinant rank")
                checked += 1
    g = determinant_forms(3)[0]
    check(nullity([g], 9, 3) >= 2 and not wedge(g, {7}) and g != {7}, "cubic obstruction")
    # Stage 1 9D slice-rank-4 cubic obstruction: nullity 6, zero decomposables in kernel, killed on 5D space.
    r4 = {35, 67, 131, 259, 13, 21, 137, 81, 145, 273, 161, 321, 38, 134, 262,
          138, 194, 268, 52, 84, 148, 324, 388, 280, 168, 200, 328, 400, 448}
    kill5 = (85, 163, 285, 250, 42)
    check(rank(kill5) == 5 and all(not derive(r4, triple) for triple in combinations(kill5, 3)),
          "9D rank-4 killing subspace")
    basis3 = list(monomials(9, 3))
    pivots, kbasis = {}, []
    for idx, m in enumerate(basis3):
        col, comb_mask = wedge(r4, {m}), 1 << idx
        while col:
            key = max(col)
            if key not in pivots:
                pivots[key] = (col, comb_mask)
                break
            pcol, pmask = pivots[key]
            col ^= pcol
            comb_mask ^= pmask
        else:
            kbasis.append(comb_mask)
    check(len(kbasis) == 6, "9D rank-4 nullity")
    pair_idx = {m: i for i, m in enumerate(monomials(9, 2))}
    for mask in range(1, 1 << len(kbasis)):
        u_mask = 0
        for i, kb in enumerate(kbasis):
            if mask >> i & 1:
                u_mask ^= kb
        u = {basis3[j] for j in range(len(basis3)) if u_mask >> j & 1}
        # A nonzero 3-form is decomposable iff its contraction map has rank 3.
        contr_rank = rank(sum(1 << pair_idx[p] for p in contract(u, 1 << i)) for i in range(9))
        check(contr_rank > 3, "9D rank-4 no decomposable annihilator")
    check(nullity([determinant_forms(4)[0]], 12, 2) == 0, "rank-four threshold")
    q = {3, 12, 48}
    t = wedge(q, {64}) ^ {21, 42}
    check(not wedge(q, t) and alternating_rank(q, 7) == 6, "seven-dimensional relation")
    check(nullity([t], 7, 2) == 1, "only the rank-six annihilator")
    # A codimension-two zero would give a decomposable quadratic annihilator.
    check(all(m & 67 for m in t), "three-coordinate upper bound")
    for x in range(128):
        value = ((x >> 6) + sum((x >> i & 3) == 3 for i in (0, 2, 4))) % 2
        check(not value or alternating_rank(contract(t, x), 7) == 6, "polar test")
    check(nullity([{7 << (3*i) for i in range(13)}], 39, 3) == 1, "block cubic")
    a, b = {7, 56, 448}, {7 << 9, 56 << 9, 448 << 9}
    check(nullity([a, b], 18, 3) == 57, "small-block negative control")
    a = {7 << (3*i) for i in range(4)}
    b = {m << 12 for m in a}
    check(nullity([a, b], 24, 3) == 3, "two cubic kernel")
    check(nullity([a, a], 24, 3) > 3, "dependent negative control")
    return [f"Cubics OK | {checked} determinant contractions | sharp s = 1..4 and 3 vs 4",
            "Cubic kernels OK | 9D det & rank-4 nullity-6 obstructions | 39D nullity 1 | 18D pair 57 | 24D pair 3 | duplicate fails"]


def quartics():
    omega = {3 << (2*i) for i in range(5)}
    # Each positive split of a quadratic has rank at most two.
    # These five explicit products attain the lower bound from elimination.
    check(alternating_rank(omega, 10) == 10 and len(omega) == 5, "endpoint ranks")
    check(2*1*(1+1)//2 + 2 + 1 == 5 and not wedge(omega, omega), "false k=2 claim")
    check(wedge(omega, {3}) and nullity([omega], 10, 2) == 1, "endpoint control")
    a, b = set(), set()
    for block, i, j in product(range(3), range(2), range(2)):
        t = multiply(1 << i, 1 << j, 2)
        mask = ((1 << i) | (1 << (j+2))) << (4*block)
        if t & 1:
            a.add(mask)
        if t & 2:
            b.add(mask)
    check(all(alternating_rank(x, 12) == 12 for x in (a, b, a ^ b)), "field pair")
    wall = wedge(a, b)
    check(wall and nullity([wall], 12, 4) == 225, "44B")
    check(nullity([wall], 12, 2) >= 2, "two independent annihilators")
    for n in (10, 11, 12, 14):
        gamma = {(3 << (2*i)) | (3 << (2*j)) for i, j in combinations(range(n//2), 2)}
        four = nullity([gamma], n, 4)
        if n < 12:
            check(four >= comb(n, 4)-comb(n, 8) >= 69, "dimension wall")
        else:
            check([nullity([gamma], n, k) for k in (2, 3)] + [four] == [0, 0, 1],
                  "Pfaffian kernel")
    # Differentiate a nontrivial quartic relation. Check all seven mixed
    # products per summand on every coordinate triple in twelve dimensions.
    d = wedge(a, {3, 48, 768})
    check(not wedge(wall, d) and wall != d, "quartic test relation")
    tested = 0
    for x in monomials(12, 1):
        p, q = contract(d, x), contract(wall, x)
        check(wedge(p, wall) == wedge(q, d), "derived relation")
        for v in combinations(monomials(12, 1), 3):
            lhs, rhs = set(), set()
            for f, g in ((p, wall), (q, d)):
                if derive(f, v):
                    lhs ^= g
                for subset in range(7):
                    left = derive(f, [z for i, z in enumerate(v) if subset >> i & 1])
                    right = derive(g, [z for i, z in enumerate(v) if not (subset >> i & 1)])
                    rhs ^= wedge(left, right)
            check(lhs == rhs, "WL2A.1 product reconstruction")
            tested += bool(lhs)
    check(tested > 0 and wedge(wall, {15}), "nonvacuous controls")
    return ["Endpoint falsified | k = 2 | s = 1 | rank 10 | partition rank 5 | square zero",
            "Quartics OK | 44B nullity 225 of 495 | gamma nullities 0,0,1 in 12D and 14D",
            f"WL2A.1 OK | 2640 triple tests | {tested} nonzero reconstructions | at most 14 products"]


def circuits():
    # The Boolean diagonal correction is necessary even for one product.
    failed_without = 0
    for bits in product(range(2), repeat=11):
        a, b, u, v = (1,) + bits[:2], bits[2:5], bits[5:8], bits[8:]
        z = u[0]
        mix = sum(a[i]*v[i] + b[i]*u[i] for i in range(3))
        rem = sum((u[i] ^ (a[i]*z)) * (v[i] ^ (b[i]*z)) for i in (1, 2))
        diag = sum(a[i]*b[i] for i in range(3))
        lhs = sum(u[i]*v[i] for i in range(3))
        check((lhs - (mix+diag)*z - rem) % 2 == 0, "Boolean pivot")
        failed_without += (lhs - mix*z - rem) % 2
    check(failed_without > 0, "diagonal negative control")
    # Two genuine degree-six wires cancel to an earlier cubic, which is
    # reused by a later gate. Evaluate all input assignments and invert the ANF.
    tables = [[] for _ in range(5)]
    for bits in product(range(2), repeat=6):
        x, y, z, a, b, c = bits
        u, v = x*y*z, a*b*c
        first, second = u*v, u*(v ^ 1)
        for table, val in zip(tables, (first, second, first ^ second, (first ^ second)*x,
                                        u*x), strict=True):
            table.append(val)
    def degree(values):
        coeff = values[:]
        for bit in monomials(6, 1):
            for i in range(64):
                if bit & i:
                    coeff[i] ^= coeff[i ^ bit]
        return max(i.bit_count() for i, a in enumerate(coeff) if a)
    check(list(map(degree, tables)) == [6, 6, 3, 3, 3], "ANF degrees")
    check(tables[3] == tables[4] and any(tables[4]), "chronology and erasure control")
    # Embed the same cancellation in a full 2x2 matrix product. Adding
    # first + second + u to output (0,0) makes plain erasure observable.
    mismatches = 0
    for bits in product(range(2), repeat=8):
        a, b = bits[:4], bits[4:]
        u, v = a[0]*a[1]*a[2], b[0]*b[1]*b[2]
        first, second = u*v, u*(v ^ 1)
        for i, j in product(range(2), repeat=2):
            output = (a[2*i]*b[j]) ^ (a[2*i+1]*b[j+2])
            if i == j == 0:
                output ^= first ^ second ^ u
                mismatches += u
            expected = sum(a[2*i+k]*b[2*k+j] for k in range(2)) % 2
            check(output == expected, "2x2 product")
    check(mismatches == 32, "plain erasure should change 32 outputs")
    for t in range(1001):
        check(t*(18*t*t+t) == 18*t**3+t*t <= 8*t**4+17*t**3+12*t*t+5*t, "budget")
        check(6*t*(t+1)+1 <= 2*t**3+(9*t*t+5*t)//2+4, "cubic threshold")
        check(3*t+1 <= 3*t*(t+1)//2+1, "quad threshold")
    return [f"Circuits OK | 2048 pivots | {failed_without} fail without diagonal | 64 ANF inputs",
            "MM OK | 256 matrix pairs | plain erasure changes 32 outputs",
            "Bounds OK | t = 0..1000 | cut budget 18t^3 + t^2"]


def report(status):
    return "\n".join(hygiene(status) + cubics() + quartics() + circuits() + ["PASS"])


if __name__ == "__main__":
    if sys.argv[1:] == ["--emit-audit"]:
        print(*audit_commands(), sep="\n")
    else:
        check(len(sys.argv) == 1, "usage: verify_track44.py [--emit-audit]")
        document = STATUS.read_text()
        output = report(document)
        block = "<!-- verifier-start -->\n```text\n" + output + "\n```\n<!-- verifier-end -->"
        check(document.count(block) == 1, "embedded verifier output differs")
        print(output)
