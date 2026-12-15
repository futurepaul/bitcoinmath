#!/usr/bin/env python3
"""Exact finite cross-checks for Track 77. Use --emit-audit to print a Lean driver."""
import ast
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
from math import comb
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRONT = ROOT / "RhoFloor" / "Frontier"
BLUE = ROOT / "sketches" / "blueprints" / "alien_hunter_10c"
DIGESTS = {
    "ALIEN_HUNT_10C.md": "85b7a78eb5842de0f73b5c0d424c85203c7ad7052142918b418328033bf2516d",
    "OCT2026_FORENSICS_10C.md": "86c77ed9fbc4244c9ca3bb1e04856e78bf3e023e6a442070aa4a0e37cd70e56e",
    "probe_alien10c.py": "c5d1046a2355d660c2affaa8f81518ae4a44d0198790bf3fb96db739734ee073",
}
MUTATIONS = []


def check(ok, label):
    if not ok:
        raise AssertionError(label)


def reject(trial, label):
    try:
        trial()
    except AssertionError as err:
        check(str(err) == label, f"wrong failure for {label}, got {err}")
        MUTATIONS.append(label)
        return
    raise AssertionError(f"accepted mutation in {label}")


def inventory():
    for name, digest in DIGESTS.items():
        check(sha256((BLUE / name).read_bytes()).hexdigest() == digest, name)
    paths = sorted(FRONT.glob("Track77*.lean"))
    forbidden = re.compile(r"sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|"
                           r"maxHeartbeats|maxRecDepth|linter\.", re.I)
    names = []
    for path in paths:
        src = path.read_text()
        check(len(src.splitlines()) < 1500 and not forbidden.search(src), path.name)
        if path.stem == "Track77":
            continue
        ns = re.search(r"^namespace RhoFloor\.Track77(.*)$", src, re.M)[1]
        prefix = ns.lstrip(".") + "." if ns else ""
        names.extend(prefix + n for n in re.findall(r"^theorem (\S+)", src, re.M))
    cap = (FRONT / "Track77.lean").read_text()
    listed = re.findall(r"\(type_of% @([^)]+)\)", cap)
    proof = re.findall(r"@([\w.]+)", cap.split(" :=\n", 1)[1])
    check(len(names) == len(set(names)) and names == listed == proof, "capstone coverage")
    for path in [*paths, *HERE.iterdir()]:
        if path.is_file():
            check("file:" + "//" not in path.read_text(), path.name)
    return [p.stem for p in paths], names


def audit_driver(modules, names):
    script = r"""module
import Lean
$IMPORTS
open Lean Meta Elab Command

run_cmd do
  let env ← getEnv
  let mods : Array Name := #[$MODULES]
  let expected : Array Name := #[$NAMES]
  let whitelist := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen := #[]
  let mut total := 0
  let mut hidden := 0
  for mod in env.header.moduleNames do
    if mod.toString.startsWith "RhoFloor.Frontier.Track77" then
      unless mods.contains mod do throwError "unlisted module {mod}"
  for mod in mods do
    let some i := env.getModuleIdx? mod | throwError "missing module {mod}"
    let data := env.header.moduleData[i.toNat]!
    unless data.constants.size == data.constNames.size && data.constants.size > 0 do
      throwError "incomplete module data {mod}"
    let mut priv := 0
    for name in data.constNames do
      let ci ← getConstInfo name
      if ci.isAxiom then throwError "nondefinitional constant {name}"
      let deps ← collectAxioms name
      for dep in deps do
        unless whitelist.contains dep do throwError "unexpected dependency {name}: {dep}"
        unless seen.contains dep do seen := seen.push dep
      if isPrivateName name then priv := priv+1
    let n := data.constNames.size
    total := total+n
    hidden := hidden+priv
    logInfo m!"{mod} {n-priv} public {priv} private {n} total"
  logInfo m!"PASS {mods.size} modules {total} declarations {total-hidden} public {hidden} private"
  logInfo m!"Dependencies {seen}"
  liftTermElabM do
    let cap ← getConstInfo `RhoFloor.Track77.track77_master_capstone
    let some body := cap.value? true | throwError "missing capstone body"
    let mut ty := cap.type
    let mut pf := body
    for i in [:expected.size] do
      let n := expected[i]!
      let info ← getConstInfo n
      unless info.isTheorem do throwError "expected theorem {n}"
      let mut actual := ty
      let mut witness := pf
      if i+1 < expected.size then
        unless ty.isAppOfArity ``And 2 && pf.isAppOfArity ``And.intro 4 do
          throwError "bad conjunction at {i}"
        actual := ty.appFn!.appArg!
        ty := ty.appArg!
        witness := pf.appFn!.appArg!
        pf := pf.appArg!
      let wanted ← inferType (← mkConstWithFreshMVarLevels n)
      unless ← isDefEq actual wanted do throwError "wrong type {n}"
      unless witness.isConstOf n do throwError "wrong witness {n}, got {witness}"
    logInfo m!"PASS isDefEq and proof constants {expected.size}/{expected.size}"
"""
    mods = ["RhoFloor.Frontier." + m for m in modules]
    print(script.replace("$IMPORTS", "\n".join("import all " + m for m in mods))
          .replace("$MODULES", ",\n    ".join("`" + m for m in mods))
          .replace("$NAMES", ",\n    ".join("`RhoFloor.Track77." + name for name in names)))

def spine(steps, extra=0):
    n, cost, balanced = 1, 0, True
    for q in steps:
        check(1 <= q <= n, "parent order")
        balanced &= q == n
        n += q
        cost += n
    cost += extra
    check(cost + 2 >= 2*n and (cost + 2 == 2*n) == balanced, "spine optimum")
    return n, cost


def chains():
    level = [()]
    count = 0
    for _ in range(7):
        nxt = []
        for seq in level:
            n, _ = spine(seq)
            count += 1
            if len(seq) < 6:
                nxt.extend(seq + (q,) for q in range(1, n+1))
        level = nxt
    for block, ratio in (((1,), 2), ((1, 1), Q(5, 2))):
        seq = ()
        for _ in range(7):
            d, _ = spine(seq)
            seq += tuple(d*q for q in block)
            n, cost = spine(seq)
            check(Q(cost, n-1) == ratio, "repeated block")
    fib = [1, 1]
    for j in range(1, 42):
        fib.append(sum(fib[-2:]))
        n, cost = spine(fib[:j])
        check(n == fib[j+1] and cost + 3 == 2*n + fib[j], "Fibonacci")
        check(spine([1]*j) == (j+1, j*(j+3)//2), "fixed base")
    check(Q(2618, 1000) < Q(cost, n) < Q(2619, 1000), "Fibonacci limit")
    reject(lambda: spine([1, 2, 4], -1), "spine optimum")
    reject(lambda: spine([1, 3]), "parent order")
    return count


def flat_layer(m, k, b, r, delta=0):
    copies = [m**t * k**(r-1-t) for t in range(r)]
    check(all(x*m == y*k for x, y in zip(copies, copies[1:])), "layer balance")
    check(m >= 3*k and Q(k*b, m) <= Q(b, 3), "flat density")
    gain = Q(copies[0]*k*b**r, copies[-1]*m+delta)
    check(gain == Q(k*b, m)**r, "flat product")


def cut_tests():
    count = 0
    vertices = range(4)
    core = list(combinations(vertices, 2))
    pairs = [(0, 3), (1, 2), (2, 3)]
    for edges in (core, pairs):
        loads = [sum(col[i] != col[j] for i, j in edges)
                 for col in product(range(2), repeat=4)]
        check(sum(loads) == 8*len(edges), "random cut")
        check(sum(loads[1 << i] for i in vertices) == 2*len(edges), "singleton")
        count += len(loads)
    for r, (m, k, b) in product(range(1, 10), ((12, 3, 5), (1049, 157, 7), (9, 3, 4))):
        flat_layer(m, k, b, r)
    reject(lambda: flat_layer(8, 3, 4, 3), "flat density")
    reject(lambda: flat_layer(12, 3, 5, 3, 1), "flat product")
    return count


def hilbert(r, s, delta=0):
    q = r*s
    d = (q-1)//2
    tri = lambda t: comb(t+2, 2)
    count = tri(d)**2 - tri(d-1)*(tri(d-r)+tri(d-s)) + tri(d-r-1)*tri(d-s-1)
    edges = (q+1)*(q*q+q+1)
    check(8*(count+delta) == 2*edges - (r+s)*(q*q+1), "Koszul identity")
    # Enumerate actual pairs of monomials, independently of inclusion-exclusion.
    xy = [(a, b) for a in range(d+1) for b in range(d+1-a)]
    direct = sum(1 for a, b in xy for c, e in xy if not (a and c >= r or b >= s and e))
    check(direct == count and 4*count < edges, "monomial count")
    check(Q(5*count, edges-count) < Q(5, 3) and Q(7*count, edges+count) < Q(7, 5),
          "seed ratios")
    return count


def power_bound(a, d, b, p, q, ceiling):
    check(a**q < d**q*b**p and Q(p, 2*q) <= Q(ceiling, 10000), "power bound")


def geometry():
    factors = [(3, 3), (3, 5), (3, 7), (5, 5), (7, 7), (9, 9), (3, 27)]
    counts = [hilbert(r, s) for r, s in factors]
    check(counts[0] == 166 and 6*166 > 910, "first twisted count")
    for q in [3, 5, 7, 11]:
        d = (q-1)//2
        count = comb(d+2, 2)**2 - comb(d+1, 2)**2
        check(count == (d+1)**3 and 6*count < (q+1)*(q*q+q+1), "prime count")
    check(Q(157*5, 910-175) == Q(157, 147) and
          Q(157*7, 910-175+314) == Q(1099, 1049), "causal counts")
    for args in [(5, 3, 5, 166, 523, 1587), (7, 5, 7, 23, 133, 865),
                 (157, 147, 5, 5, 122, 205), (1099, 1049, 7, 3, 125, 120),
                 (5, 4, 4, 33, 205, 805)]:
        power_bound(*args)
    reject(lambda: hilbert(3, 3, 1), "Koszul identity")
    reject(lambda: power_bound(5, 3, 5, 166, 523, 1586), "power bound")
    return counts


def matmul(a, b):
    return tuple(sum(a[2*i+t]*b[2*t+j] for t in range(2))
                 for i, j in product(range(2), repeat=2))


def transvections():
    units = [(0, 1, 0, 0), (0, 0, 1, 0)]
    # I + aE + bF + ab EF, checked coefficient by coefficient for arbitrary integers.
    for e, f in product(units, repeat=2):
        check(any(not any(term[i] for term in (e, f, matmul(e, f))) for i in (0, 3)),
              "symbolic diagonal")
    shears = [(1, a, 0, 1) for a in range(-12, 13)] + [(1, 0, b, 1) for b in range(-12, 13)]
    swap = (0, -1, 1, 0)
    for a, b in product(shears, repeat=2):
        p = matmul(a, b)
        check(p != swap and 1 in p[::3], "two shears")
    low, up = (1, 0, 1, 1), (1, -1, 0, 1)
    check(matmul(matmul(low, up), low) == swap, "signed swap")
    reject(lambda: check(matmul(low, up) == swap, "short swap"), "short swap")
    return len(shears)**2


def wire_test(n, k, m, g):
    check(n > 3*k and g >= 1 and k >= 0, "wire hypotheses")
    base = n*(m+1)
    check(base+Q(2*k, n) < base+Q(2, 3) < base+4*g, "product ledger")
    check(Q(base+2*k, base+4*g) <= 1+Q(1, m+1) <= Q(5, 4), "depth cap")


def wires():
    rows = [(48*3**(2**h), 5**(2**h)) for h in range(4)]
    check([x < y for x, y in rows] == [False]*3+[True] and rows[-1] == (314928, 390625),
          "HWZ threshold")
    for m, k in product([3, 9, 1932, 157464], [1, 5, 314929]):
        wire_test(3*k+1, k, m, 1)
        steps = [m, -1, 2]
        check(sum(steps) == m+1 and sum(map(abs, steps)) == m+3, "unit bypass")
    wire_test(157, 5, 1932, 12)
    reject(lambda: wire_test(15, 5, 3, 1), "wire hypotheses")
    reject(lambda: wire_test(16, 5, 3, 0), "wire hypotheses")
    return rows

def arithmetic(q):
    # Polynomial bases over F2 for orders 4 and 8, and u^2 = -1 over F3 for 9.
    def add(a, b):
        if q in (4, 8):
            return a ^ b
        if q == 9:
            return (a % 3 + b % 3) % 3 + 3*((a//3 + b//3) % 3)
        return (a+b) % q

    def mul(a, b):
        if q in (4, 8):
            v = 0
            while b:
                if b & 1:
                    v ^= a
                a <<= 1
                if a >= q:
                    a ^= q+3
                b >>= 1
            return v
        if q == 9:
            y, x = divmod(a, 3)
            w, z = divmod(b, 3)
            return (x*z-y*w) % 3 + 3*((y*z+x*w) % 3)
        return a*b % q

    elems = range(q)
    plus = [[add(x, y) for y in elems] for x in elems]
    times = [[mul(x, y) for y in elems] for x in elems]
    neg = [row.index(0) for row in plus]
    inv = [0] + [row.index(1) for row in times[1:]]
    return plus, times, neg, inv


def compatible(q, d, twist):
    # Solve for vertex polynomial coefficients, with one equality per incidence.
    # Projecting off a nonzero coordinate of the normal is a linear chart.
    add, mul, neg, inv = arithmetic(q)
    triples = [v for v in product(range(q), repeat=3) if next((x for x in v if x), 0) == 1]
    cols = 2*len(triples)*(d+1)
    powers = [[1] for _ in range(q)]
    for x, row in enumerate(powers):
        for _ in range(max(1, d*twist)):
            row.append(mul[x][row[-1]])

    def local(a, b, exponent):
        omit = a.index(1)
        u, v = [x for t, x in enumerate(b) if t != omit]
        return [mul[powers[u][exponent*t]][powers[v][exponent*(d-t)]] for t in range(d+1)]

    pivots = {}
    edges = 0
    for i, x in enumerate(triples):
        for j, y in enumerate(triples):
            a, b, c = (mul[u][v] for u, v in zip(x, y))
            if add[add[a][b]][c]:
                continue
            edges += 1
            row = {2*i*(d+1)+t: z for t, z in enumerate(local(x, y, 1)) if z}
            row.update({(2*j+1)*(d+1)+t: neg[z] for t, z in enumerate(local(y, x, twist)) if z})
            while row:
                col = min(row)
                lead = row[col]
                if col not in pivots:
                    pivots[col] = {p: mul[inv[lead]][v] for p, v in row.items()}
                    break
                for p, v in pivots[col].items():
                    new = add[row.get(p, 0)][mul[neg[lead]][v]]
                    if new:
                        row[p] = new
                    else:
                        row.pop(p, None)
    check(edges == (q+1)*(q*q+q+1), "projective incidence")
    return cols - len(pivots)


def small_fields():
    maxima = []
    for q in (2, 3, 4, 5, 7, 8, 9):
        twists = {4: [1, 2], 8: [1, 2, 4], 9: [1, 3]}.get(q, [1])
        # The smaller degree of each dual pair alone gives an upper bound.
        dims = {(t, d): compatible(q, d, t)
                for t in twists for d in range((q-1)//2+1)}
        maxima.append(max(dims.values()))
        check((6*maxima[-1] > (q+1)*(q*q+q+1)) == (q == 9), "small-field wall")
        if q == 9:
            check(dims[1, 4] == 131 and dims[3, 4] == 166, "twist")
    check(maxima == [1, 8, 9, 27, 64, 82, 166], "dual counts")
    return maxima


def transport(k, corrupt=False):
    # A nonuniform convex combination of two perfect matchings of rate 7/3.
    rate = Q(7, 3)
    mat = [[Q(i == j) + Q(4, 3)*((i+1) % k == j) for j in range(k)] for i in range(k)]
    check(all(sum(row) == rate for row in [*mat, *zip(*mat)]), "transport margins")
    received = Counter()
    for r in range(k):
        incoming, outgoing = Counter(), Counter()
        for i, j in product(range(k), repeat=2):
            # Route through the three-edge path x_i, left_i, right_j, y_(j+r).
            load = mat[i][j]/k
            incoming[i] += load
            outgoing[j] += load
            check(load <= rate/k, "middle capacity")
            received[i, (j + (0 if corrupt else r)) % k] += load
        check(all(x == rate/k for x in [*incoming.values(), *outgoing.values()]), "ports")
    check(all(received[ij] == rate/k for ij in product(range(k), repeat=2)), "cyclic delivery")


def bfs_cuts(k, d, shortcut=False):
    edges = [((i, t), (i, t+1)) for i in range(k) for t in range(d)]
    edges.extend(((i, t), ((i+1) % k, t)) for t in range(1, d) for i in range(k))
    if shortcut:
        edges.append(((0, 0), (1, d)))
    seen = {(i, 0) for i in range(k)}
    charged = set()
    for _ in range(d):
        check(all((i, d) not in seen for i in range(k)), "minimum cross-distance")
        cut = {(x, y) for x, y in edges if (x in seen) != (y in seen)}
        check(len(cut) >= k and charged.isdisjoint(cut), "BFS cuts")
        charged |= cut
        seen.update(v for edge in cut for v in edge)
    check(k*d <= len(charged) <= len(edges), "BFS bound")


def fabric(c, cyclic, damage=False):
    n = 1 << c
    combine = (lambda i, k: (i+k) % n) if cyclic else (lambda i, k: i ^ k)
    loads = Counter()
    messages = {}
    for k in range(n):
        used = Counter()
        for i in range(n):
            x = i
            price = 0
            for t in range(c):
                bit = k >> t & 1
                y = combine(x, bit << t)
                edge = (t, x, bit)
                price += t == 0 and bit == (k & 1)
                used[edge] += 1
                loads[edge] += Q(2, n)
                x = y
            check(price == 1 and x == combine(i, k), "shift route")
            messages[x, k] = (i, x)
        check(len(used) == n*c and max(used.values()) == 1, "shift primal")
        # This checks all edges, including those never used by this shift.
        for t, i, b in product(range(c), range(n), range(2)):
            y = combine(i, b << t)
            shade = (i & 1) ^ ((t == 0) and ((k & 1) == 0))
            marked = t == 0 and b == ((k ^ damage) & 1)
            check((shade != (y & 1)) == marked, "parity dual")
        check(all(((i & 1) ^ ((k & 1) == 0)) != (combine(i, k) & 1) for i in range(n)),
              "dual separates")
    check(len(loads) == 2*c*n and all(x == 1 for x in loads.values()), "product primal")
    for i, j in product(range(n), repeat=2):
        k = (j-i) % n if cyclic else i ^ j
        check(messages[j, k] == (i, j), "vector decoding")
    return n*n


def walsh(c, mutate=False):
    n = 1 << c
    gates = [(s, s & -s, s & (s-1)) for s in range(n) if s.bit_count() >= 2]
    check(len(gates) == n-c-1, "XOR count")
    for a in range(n):
        data = {1 << j: (a >> j) & 1 for j in range(c)}
        data[0] = 0
        for s, p, q in gates:
            data[s] = data[p] ^ data[q] ^ (mutate and s == 3)
        check(all(data[j] == (a & j).bit_count() % 2 for j in range(n)), "Walsh parity")
    return n*n


def cone(f, t, lanes, extra=0):
    # Saturate the transcript slots. Every outside-sink state factors through
    # the recorded word, so truncation must destroy decoding of an extra bit.
    slots = lanes*f*t
    k = slots+extra
    words = {x % (1 << slots) for x in range(1 << k)}
    check(len(words) == 1 << k, "trace injectivity")
    check(k <= 2*f*t < 24*f*t, "light cone")


def network():
    for k in range(2, 10):
        transport(k)
        bfs_cuts(k, k+1)
    reject(lambda: transport(5, True), "cyclic delivery")
    reject(lambda: bfs_cuts(5, 4, True), "minimum cross-distance")
    pairs = sum(fabric(c, cyclic) for c, cyclic in product(range(1, 6), (True, False)))
    reject(lambda: fabric(3, False, True), "parity dual")
    chars = sum(walsh(c) for c in range(1, 7))
    reject(lambda: walsh(3, True), "Walsh parity")
    for f, t, lanes in product((1, 2), (1, 2, 3), (1, 2)):
        cone(f, t, lanes)
    reject(lambda: cone(2, 2, 2, 1), "trace injectivity")
    print(f"8 transports, 8 BFS graphs, {pairs} switched pairs, {chars} Walsh values, 12 cones")


def main():
    modules, names = inventory()
    if sys.argv[1:] == ["--emit-audit"]:
        audit_driver(modules, names)
        return
    check(len(sys.argv) == 1, "expected no argument or --emit-audit")
    print(f"{chains()} spines, {cut_tests()} cuts, 27 flat products")
    print(f"small-field maxima {small_fields()}")
    print(f"retained {geometry()}, 4 prime counts, 5 power certificates")
    print(f"4 symbolic shear pairs, {transvections()} integer samples, HWZ {wires()}")
    network()
    tree = ast.parse(Path(__file__).read_text())
    defs = {f.name for f in tree.body if isinstance(f, ast.FunctionDef)}
    calls = {f.func.id for f in ast.walk(tree)
             if isinstance(f, ast.Call) and isinstance(f.func, ast.Name)}
    check(not defs - calls, f"unused functions {defs-calls}")
    print(f"PASS {len(MUTATIONS)} mutations rejected, {len(defs)} defs, 0 unused")
    print(f"PASS {len(modules)} modules, {len(names)} components, {len(DIGESTS)} unchanged blueprints")


if __name__ == "__main__":
    main()
