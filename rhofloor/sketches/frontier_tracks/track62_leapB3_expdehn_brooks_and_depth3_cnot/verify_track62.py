#!/usr/bin/env python3
"""Independent finite tests and optional kernel replay for Track 62."""
import ast
import hashlib
from fractions import Fraction as Q
from functools import reduce
from itertools import combinations, permutations, product
from operator import xor
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRONT = ROOT / "RhoFloor/Frontier"
FILES = ("Track62L1VectorBrooksAndSanov",
         "Track62WordDag",
         "Track62Moore",
         "Track62Gold",
         "Track62Parity",
         "Track62ToffoliMooreJacobiAndParity",
         "Track62AncillaFree",
         "Track62TwoSweepCnotAndDepth3Wall",
         "Track62")
DOCS = ("BRIEF.md", "PROOF_DRAFT.md", "TRACK62_LEAN_STATUS.md")
WRAP = "systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 2 env LEAN_NUM_THREADS=1".split()
STRICT = "lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true".split()
SOURCE = {
    "SKETCH.md": "baafd07e9f26df7c9dc60d18edf68dbde08cdd1cca39efd3de3e95bb70a3710b",
    "WISH_PROOFS.md": "8304a696be29c2d0015aee6e52dc4654bd9b05db20fb45290507f6d28963a23e",
    "probe_track62.py": "04a6ae4a57a6acefa18dd20e76bbfc2089abf7d1357deddd5eaa1e485e1a0f8e",
}
SHARED = {"RhoFloor/BeyondDegreeMCFloor/Symplectic.lean":
          "85ae7ee9a7654849012f2e937d9511939dc7eebad4e46c5705dc63de555422ab"}
LEAN = {
    "Track62L1VectorBrooksAndSanov.lean": "4b3fecbef3eddc80260e83dcc557494a355da0a4c41d41257a355444b616fca1",
    "Track62WordDag.lean": "c93a463a8f3e81cda26c0ae9e4e382a44365be62c8690472d98ae99a4f6ceb0e",
    "Track62Moore.lean": "ec36be7e1a5d480d5fea41777762930325737ed32b2f4f599a5d1091db383bb4",
    "Track62Gold.lean": "8fa93ce4fff41fc0e4df6474f915d95c4a3f01f32349773a04e59fdd568820d4",
    "Track62Parity.lean": "5f6e71698b543802c2073640fe545971368eaeeaa67179fcaf50386cd5f25ee6",
    "Track62ToffoliMooreJacobiAndParity.lean": "e6f8389a5b48d69d690c4a9aff4cf2dfb243e956e8cee4f072f9746be2c2269b",
    "Track62AncillaFree.lean": "1816b3c9d07704296a89a4f84c302902e13931c2aa1b820eda4b675a37e55262",
    "Track62TwoSweepCnotAndDepth3Wall.lean": "9dc1f4e0a1fe5cfcce33208ecc1329267bd25c0303f31ce4b4414f6f3d65c161",
    "Track62.lean": "615846a772b7cecc79df746262daf3e47e73d5942cbfa1a93f0e1c72582d14aa",
}
RECORDS = {
    "Build": "b942984c508462ead83af602b5c51502790820de18d23ff1a84d94946c4d9cf5",
    "Audit": "804e372b346ce61ca41db947e9e9d3884005a6a8934949c59b71b2c1717361f9",
    "Alignment": "9e9d610bfb81645354abfef306df741aca1a063e63c979b8d07a0a29dd5553a1",
    "Verifier": "db38e5be09a0747140f5e4701ee37fbe3444db330998a33d73d6200c941f0a7b",
}
BAN = re.compile(r"sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|maxHeartbeats|maxRecDepth|linter\.", re.I)
DECL = re.compile(r"^(?:@\[[^]]+\] )?(private )?(theorem|lemma|def|abbrev|structure|inductive|instance) ([\w.]+)")
NS = "RhoFloor.Track62."


def digest(data):
    return hashlib.sha256(data).hexdigest()


def inventory():
    rows = []
    assert set(FRONT.glob("Track62*.lean")) == {FRONT / (f+".lean") for f in FILES}
    for file in FILES:
        text = (FRONT / (file+".lean")).read_text()
        assert text.endswith("\n") and len(text.splitlines()) < 1500 and not BAN.search(text)
        prefix = ""
        for i, line in enumerate(text.splitlines(), 1):
            if line == "namespace ToffoliAncCircuit":
                prefix = "ToffoliAncCircuit."
            if line == "end ToffoliAncCircuit":
                prefix = ""
            if m := DECL.match(line):
                rows.append((file, i, prefix+m[3], m[2], bool(m[1])))
    assert len({r[2] for r in rows}) == len(rows)
    return rows


def drivers(rows):
    names = [r[2] for r in rows if not r[4]]
    thms = [r[2] for r in rows if not r[4] and r[3] == "theorem" and r[0] != FILES[-1]]
    header = "import Lean\nimport RhoFloor.Frontier.Track62\nopen Lean Elab Command\n"
    audit = header + """
run_cmd do
  let names : Array Name := #[""" + ",\n    ".join("\x60"+NS+n for n in names) + """]
  let env ← getEnv
  let retract := \x60RhoFloor.Track56.slpDehn_ext_retraction_invariance
  let halfRank := \x60RhoFloor.BeyondDegreeMCFloor.mc_ge_half_symplectic_rank
  for (n, target) in [(\x60RhoFloor.Track62.gold_half_rank, halfRank),
                      (\x60RhoFloor.Track62.f2xF2_track56_proofDag_l1Brooks_lb_2n_sub_3, retract),
                      (\x60RhoFloor.Track62.f2xF2_track56_caterpillar_m1_lb, retract)] do
    let info ← getConstInfo n
    unless info.getUsedConstantsAsSet.contains target do
      throwError "{n} does not directly use {target}"
  let modules := env.header.moduleNames.map fun n =>
    n.toString.startsWith "RhoFloor.Frontier.Track62"
  let owned := (env.constants.toList.map Prod.fst).filter fun n =>
    match env.getModuleIdxFor? n with
    | some i => modules[i.toNat]!
    | none => false
  unless names.all owned.contains do throwError "missing public declaration"
  let rest := owned.filter fun n => !names.contains n
  for n in names.toList ++ rest.mergeSort Name.quickLt do
    let deps := (← Lean.collectAxioms n).toList.mergeSort Name.quickLt
    unless deps.all (fun a => [\x60propext, \x60Classical.choice, \x60Quot.sound].contains a) do
      throwError "unexpected dependency for {n}"
    unless isPrivateName n do
      IO.println s!"{n} | {String.intercalate ", " (deps.map toString)}."
  let files : Array Name := #[""" + ",\n    ".join("\x60RhoFloor.Frontier."+f for f in FILES) + """]
  for file in files do
    let group := owned.filter fun n => env.header.moduleNames[(env.getModuleIdxFor? n).get!.toNat]! == file
    let priv := group.countP isPrivateName
    IO.println s!"{file} checked {group.length - priv} public and {priv} private."
"""
    types = header + """
run_cmd do
  liftTermElabM do
    let mut ty := (← getConstInfo \x60RhoFloor.Track62.track62_master_capstone).type
    let names : Array Name := #[""" + ",\n      ".join("\x60"+NS+n for n in thms) + """]
    for i in [:names.size] do
      let n := names[i]!
      let last := i + 1 == names.size
      unless last || ty.isAppOfArity \x60\x60And 2 do throwError "expected And at {i}"
      let head := if last then ty else ty.appFn!.appArg!
      let expected ← Meta.inferType (← Meta.mkConstWithFreshMVarLevels n)
      unless ← Meta.isDefEq head expected do throwError "type mismatch for {n}"
      unless last do ty := ty.appArg!
    IO.println s!"isDefEq checked all {names.size} theorem types in order."
"""
    return audit, types


def replay(rows):
    def run(args):
        proc = subprocess.run(WRAP + args, cwd=ROOT, capture_output=True, text=True, check=False)
        if proc.returncode or "warning:" in (proc.stdout + proc.stderr).lower():
            raise RuntimeError(proc.stdout + proc.stderr)
        return proc.stdout

    build = ["lake", "build", "RhoFloor.Frontier.Track62"]
    output = run(build)
    assert "Build completed successfully" in output
    log = [" ".join(WRAP+build), output.splitlines()[-1]]
    records = {}
    with tempfile.TemporaryDirectory() as tmp:
        for name in FILES:
            assert not run(STRICT + ["-o", str(Path(tmp)/(name+".olean")),
                                     "RhoFloor/Frontier/"+name+".lean"])
            log.append(" ".join(WRAP+STRICT+["-o", "<tmp>/"+name+".olean",
                                              "RhoFloor/Frontier/"+name+".lean"]))
        records["Build"] = "\n".join(log)+"\n"
        for key, code in zip(("Audit", "Alignment"), drivers(rows), strict=True):
            path = Path(tmp) / (key+".lean")
            path.write_text(code)
            records[key] = run(STRICT + [str(path)])
    return records


def inverse(w):
    return tuple(-c for c in reversed(w))


def word(*pieces):
    result = []
    for piece in pieces:
        for letter in piece:
            if result and result[-1] == -letter:
                result.pop()
            else:
                result.append(letter)
    return tuple(result)


def codes(n):
    bits = (n-1).bit_length()
    return [(2, 2) + sum(((1,)*(1+((i >> j) & 1))+(2,) for j in range(bits)), ()) + (1,)*3
            for i in range(n)]


def counts(zs, w):
    def occ(z):
        return sum(w[t:t+len(z)] == z for t in range(len(w)-len(z)+1))
    return tuple(occ(z)-occ(inverse(z)) for z in zs)


def distance(a, b):
    return sum(abs(u-v) for u, v in zip(a, b, strict=True))


def check_words():
    square = (1, 3, -1, -3)
    for n in range(2, 17):
        zs, m, bits = codes(n), 2*n-3, (n-1).bit_length()
        assert len(set(zs)) == n
        assert not any(y[:len(x)] == x for x in zs for y in zs if x != y)
        assert not any(x[-i:] == y[:i] for x in zs for y in zs for i in range(1, min(len(x), len(y))))
        x = zs[0]
        y = word(inverse(x), zs[1])
        for z in zs:
            assert counts(zs, inverse(z)) == tuple(-c for c in counts(zs, z))
        # Unsigned counts would give a defect of four on this cancelling pair.
        xx = word(x, x)
        forward, backward = counts(zs, xx), counts(zs, inverse(xx))
        assert forward == (2,)+(0,)*(n-1) and backward == tuple(-c for c in forward)
        cancelled = counts(zs, word(xx, inverse(xx)))
        assert cancelled == (0,)*n
        assert distance(cancelled, [u+v for u, v in zip(forward, backward, strict=True)]) == 0
        assert distance(cancelled, [abs(u)+abs(v) for u, v in zip(forward, backward, strict=True)]) == 4
        assert counts(zs, y) == (0,)*n and word(x, y) == zs[1]
        assert distance(counts(zs, x), counts(zs, word(x, y))) == 2
        target, size = (), 1
        for j, z in enumerate(zs):
            assert len(z) <= 3*bits+5
            w, cost = (), 3*len(z)+2
            for bit in f"{m:0{bits+1}b}":
                w = word(w, w)
                cost += 1
                if bit == "1":
                    w = word(w, z)
                    cost += 1
            assert w == z*m
            assert counts(zs, w) == tuple(m*(i == j) for i in range(n))
            target = word(target, w, square, inverse(w))
            size += 2*cost+17
        assert size <= n*(22*bits+55)+1
        assert len(target) <= n*(2*m*(3*bits+5)+4)
        height = fee = 0
        for c in target:
            if abs(c) == 3:
                height += c//3
            if abs(c) == 1:
                fee -= c*height
        assert height == 0 and fee == n
        for factor in ({1, 2}, {3, 4}):
            assert not word(tuple(x for x in target if abs(x) in factor))
    zs = codes(4)
    parts = {z[:k] for z in zs for k in range(len(z)+1)}
    parts |= {z[k:] for z in zs for k in range(len(z)+1)}
    parts |= {inverse(z) for z in parts}
    cache = {w: counts(zs, w) for w in parts}
    for a, b in product(parts, repeat=2):
        delta = counts(zs, word(a, b))
        assert distance(delta, [x+y for x, y in zip(cache[a], cache[b], strict=True)]) <= 2
    # Broken code family with three copies across one join.
    bad = [(1,)*4]
    assert counts(bad, (1,)*6) == (3,) and counts(bad, (1,)*3) == (0,)
    for m in (2, 3, 4):
        k = 4*m-3
        n = m*k
        zs, path, loops, front = codes(n), (), (), ()
        previous = [0]*m
        for j, z in enumerate(zs, 1):
            path = word(path, z)
            loops = word(loops, path, square, inverse(path))
            front = word(front, z, square)
            if j % k == 0:
                column = counts(zs, path)
                assert column == (1,)*j+(0,)*(n-j)
                sums = [sum(column[t:t+k]) for t in range(0, n, k)]
                assert [v-previous[i] for i, v in enumerate(sums)] == [k*(i == j//k-1) for i in range(m)]
                previous = sums
        assert loops == word(front, inverse(path))
        assert len(loops) <= n*(2*(3*(n-1).bit_length()+5)+4)
    return ("Brooks    15 sharp witnesses, 135 inverses, 15 doubled cancellations, "
            f"{len(parts)**2} joins, 15 targets, 3 walks")


def check_gershgorin():
    # Enumerate possible shift counts, including the empty product.
    for n in range(2, 201):
        error = max(2*max(t-1, 0) for t in range(n))
        scale = 2*n-3
        assert error < scale and error == scale-1
    for m in range(2, 51):
        error = max(2*max(t-1, 0) for t in range(m))
        # Differencing two sampled columns doubles the budget. The stated
        # block size has five units of slack, so its predecessor still works.
        assert 2*error < 4*m-3 and 2*error == 4*m-8
    # At equality the columns coincide. One less unit of error restores full rank.
    for scale in range(1, 201):
        for off in (scale-1, scale):
            a, b = (scale, off), (off, scale)
            error = max(distance(a, (scale, 0)), distance(b, (0, scale)))
            det = a[0]*b[1]-a[1]*b[0]
            assert error == off and (det != 0) == (error < scale)
    return "Gershgorin 199 spike thresholds, 49 block bounds, 200 strict/equality pairs"


def check_walks():
    for walk in ([(0, 0, 0)]*5, [(j % 9, j*j % 17, j % 7) for j in range(120)]):
        prefix = [0]
        for a, b in zip(walk, walk[1:]):
            prefix.append(prefix[-1]+distance(a, b))
        for s in (1, 4, 9, 150):
            gap, reps = Q(prefix[-1], s), {}
            for x, v in zip(walk, prefix, strict=True):
                rep = reps.setdefault(v//gap if gap else 0, x)
                assert distance(rep, x) <= gap
            assert len(reps) <= s+1
    assert distance(walk[0], walk[1]) > 0
    seen = set()
    for n in range(7):
        for w in product((1, -1, 2, -2), repeat=n):
            if word(w) != w:
                continue
            a, b, c, d = 1, 0, 0, 1
            for i in w:
                if abs(i) == 1:
                    b, d = b+2*i*a, d+2*i*c
                else:
                    a, c = a+i*b, c+i*d
            assert a*d-b*c == 1 and max(map(abs, (a, b, c, d))) <= 3**n
            assert (a, b, c, d) not in seen
            seen.add((a, b, c, d))
    assert len(seen) == 1457 and word((1, -1)) == ()
    assert len({tuple(x % 2 for x in g) for g in seen}) == 1
    return "Sanov     1457 distinct integral images, collapse modulo 2, 8 variation partitions"


def binary_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            i = row.bit_length()
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
    return len(pivots)


def mobius(values):
    result = list(values)
    step = 1
    while step < len(result):
        for i in range(len(result)):
            if i & step:
                result[i] ^= result[i-step]
        step *= 2
    return result


def sign(table):
    assert set(table) == set(range(len(table)))
    return (-1)**sum(u > v for j, u in enumerate(table) for v in table[j+1:])


def jacobi(a, m):
    result, d = 1, 3
    while m > 1:
        while m % d == 0:
            value = pow(a, (d-1)//2, d)
            result *= -1 if value == d-1 else value
            m //= d
        d += 2
    return result


def check_fields():
    faces = forms = 0
    for n, poly in enumerate((0b1011, 0b10011, 0b100101, 0b1000011, 0b10000011), 3):
        q = 1 << n
        elems = range(q)

        def mul(x, y):
            v = 0
            for i in range(n):
                if (y >> i) & 1:
                    v ^= x << i
            while v >= q:
                v ^= poly << (v.bit_length()-n-1)
            return v

        times = [[mul(x, y) for y in elems] for x in elems]

        def power(x, e):
            r = 1
            while e:
                if e & 1:
                    r = times[r][x]
                x, e = times[x][x], e >> 1
            return r

        def det(mat):
            rows = [list(row) for row in mat]
            value = 1
            for i in range(len(rows)):
                pivot = next((j for j in range(i, len(rows)) if rows[j][i]), None)
                if pivot is None:
                    return 0
                rows[pivot], rows[i] = rows[i], rows[pivot]
                h = rows[i][i]
                value = times[value][h]
                for j in range(i+1, len(rows)):
                    k = times[rows[j][i]][power(h, q-2)]
                    rows[j] = [a ^ times[k][b] for a, b in zip(rows[j], rows[i], strict=True)]
            return value

        assert all(power(x, q-1) == 1 for x in range(1, q))
        trace = [reduce(xor, (power(x, 1 << i) for i in range(n))) for x in elems]
        assert set(trace) == {0, 1}
        basis = [1 << i for i in range(n)]
        pairings = [sum(trace[times[x][b]] << i for i, b in enumerate(basis)) for x in elems]
        assert len(set(pairings)) == q
        dual = [pairings.index(1 << i) for i in range(n)]
        moore = [[power(x, 1 << i) for i in range(n)] for x in basis]
        assert det(moore) == 1 and det(moore[:-1]+moore[:1]) == 0
        for i, row in enumerate(moore):
            for j, x in enumerate(dual):
                assert reduce(xor, (times[b][power(x, 1 << k)] for k, b in enumerate(row))) == (i == j)
        for d in range(n+1):
            table = [power(x, q-(1 << d)) for x in elems]
            coeff = mobius(table)
            for missing in combinations(range(n), d):
                mask = sum(1 << j for j in missing)
                minor = det([[power(dual[j], 1 << i) for j in missing] for i in range(d)])
                assert coeff[q-1-mask] == minor
                sums = {base: 0 for base in elems if base & mask == base}
                for x in elems:
                    sums[x & mask] ^= table[x]
                assert set(sums.values()) == {minor}
                faces += len(sums)
            if d == 1:
                assert coeff[q-2] != dual[1]
        inv = [power(x, q-2) for x in elems]
        cube = [power(x, 3) for x in elems]
        m4 = [power(x, q-4) for x in elems]
        assert sign(inv) == jacobi(-1, q-1) == -1
        if n % 2 == 0:
            assert len(set(cube)) < q and len(set(m4)) < q and jacobi(3, q-1) == 0
            continue
        assert sign(cube) == jacobi(3, q-1) == -1
        assert sign(m4) == jacobi(-3, q-1) == 1
        for alpha in elems:
            scalar = [trace[times[alpha][y]] for y in cube]
            rows = [sum((scalar[x ^ y] ^ scalar[x] ^ scalar[y]) << j
                        for j, y in enumerate(basis)) for x in basis]
            assert binary_rank(rows) == (n-1 if alpha else 0)
            if n >= 5:
                top = mobius([trace[times[alpha][y]] for y in m4])
                hodge = [sum(top[(q-1) ^ x ^ y] << j for j, y in enumerate(basis) if x != y)
                         for x in basis]
                assert binary_rank(hodge) == (n-1 if alpha else 0)
            forms += bool(alpha)
    return f"Fields    GF(2^3)..GF(2^7), {faces} affine faces, {forms} nonzero Gold forms, permutation signs"


def check_circuits():
    def degree(values):
        return max((i.bit_count() for i, c in enumerate(mobius(values)) if c), default=-1)

    for n in range(3, 8):
        q = 1 << n
        a = [int(i.bit_count() == n-1 or i == 1) for i in range(q)]
        h = mobius(a)
        assert degree(h) == n-1
        assert degree([h[x] ^ h[x ^ (q-1)] for x in range(q)]) <= n-3
        assert degree([h[x] ^ h[x ^ 1] for x in range(q)]) == n-2
    # Gate simulation and a separate affine register for each live wire.
    # Bit 0 of a form is the constant. Subsequent bits select inputs and ANDs.
    gates = [(4, 0, 1), (3,), (4, 2), (0, 3, 4), (1, 4), (5, 1, 3), (1, 5)]
    forms, ands = [2, 4, 8, 16, 0, 0], []
    for t, *controls in gates:
        if len(controls) == 2:
            ands.append(tuple(forms[j] for j in controls))
            forms[t] ^= 1 << (4+len(ands))
        else:
            forms[t] ^= forms[controls[0]] if controls else 1
    assert len(ands) == 3
    for x in range(16):
        state, v = x, 2*x+1
        for t, *controls in gates:
            if all(state >> j & 1 for j in controls):
                state ^= 1 << t
        for i, (a, b) in enumerate(ands):
            v |= (((a & v).bit_count() & (b & v).bit_count()) & 1) << (5+i)
        assert state == sum(((a & v).bit_count() % 2) << i for i, a in enumerate(forms))
    # Flip a spare wire on a conjunction, use it, then undo the first flip.
    for x in range(32):
        y = x
        for t, i, j in ((4, 0, 1), (3, 2, 4))*2:
            y ^= ((y >> i) & (y >> j) & 1) << t
        assert y == x ^ ((x & 7 == 7) << 3)
    # Two double transpositions with a single common moved input.
    def flip(x, target, spare):
        mask = 15 ^ (1 << target) ^ (1 << spare)
        return x ^ ((x & mask == mask) << target)
    comm = [flip(flip(flip(flip(x, 0, 1), 2, 3), 0, 1), 2, 3) for x in range(16)]
    assert sign(comm) == 1 and {x for x, y in enumerate(comm) if x != y} == {11, 14, 15}
    assert sign([1, 0]+list(range(2, 16))) == -1
    return "Circuits  16 all-wire simulations, 32 borrowed-bit inputs, a three-cycle, 5 derivative tests"


def nnz(rows):
    return sum(row.bit_count() for row in rows)


def multiply(left, right):
    return [reduce(xor, (r for j, r in enumerate(right) if a >> j & 1), 0) for a in left]


def pivot(matrix):
    u, n = list(matrix), len(matrix)
    l, order = [0]*n, list(range(n))
    for j in range(n):
        h = next(i for i in reversed(range(j, n)) if u[i] >> j & 1)
        for a in (u, l, order):
            a[j], a[h] = a[h], a[j]
        l[j] |= 1 << j
        for i in range(j+1, n):
            if u[i] >> j & 1:
                l[i] |= 1 << j
                u[i] ^= u[j]
    assert multiply(l, u) == [matrix[i] for i in order]
    return l, u


def sweep(n, gates):
    rows = [1 << i for i in range(n)]
    for i, j in gates:
        assert i != j
        rows[j] ^= rows[i]
    return rows


def check_linear():
    def rigid(rows, r):
        return min(nnz([x ^ y for x, y in zip(rows, a, strict=True)])
                   for a in product(range(8), repeat=3) if binary_rank(a) <= r)

    mat = [7, 3, 5]
    for i, j in product(permutations(range(3)), repeat=2):
        rev = [sum(((mat[t] >> u) & 1) << k for k, u in enumerate(j)) for t in i]
        assert [rigid(rev, r) for r in range(4)] == [7, 2, 1, 0]
    assert rigid([7]*3, 1) == 0
    assert nnz(sweep(3, [(0, 1), (1, 2)])) > 3+2
    assert nnz(sweep(3, [(0, 1)]*2)) == 3
    for p in (3, 11, 19, 43, 59):
        for s in (-1, 1):
            a = [sum((pow((i+s*j) % p, (p-1)//2, p) == p-1) << j for j in range(p)) for i in range(p)]
            assert binary_rank(a) == p and all(x.bit_count() == (p-1)//2 for x in a)
            if s == 1:
                assert multiply(a, a) == [1 << i for i in range(p)]
            b = [sum(((r >> ((3*j+1) % p)) & 1) << j for j in range(p))
                 for r in a[::-1]] if p > 3 else a
            l, u = pivot(b)
            counts = []
            for rows, order in ((l, reversed(range(p))), (u, range(p))):
                gs = [(j, i) for i in order for j in range(p) if i != j and rows[i] >> j & 1]
                touched = set()
                for ctrl, tgt in gs:
                    assert ctrl not in touched
                    touched.add(tgt)
                assert sweep(p, gs) == rows and nnz(rows) == p+len(gs)
                counts.append(len(gs))
            assert sum(counts) == nnz(l)+nnz(u)-2*p
    layers = []
    for d in range(4):
        layer = [(i+(1 << d), i) for i in range(0, 16, 2 << d)]
        assert len(set(sum(layer, ()))) == 2*len(layer)
        layers.extend(layer)
        assert max(x.bit_count() for x in sweep(16, layers)) == 2**(d+1)
    return "Linear    36 rigidity reindexings, 10 pivoted products, 20 sweeps, 4 tight matching layers"


def check_profile():
    tests = small = 0
    for b in (128, 129, 256, 512, 1024):
        p = 1 << b
        assert Q(p*b*b, 1000)-2*p > Q(p*b*b, 1150)
        assert sum(12*p*Q(3, 4)**i for i in range(32)) + 48*p*Q(3, 4)**32 == 48*p
        for m in range(1, b+1):
            sparse = Q(p*(3**m-1), 2)
            for j, k in ((m, m), (m, m+5), (m+2*b, m)):
                r = Q(16*p, 5)*(Q(3, 8)**j+Q(3, 8)**k)
                assert r >= Q(16*p, 5)*Q(3, 8)**m
                assert p <= r*4**m and p*p*Q(9, 8)**m <= r*sparse
                if r*r <= p:
                    assert 4200*r*sparse > p*p*b*b
                    small += 1
                assert 10*r*sparse > p*p*(2*m)
                tests += 1
        for d in range(1, 5):
            size, rank = 48*p, p//4
            delta = Q(d*size, rank)
            bound = size*(1+delta)**d
            assert rank**d*bound <= (d+1)**d*size**(d+1)
            assert rank**d*(bound*100) > (d+1)**d*size**(d+1)
    assert Q(64**2, 1000)-2 < Q(64**2, 1150)
    # The zero cutoff has no paths and fails the positive-scale product estimate.
    assert (3**0-1)*Q(16, 5) < 1
    return f"Profile   {tests} exact 2D cuts, {small} in the small-rank range, 20 balanced cutoffs"


def record_table(rows):
    lines = []
    for f in FILES:
        raw = (FRONT / (f+".lean")).read_bytes()
        group = [r for r in rows if r[0] == f]
        public = [r for r in group if not r[4]]
        count = sum(r[3] == "theorem" for r in public)
        lines.append(f"| {f} | {len(raw.splitlines())} | {len(public)} | {count} | "
                     f"{len(group)-len(public)} | {digest(raw)} |")
    return "\n".join(lines)


def section(status, key):
    heading = "## " + key + "\n\n" + chr(96)*3 + "text\n"
    assert status.count(heading) == 1
    text, end, _ = status.split(heading)[1].partition(chr(96)*3+"\n")
    assert end and text.endswith("\n")
    return text


def records(rows):
    assert set(LEAN) == {f+".lean" for f in FILES}
    for folder, pins in ((HERE, SOURCE), (ROOT, SHARED), (FRONT, LEAN)):
        for name, sha in pins.items():
            content = (folder / name).read_bytes()
            assert digest(content) == sha, name
            assert b"file"+b"://" not in content
    names = [r[2] for r in rows if not r[4]]
    thms = [r[2] for r in rows if not r[4] and r[3] == "theorem"][:-1]
    assert (len(rows), len(names), len(thms)) == (232, 102, 63)
    cap = (FRONT / "Track62.lean").read_text()
    assert re.findall(r"type_of% @([\w.]+)", cap) == thms
    assert re.findall(r"@([\w.]+)", cap.split(" :=")[1]) == thms
    positions = {name: (file, line) for file, line, name, _, _ in rows}
    for doc in DOCS:
        md = (HERE / doc).read_text()
        assert "file"+"://" not in md
        refs = re.findall(r"\[([\w.]+)\]\(\.\./\.\./\.\./RhoFloor/Frontier/(\w+)\.lean#L(\d+)\)", md)
        assert refs and md.count("#L") == len(refs)
        for name, file, line in refs:
            assert positions[name] == (file, int(line)), (doc, name)
        assert "WL62-B1" in md and "WL62-B2" in md
        if doc == DOCS[-1]:
            status = md
            assert [r[0] for r in refs] == list(positions)
    assert record_table(rows) in status
    assert all(sha in status for sha in (*SOURCE.values(), *SHARED.values()))
    for f in DOCS[:2]+("verify_track62.py",):
        assert digest((HERE / f).read_bytes()) in status
    blocks = {key: section(status, key) for key in ("Build", "Audit", "Alignment", "Verifier")}
    assert {k: digest(v.encode()) for k, v in blocks.items()} == RECORDS
    assert blocks["Build"].count(" ".join(WRAP)) == len(FILES)+1
    assert blocks["Build"].count("-DwarningAsError=true") == len(FILES)
    assert "Build completed successfully" in blocks["Build"]
    assert blocks["Alignment"] == f"isDefEq checked all {len(thms)} theorem types in order.\n"
    audit, deps = [], set()
    audit_lines = blocks["Audit"].splitlines()
    summaries = audit_lines[-len(FILES):]
    for line in audit_lines[:-len(FILES)]:
        item, sep, uses = line.partition(" | ")
        assert sep and uses.endswith(".")
        audit.append(item)
        if uses != ".":
            deps.update(uses[:-1].split(", "))
    assert audit[:len(names)] == [NS+n for n in names]
    assert len(set(audit)) == len(audit) == 239
    public = private = 0
    for file, line in zip(FILES, summaries, strict=True):
        match = re.fullmatch(r"RhoFloor\.Frontier\.(\w+) checked (\d+) public and (\d+) private\.", line)
        assert match and match[1] == file
        public += int(match[2])
        private += int(match[3])
    assert (public, private) == (len(audit), 433)
    assert deps == {"propext", "Classical.choice", "Quot.sound"}
    return blocks


def report():
    return "\n".join((check_words(), check_gershgorin(), check_walks(), check_fields(), check_circuits(),
                      check_linear(), check_profile(),
                      "Record    13 source hashes, 232 anchors, 102 public declarations, 672 dependency checks, 63 conjuncts",
                      "Track 62 checks passed.")) + "\n"


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    assert sys.argv[1:] in ([], ["--replay"])
    tree = ast.parse(Path(__file__).read_text())
    defs = {n.name for n in tree.body if isinstance(n, ast.FunctionDef)}
    calls = {n.func.id for n in ast.walk(tree) if isinstance(n, ast.Call) and isinstance(n.func, ast.Name)}
    assert not defs-calls, defs-calls
    rows = inventory()
    blocks = records(rows)
    if sys.argv[1:]:
        assert replay(rows) == {k: blocks[k] for k in ("Build", "Audit", "Alignment")}
    output = report()
    assert output == blocks["Verifier"]
    print(output, end="")


if __name__ == "__main__":
    main()
