#!/usr/bin/env python3
"""Exact finite checks. Use --emit-audit to write the standalone Lean driver to stdout."""
import ast
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, permutations, product
from math import comb, factorial
from pathlib import Path
import random
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRONT = ROOT / "RhoFloor" / "Frontier"
BLUEPRINTS = ROOT / "sketches" / "blueprints" / "alien_hunter_7c"
DIGESTS = {
    "ALIEN_HUNT_7C.md": "8ff0cfe01793f0af1c1c91d0c1b7143a757dae80626e0dd8a497d5379e5e094d",
    "STRASSEN_UHLIG_PROOFS_7C.md": "a019279c7dcd0aa077026a0036b8e0415035cbdcefb2e1b0a921037e750ab5dc",
    "probe_alien7c.py": "31a004e31d5d68a7e69650ccc99b77f28348e0ed321928efe80a9fbbf530af62",
}


def require(ok, why):
    if not ok:
        raise AssertionError(why)


def reject(operation, why):
    try:
        operation()
    except AssertionError as exc:
        require(str(exc) == why, f"wrong rejection: {exc}")
        return
    raise AssertionError(f"mutation escaped: {why}")


def sources():
    for name, digest in DIGESTS.items():
        require(sha256((BLUEPRINTS / name).read_bytes()).hexdigest() == digest, name)
    modules = sorted(FRONT.glob("Track72*.lean"))
    names = []
    ban = re.compile(r"sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|maxHeartbeats|maxRecDepth|linter\.", re.I)
    for path in modules:
        text = path.read_text()
        require(len(text.splitlines()) < 1500 and not ban.search(text), path.name)
        if path.stem != "Track72":
            names.extend(re.findall(r"^theorem ([^ ]+)", text, re.M))
    cap = (FRONT / "Track72.lean").read_text()
    listed = re.findall(r"\(type_of% @([^)]+)\)", cap)
    proof = re.findall(r"@([\w.]+)", cap.split(" :=\n", 1)[1])
    require(len(set(names)) == len(names) and sorted(names) == sorted(listed) and listed == proof,
            "capstone coverage")
    require(not any("file:" + "//" in p.read_text() for p in HERE.glob("*.md")), "local URL")
    return [p.stem for p in modules], listed


def audit_driver(modules, names):
    driver = r"""import Lean
import RhoFloor.Frontier.Track72
open Lean Meta Elab Command
run_cmd do
  let modules : Array Name := #[$MODULES]
  let expected : Array Name := #[$NAMES]
  let allow := #[`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  let mut total : Nat := 0
  let mut hidden : Nat := 0
  for mod in modules do
    let some idx := env.getModuleIdx? mod | throwError "missing {mod}"
    let data := env.header.moduleData[idx.toNat]!
    unless data.constNames.size > 0 && data.constNames.size == data.constants.size do
      throwError "missing declarations in {mod}"
    for c in data.constNames do
      let _ ← getConstInfo c
      let deps ← collectAxioms c
      unless deps.all (allow.contains ·) do throwError "bad dependency {c}: {deps}"
      if isPrivateName c then hidden := hidden + 1
      total := total + 1
    logInfo m!"{mod} {data.constNames.size} declarations"
  logInfo m!"PASS {modules.size} modules, {total} declarations, {total-hidden} public, {hidden} private"
  liftTermElabM do
    let cap ← getConstInfo `RhoFloor.Track72.track72_master_capstone
    let mut rest := cap.type
    for i in [:expected.size] do
      let n := expected[i]!
      let mut actual := rest
      if i + 1 < expected.size then
        unless rest.isAppOfArity ``And 2 do throwError "missing conjunct at {i}"
        actual := rest.appFn!.appArg!
        rest := rest.appArg!
      let wanted ← inferType (← mkConstWithFreshMVarLevels n)
      unless ← isDefEq actual wanted do throwError "type mismatch {n}"
    logInfo m!"PASS isDefEq {expected.size}/{expected.size}"
"""
    print(driver.replace("$MODULES", ",\n    ".join("`RhoFloor.Frontier." + x for x in modules))
          .replace("$NAMES", ",\n    ".join("`RhoFloor.Track72." + x for x in names)))


def merge(indices):
    if len(indices) == 2:
        return [tuple(indices)]
    return merge(indices[::2]) + merge(indices[1::2]) + list(zip(indices[1:-1:2], indices[2::2]))


def sorting(indices):
    if len(indices) == 1:
        return []
    h = len(indices) // 2
    return sorting(indices[:h]) + sorting(indices[h:]) + merge(indices)


def bits(x, width):
    return [(x >> j) & 1 for j in range(width)]


class Circuit:
    """All targets fresh. Zero and one are shared constant wires."""

    def __init__(self, n, m):
        self.n, self.m = n, m
        self.base = 2 + (1 << n) * n
        self.ops = []
        self.ands = 0
        self.out = []

    def gate(self, a, b, is_and=False):
        self.ops.append((a, b, is_and))
        self.ands += int(is_and)
        return self.base + len(self.ops) - 1

    def swap(self, s, left, right):
        for i, (a, b) in enumerate(zip(left, right, strict=True)):
            d = self.gate(s, self.gate(a, b), True)
            left[i], right[i] = self.gate(a, d), self.gate(b, d)

    def route(self, rows, schedule, width, tagged=False, fault=None):
        trace = []
        for i, j in schedule:
            # A leaf compares the original table and query tags (0,1).
            a, b = rows[i], rows[j]
            start = int(tagged and a[0] == 0 and b[0] == 1)
            c = 0
            for l in range(start, width):
                d = self.gate(a[l], b[l])
                c = self.gate(c, self.gate(d, self.gate(a[l], c), True))
            if fault == "swap" and not trace:
                c = self.gate(c, 1)
            self.swap(c, a, b)
            trace.append((i, j, c))
        return trace

    def copy_into(self, queries, dest, dirty=False):
        scratch = [0, 1] + [bit for x in queries for bit in bits(x, self.n)]
        require(len(scratch) == self.base, "input width")
        for a, b, mul in self.ops:
            scratch.append(scratch[a] & scratch[b] if mul else scratch[a] ^ scratch[b])
        for i, output in enumerate(self.out):
            dest[i] ^= sum(scratch[w] << l for l, w in enumerate(output))
        for a, b, mul in reversed(self.ops):
            scratch[-1] ^= scratch[a] & scratch[b] if mul else scratch[a] ^ scratch[b]
            require(scratch.pop() == 0, "uncompute")
        if dirty:
            scratch.append(1)
        require(len(scratch) == self.base, "scratch")
        return 2 * self.ands


def debit(n, m):
    size = 1 << n
    count = size * (n*n - n + 4) // 4 - 1
    return count * (2*n + m) + (n*size + 1) * (2*n + 2 + 2*m) + (2*size - 1)*m - size


def build(n, m, table, fault=None):
    c = Circuit(n, m)
    size = 1 << n
    rows = [list(range(2+n*i, 2+n*(i+1))) for i in range(size)]
    trace = c.route(rows, sorting(list(range(size))), n, fault=fault)
    rows = [[0] + bits(i, n) + bits(t, m) for i, t in enumerate(table)] + [
        [1] + row + [0]*m for row in rows]
    tags = c.route(rows, merge(list(range(2*size))), n+1, tagged=True)
    ans = [rows[0][-m:]]
    for row in rows[1:]:
        control = 0 if fault == "scan" else row[0]
        ans.append([c.gate(w, c.gate(control, z, True))
                    for w, z in zip(row[-m:], ans[-1], strict=True)])
    for i, j, s in reversed(tags):
        c.swap(s, ans[i], ans[j])
    c.out = ans[size:]
    for i, j, s in reversed(trace):
        c.swap(0 if fault == "undo" else s, c.out[i], c.out[j])
    require(c.ands == debit(n, m) + (fault == "count"), "debit")
    return c


def verify_call(c, table, xs):
    dest = [0] * len(xs)
    c.copy_into(xs, dest)
    require(dest == [table[x] for x in xs], "lookup")
    return dest


def circuits():
    rng = random.Random(72007)
    count = clean = 0
    for table in product(range(2), repeat=4):
        c = build(2, 1, table)
        for xs in product(range(4), repeat=4):
            verify_call(c, table, xs)
            count += 1
    for n in range(1, 6):
        size = 1 << n
        table = [rng.randrange(2) for _ in range(size)]
        c = build(n, 1, table)
        for r in range(n+2):
            xs = [rng.randrange(size) for _ in range(1 << r)]
            padded = xs + [0] * (-len(xs) % size)
            for j in range(0, len(padded), size):
                verify_call(c, table, padded[j:j+size])
                count += 1
        for _ in range(4):
            perm = list(range(size))
            rng.shuffle(perm)
            inv = [perm.index(i) for i in range(size)]
            forward, backward = build(n, n, perm), build(n, n, inv)
            x, y = [rng.randrange(size) for _ in range(size)], [0]*size
            expected = [perm[i] for i in x]
            cost = forward.copy_into(x, y) + backward.copy_into(y, x)
            require(x == [0]*size and y == expected and cost == 4*debit(n, n), "cleanup")
            clean += 1
    table = [2, 3, 0, 1]
    for fault in ("swap", "scan", "undo"):
        c = build(2, 2, table, fault)
        reject(lambda: [verify_call(c, table, xs) for xs in product(range(4), repeat=4)], "lookup")
    reject(lambda: build(2, 2, table, "count"), "debit")
    reject(lambda: c.copy_into([0]*4, [0]*4, dirty=True), "scratch")
    print(f"lookup {count} batches, cleanup {clean} permutations, 5 mutations rejected")


def uhlig(f, x, y, n, mutate=False):
    a, b = x >> (n-1), y >> (n-1)
    bit = 1 << (n-1)
    x, y = x % bit, y % bit
    u = x ^ ((x ^ y) & (-a))
    v = x ^ y ^ u
    left, right, parity = f[u], f[bit+v], f[y] ^ f[y+bit]
    swap = a & (left ^ right)
    ans = left ^ swap, right ^ swap ^ ((1 ^ a ^ b ^ mutate) & parity)
    require(ans == (f[x+a*bit], f[y+b*bit]), "Uhlig")


def ordered_bits(n, m, k):
    return k*(2*n+k+1) + m*(n+k+1)


def lower_count(n, target, bad=False):
    k = target - 1
    require(ordered_bits(n, 1, k) < 2**n + (4 if not bad else 0)*k, "normalization")
    require(ordered_bits(n, 1, k+1) >= 2**n + 4*(k+1), "next budget")


def clean_count(n, t, w):
    k = t+n-w
    charge = t*(2*(w+1)+w*(w+2)+1)+n*(w+1)
    peak = max(ordered_bits(n, n, k), charge)
    require(w >= n and k >= 0 and 15*(peak+1)+22*2**n < 15*n*2**n, "two counts")


def arithmetic():
    checks = 0
    for f in product(range(2), repeat=8):
        for x, y in product(range(8), repeat=2):
            uhlig(f, x, y, 3)
            checks += 1
    reject(lambda: uhlig([0, 1], 0, 0, 1, True), "Uhlig")
    for n, target in [(27, 11560), (40, 1048538)]:
        lower_count(n, target)
        require(4*debit(n, 1) + 4*(1 << n) - 8 ==
                (1 << n)*(2*n**3+7*n*n+23*n+12), "scalar polynomial")
    reject(lambda: lower_count(27, 11560, True), "normalization")
    reject(lambda: lower_count(27, 11564), "normalization")
    for n, t, w in [(28, 84397, 160), (40, 6511033, 2200)]:
        clean_count(n, t, w)
        require(4*debit(n, n) + 4*(1 << n) - 8 ==
                (1 << n)*(3*n**3+13*n*n+28*n), "permutation polynomial")
    reject(lambda: clean_count(28, 84397, 500), "two counts")
    require(27183**15 < 2**22 * 10000**15, "exp estimate")
    for n in range(27, 301):
        p4 = 2*n**3+7*n*n+23*n+12
        require(ordered_bits(n, 1, p4//4) < 1 << n, "scalar growth")
        if n > 27:
            require(ordered_bits(n, n, 3*n**3+13*n*n+28*n) < 26*2**n, "clean growth")
    f = [0, 1, 2, 4, 3, 6, 7, 5]
    for mask in range(1, 8):
        truth = [(mask & value).bit_count() % 2 for value in f]
        require(any(truth[i] ^ truth[j] ^ truth[i ^ j] ^ truth[0]
                    for i, j in combinations((1, 2, 4), 2)), "affine combination")
    print(f"Uhlig {checks} pairs, growth 27..300, 4 numerical witnesses, 4 mutations rejected")


def rank(rows):
    """Exact sparse row elimination over the rationals."""
    pivots = {}
    for raw in rows:
        row = {key: Fraction(x) for key, x in raw.items() if x}
        while row:
            col = min(row)
            if col not in pivots:
                pivots[col] = {key: x / row[col] for key, x in row.items()}
                break
            factor = row[col]
            for key, x in pivots[col].items():
                val = row.get(key, 0) - factor*x
                if val:
                    row[key] = val
                else:
                    row.pop(key, None)
    return len(pivots)


def sign(p):
    return (-1)**sum(x > y for x, y in combinations(p, 2))


def check_marginals(m, table):
    require(sum(x*x for x in table.values()) == factorial(m), "mass")
    for a in range(m):
        by_tail = {}
        for p, x in table.items():
            by_tail.setdefault(p[:a] + p[a+1:], {})[p[a]] = x
        gram = [[0]*m for _ in range(m)]
        for d in by_tail.values():
            for (i, x), (j, y) in product(d.items(), repeat=2):
                gram[i][j] += x*y
        for i, j in product(range(m), repeat=2):
            require(m*gram[i][j] == (i == j)*factorial(m), "marginal")


def cut_rank(m, mask, table):
    split = {}
    for p, x in table.items():
        row = tuple(p[i] for i in range(m) if mask >> i & 1)
        col = tuple(p[i] for i in range(m) if not (mask >> i & 1))
        split.setdefault(row, {})[col] = x
    require(rank(split.values()) == comb(m, mask.bit_count()), "cut")


def mm(a, b):
    return [[sum(x*y for x, y in zip(row, col, strict=True)) for col in zip(*b, strict=True)]
            for row in a]


def order_three(mutate=None):
    terms = [
        ((0, -1, -1), (1, 0, 0), (0, 0, 1)),
        ((1, 0, -1), (0, 1, 0), (1, 1, 1)),
        ((1, 1, 0), (0, 0, 1), (1, 0, 0)),
        ((0, 0, 1), (1, 1, 0), (0, 1, 1)),
        ((1, 0, 0), (0, 1, 1), (-1, -1, 0)),
    ]
    if mutate == "five":
        terms.pop()
    mats = [[[1, 0], [0, -1]], [[0, 1], [0, 0]], [[0, 0], [1, 0]]]
    if mutate == "trace":
        mats[0][0][0] = 0
    for i, j, k in product(range(3), repeat=3):
        perm = int(len({i, j, k}) == 3)
        det = perm * sign((i, j, k))
        glynn = 0
        for s, t in product((1, -1), repeat=2):
            row = (1, s, t)
            glynn += s*t*row[i]*row[j]*row[k]
        require(glynn == (5 if mutate == "Glynn" else 4)*perm, "Glynn")
        require(sum(x[i]*y[j]*z[k] for x, y, z in terms) == det, "five")
        mat = mm(mm(mats[i], mats[j]), mats[k])
        require(mat[0][0] + mat[1][1] == det, "trace")
    inverse = [[-1, 1, 1], [1, -1, 1], [1, 1, -1]]
    a, b = [mm(inverse, [[int(len({i, j, k}) == 3) for k in range(3)] for j in range(3)])
            for i in range(2)]
    require(mm(a, b) != mm(b, a), "commutator")
    eps = {p: sign(p) for p in permutations(range(3))}
    for signed in (False, True):
        rows = []
        for i, j in product(range(3), repeat=2):
            row = {}
            for k, l in product(range(3), repeat=2):
                row[k, l] = sum(eps.get((i, p, k), 0) * (eps.get((p, j, l), 0) if signed
                                else int(len({p, j, l}) == 3)) for p in range(3))
            rows.append(row)
        require(rank(rows) == 8 + signed, "Koszul")


def tensors():
    cuts = modes = 0
    for m in range(2, 7):
        for signed in (False, True):
            table = {p: sign(p) if signed else 1 for p in permutations(range(m))}
            check_marginals(m, table)
            modes += m
            for mask in range(1 << m):
                cut_rank(m, mask, table)
                cuts += 1
    order_three()
    for fault in ("five", "Glynn", "trace"):
        reject(lambda: order_three(fault), fault)
    table = {p: 1 for p in permutations(range(4))}
    table[(0, 1, 2, 3)] = -1
    reject(lambda: cut_rank(4, 3, table), "cut")
    table[(0, 1, 2, 3)] = 2
    reject(lambda: check_marginals(4, table), "mass")
    print(f"tensors {cuts} cuts, {modes} marginals, Koszul ranks 8/9, 5 mutations rejected")


def main():
    tree = ast.parse(Path(__file__).read_text())
    definitions = {f.name for f in tree.body if isinstance(f, ast.FunctionDef)}
    used = {n.id for n in ast.walk(tree) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load)}
    require(not definitions - used, definitions - used)
    modules, names = sources()
    if sys.argv[1:] == ["--emit-audit"]:
        audit_driver(modules, names)
        return
    require(len(sys.argv) == 1, "expected --emit-audit or no arguments")
    circuits()
    arithmetic()
    tensors()
    print(f"PASS {len(definitions)} defs, 0 unused, {len(modules)} modules, "
          f"{len(names)} capstone components, 3 unchanged blueprints")


if __name__ == "__main__":
    main()
