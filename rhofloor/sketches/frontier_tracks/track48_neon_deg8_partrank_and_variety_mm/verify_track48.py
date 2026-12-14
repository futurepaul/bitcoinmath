"""Independent finite checks and source audit for the Track 48 formalization.

Run with taskset -c 6 python3 -W error -B verify_track48.py.
Uses the standard library. Matrices and exterior monomials use little-endian bits.
"""
from collections import Counter
from contextlib import redirect_stdout
from io import StringIO
from functools import reduce
from hashlib import sha256
from itertools import combinations, product
from math import comb
from operator import xor
from pathlib import Path
from random import Random
import re
import subprocess
import sys
import tempfile


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def insert(basis, row):
    while row:
        pivot = row.bit_length()
        if pivot not in basis:
            basis[pivot] = row
            return
        row ^= basis[pivot]


def rank(rows):
    basis = {}
    for row in rows:
        insert(basis, row)
    return len(basis)


def rows(a, m, n):
    return tuple((a >> (i*n)) & ((1 << n)-1) for i in range(m))


def transpose(a, m, n):
    return sum(((a >> (i*n+j)) & 1) << (j*m+i) for i in range(m) for j in range(n))


def mm(a, b, n):
    out = 0
    for i, r in enumerate(rows(a, n, n)):
        for j, s in enumerate(rows(b, n, n)):
            if r >> j & 1:
                out ^= s << (n*i)
    return out


def support_nullity(points, variables, degree):
    """Reed–Muller duality via evaluation columns on the allowed support.

    Orthogonality to all monomials through degree N-d-1 is exactly membership
    in RM(d,N). One further layer tests the strict lower bound.
    """
    n = len(points)
    bits = [sum(1 << j for j, x in enumerate(points) if x >> i & 1)
            for i in range(variables)]
    pivots = {}
    answer = [n] if degree == variables else []
    for k in range(variables-degree+1):
        for subset in combinations(range(variables), k):
            col = (1 << n)-1
            for i in subset:
                col &= bits[i]
            insert(pivots, col)
            if len(pivots) == n:
                break
        if k >= variables-degree-1:
            answer.append(n-len(pivots))
    return tuple(answer)


def determinantal_tests():
    for m, n, k, nullity in [(2, 3, 0, 1), (2, 4, 1, 3), (3, 3, 1, 13),
                             (3, 3, 2, 14), (3, 4, 1, 7), (4, 4, 2, 70)]:
        points = [a for a in reversed(range(1 << (m*n))) if rank(rows(a, m, n)) <= k]
        result = support_nullity(points, m*n, n*(m-k))
        require(result == (nullity, 0), f"determinantal RM check {(m,n,k)} {result}")
    # The last example checks the extra spanning claim in the exploration.
    spaces = {frozenset((0, x, y, x ^ y)) for x, y in combinations(range(1, 16), 2)}
    require(len(spaces) == 35 and len(points) == 7576, "4 by 4 counts")
    def incidence(matrices):
        data = [frozenset(rows(a, 4, 4)) for a in matrices]
        return [sum(1 << i for i, s in enumerate(data) if s <= u) for u in spaces]
    a = incidence(points)
    b = incidence(transpose(x, 4, 4) for x in points)
    require(reduce(xor, a) == reduce(xor, b) == (1 << len(points))-1, "incidence parity")
    require((rank(a), rank(b), rank(a+b)) == (35, 35, 69), "indicator span")
    print("Determinantal RM checks passed for 6 shapes/ranks. At 4x4 rank <= 2, degree 7/8 nullities are 0/70 and indicator span has dimension 69.")


def variety_tests():
    for n, size, nullity in [(1, 3, 2), (2, 58, 5), (3, 6168, 16)]:
        N = n*n
        pts = range(1 << N)
        values = [mm(a, b, n) for b in pts for a in pts]
        support = [i for i in reversed(range(len(values))) if not values[i]]
        require(len(support) == size, "zero fibre size")
        result = support_nullity(support, 2*N, N)
        require(result == (nullity, 0), f"zero fibre RM check {n} {result}")
        for c in range(n+1):
            count = c*n
            masks = [3 << i for i in range(0, count-1, 2)]
            if count % 2:
                masks.append(1 << (count-1))
            require(len(masks) == (count+1)//2 and sum(x.bit_count() for x in masks) == count,
                    "OR degree budget")
            live = {v for x, v in enumerate(values) if not any(x & mask for mask in masks)}
            require(live == set(range(0, 1 << N, 1 << count)) and rank(live) == N-count,
                    "OR output dimension")
    print("AB = 0 has minimum degrees 1, 4, 9 for n = 1, 2, 3. All 9 row-erasure cuts have exact output dimension.")


def masks(n, k):
    for subset in combinations(range(n), k):
        yield sum(1 << i for i in subset)


def toggle(items):
    result = set()
    for item in items:
        if item in result:
            result.remove(item)
        else:
            result.add(item)
    return frozenset(result)


def wedge(a, b):
    return toggle(x | y for x in a for y in b if not x & y)


def contract(form, vectors):
    for v in vectors:
        form = toggle(x ^ (1 << i) for x in form for i in range(v.bit_length()) if x & v & (1 << i))
    return form


def gf_forms(s, copies):
    """Coefficients of a field product in the power basis, s = 2 or 3."""
    poly = {2: 0b111, 3: 0b1011}[s]
    forms = [set() for _ in range(s)]
    for block, i, j in product(range(copies), range(s), range(s)):
        v = 1 << (i+j)
        while v.bit_length() > s:
            v ^= poly << (v.bit_length()-s-1)
        x = 2*block*s
        for k, form in enumerate(forms):
            if v >> k & 1:
                form.add((1 << (x+i)) | (1 << (x+s+j)))
    n = 2*s*copies
    for c in range(1, 1 << s):
        w = reduce(xor, (f for i, f in enumerate(forms) if c >> i & 1))
        rows_w = [sum(x ^ (1 << i) for x in w if x >> i & 1) for i in range(n)]
        require(rank(rows_w) == n, "field pencil is not regular")
    return n, forms


def wedge_kernel(n, forms, p, q):
    pairs = [reduce(wedge, fs) for fs in combinations(forms, q)]
    index = {m: i for i, m in enumerate(masks(n, p+2*q))}
    def images():
        for pair in pairs:
            for m in masks(n, p):
                yield sum(1 << index[m | x] for x in pair if not x & m)
    return len(pairs)*comb(n, p)-rank(images())


def exterior_tests():
    rng = Random(48)
    for a, b, length in [(3, 4, 2), (4, 2, 2), (3, 3, 3), (4, 4, 4)]:
        for _ in range(20):
            x, y = (frozenset(rng.sample(list(masks(10, k)), 12)) for k in (a, b))
            vectors = [rng.randrange(1, 1024) for _ in range(length)]
            terms = [wedge(contract(x, [v for i, v in enumerate(vectors) if mask >> i & 1]),
                           contract(y, [v for i, v in enumerate(vectors) if not mask >> i & 1]))
                     for mask in range(1 << length)]
            require(contract(wedge(x, y), vectors) == reduce(xor, terms), "Leibniz sum")
            require(sum(k != 0 and k != a+b-length for k in
                        (a-i.bit_count() for i in range(len(terms)))) ==
                    (1 << length)-(a == length)-(b == length), "endpoint count")
    n, q = gf_forms(2, 7)
    require(wedge_kernel(n, q, 1, 1) == 0 and wedge_kernel(n, q, 2, 1) == 3,
            "lower-degree or symmetric kernel")
    # Every nonzero pencil member has matrix rank 28, hence partition rank >= 14.
    print("80 Leibniz expansions passed. A regular 28-dimensional pencil has kernel dimensions 0 and 3 at degrees 1 and 2.")
    n, q = gf_forms(3, 4)
    require([wedge_kernel(n, q, p, 2) for p in range(3)] == [0, 0, 8],
            "two-fold symbol kernels")
    require(rank(sum(1 << x for x in wedge(u, v)) for u, v in combinations(
        [{x for x in f if x < 64} for f in q], 2)) == 3, "quartic independence")
    # A disjoint pullback. Modulo Q2 times all 2-forms, multiplication by Q1
    # on 2-forms has kernel exactly the span of Q1 and Q2.
    require(wedge_kernel(n, q[:2], 2, 1)-wedge_kernel(n, q[1:2], 2, 1) == 2,
            "disjoint pullback")
    print("Square-free pair kernels have dimensions 0, 0, 8 for p = 0, 1, 2. The tested disjoint pullback has dimension 2.")
    for m in range(13):
        blades = [{3 << (2*i)} for i in range(m)]
        target = reduce(xor, (wedge(x, y) for x, y in combinations(blades, 2)), set())
        result = set()
        for i in range(0, m-1, 2):
            tail = set().union(*blades[i+2:])
            result ^= wedge(blades[i] | tail, blades[i+1] | tail)
        require(target == result, "divided power")
    planes = set()
    for x, y in product(range(16), repeat=2):
        p = tuple(((x >> i & 1) & (y >> j & 1)) ^ ((x >> j & 1) & (y >> i & 1))
                  for i, j in combinations(range(4), 2))
        if any(p):
            planes.add(p)
    vals = [(c ^ d, b ^ c ^ e, f, b) for _, b, c, d, e, f in planes]
    require(len(planes) == 35 and rank(sum(x << i for i, x in enumerate(row)) for row in vals) == 4,
            "Pluecker rank")
    require(any(not any(v[:3]) for v in vals) and all(any(v[:3]) or not v[3] for v in vals),
            "Pluecker common zeros")
    print("Divided-power decompositions passed through m = 12. All 35 planes confirm the pointwise counterexample.")


def diagonal_tests():
    # A 3 by 3 by 3 diagonal cannot be the sum of two arbitrary split tensors.
    terms = {0}
    for i in range(3):
        for a in range(1, 8):
            base = [sum(1 << z for z, t in enumerate(product(range(3), repeat=3))
                        if a >> t[i] & 1 and 3*t[(i+1) % 3]+t[(i+2) % 3] == j)
                    for j in range(9)]
            terms.update(reduce(xor, (b for j, b in enumerate(base) if u >> j & 1), 0)
                         for u in range(1, 512))
    diag = (1 << 0) | (1 << 13) | (1 << 26)
    require(all(diag ^ x not in terms for x in terms), "diagonal split lower bound")
    for s in range(1, 7):
        for c in range(1, 1 << s):
            active = [a for a in range(1 << s) if (a & c).bit_count() % 2]
            require(len(active) == 1 << (s-1) and any(a.bit_count() == 1 for a in active),
                    "simplex active set")
    print("Order-three diagonal needs at least three terms. All nonzero simplex combinations through s = 6 have active unit labels.")


def cut_tests():
    # Factor an actual triple as a (3,3) product by splitting its last blade.
    _, (a, b) = gf_forms(2, 4)
    u, v = {1 << 16}, {1 << 17}
    c, d = wedge(a, u), wedge(b, v)
    h = wedge(u, v)
    require(wedge(c, d) == wedge(a, wedge(b, h)) != set(), "triple witness")
    rng = Random(44048)
    nontrivial = 0
    for _ in range(40):
        x, y, z = (rng.randrange(1 << 18) for _ in range(3))
        vec = (x, y, z)
        # The residual cubic after contraction equals Q0 L0 + Q1 L1
        # modulo the three partials of each pool member.
        l0 = contract(wedge(b, h), vec)
        l1 = reduce(xor, (contract(h, [i]) for i, j, k in [(x, y, z), (y, x, z), (z, x, y)]
                          if contract(a, [j, k])), set())
        cuts = [contract(f, [i]) for f in (a, b) for i in vec] + [l0, l1]
        cuts += [contract(f, p) for f in (c, d) for p in combinations(vec, 2)]
        require(len(cuts) == 4*2+6, "cut count")
        mix = (d if contract(c, vec) else set()) ^ (c if contract(d, vec) else set())
        nontrivial += bool(mix)
        # Check ideal membership in the exterior algebra, with no change of basis.
        index = {m: i for i, m in enumerate(masks(18, 3))}
        def encode(form):
            return sum(1 << index[t] for t in form)
        basis = {}
        for linear in cuts:
            for pair in masks(18, 2):
                insert(basis, encode(wedge(linear, [pair])))
        before = len(basis)
        insert(basis, encode(mix))
        require(len(basis) == before, "triple cut failed")
    require(nontrivial > 0, "only zero mixtures tested")
    print(f"40 triple contractions passed ideal membership after 6 + 4r cuts, including {nontrivial} nonzero mixtures.")


def cascade_tests():
    table = []
    for a, b, c in product(range(2), repeat=3):
        f, g, h = a*b, 1 ^ b ^ c ^ a*c, a ^ b ^ b*c
        require(f*f ^ g*h == a, "quartic wall")
        table.append(1 | (f << 1) | (g << 2) | (h << 3) | (a << 4))
        for t in range(2):
            require((t*a ^ t)*a*b == 0 and (t*a)*b*c ^ (t*b)*a*c == 0, "Boolean lift")
    require(rank(table) == 5, "affine span wall")
    for bits in product(range(2), repeat=11):
        A, B, a, b = bits[:3], bits[3:6], (1, *bits[6:8]), bits[8:]
        dot = lambda f, g: sum(x*y for x, y in zip(f, g, strict=True)) & 1
        rest = [(A[i] ^ a[i]*A[0])*(B[i] ^ b[i]*A[0]) for i in [1, 2]]
        require(dot(A, B) == (dot(a, B) ^ dot(b, A) ^ dot(a, b))*A[0] ^ reduce(xor, rest),
                "pivot cancellation")
    # Check simultaneous prefix preservation with deliberately unsorted birth times.
    births = (3, 1, 0, 2, 2)
    for mask in range(1, 32):
        active = [i for i in range(5) if mask >> i & 1]
        p = max(active, key=births.__getitem__)
        for t in range(4):
            live = [i for i, b in enumerate(births) if b <= t]
            if p not in live:
                continue
            require(set(active) <= set(live), "future dependency")
            for e in range(2):
                x = [j for j in range(32) if (j & mask).bit_count() % 2 == e]
                col = [sum(1 << u for u, j in enumerate(x) if j >> i & 1) for i in live]
                keep = [v for i, v in zip(live, col, strict=True) if i != p]
                old = [a & b for a, b in combinations(col, 2)]
                new = [a & b for a, b in combinations(keep, 2)]
                require(rank(col+old) == rank(col+new), "loss during chronological drop")
    print("Quartic wall, exact Boolean lifts, 2048 pivot identities and chronological substitutions passed.")
    for t in range(257):
        p, u = t*(t-1), t*(t+1)
        threshold = 12*t**3+2*t**2-2*t+2
        require(u*(threshold//2) == 6*t**5+7*t**4+t, "uniform product correction")
        target = 6*t**5+9*t**4+4*t**3+7*t*t+4*t
        peak = 6*u+8*t*p
        charge = lambda r: (8*t+5)*r*(r+1)+2*(6*u+2)*r
        require(charge(p)+2*t*peak+u*(u+5) <= 2*target, "amortized budget")
        for r in {1, max(1, p), max(1, p//2)}:
            require(charge(r)-charge(r-1) == 2*((8*t+5)*r+6*u+2), "drop charge")
    print("Size-dependent potential and uniform product correction passed for t = 0 through 256.")


def weight_tests():
    # All Boolean functions on four variables, degree found by Mobius inversion.
    for f in range(1, 1 << 16):
        anf = f
        for i in range(4):
            step = 1 << i
            mask = sum(1 << j for j in range(16) if j & step)
            anf ^= (anf << step) & mask
        degree = max(i.bit_count() for i in range(16) if anf >> i & 1)
        require(f.bit_count() >= 1 << (4-degree), "RM weight")
    # Mixed nonlinear zero sets on 2-by-2 matrix pairs.
    rng = Random(787)
    outs = [mm(x & 15, x >> 4, 2) for x in range(256)]
    counts = Counter()
    for _ in range(128):
        roots = list(range(256))
        cost = 0
        for d in [2, rng.choice((1, 2))]:
            forms = rng.sample(list(masks(8, d)), 3)
            roots = [x for x in roots if not sum((x & m) == m for m in forms) % 2]
            cost += d
            require(len(roots) >= 1 << (8-cost), "Warning weight")
            dim = rank(outs[x] ^ outs[roots[0]] for x in roots)
            require(dim+cost >= 4, "nonlinear affine output dimension")
            counts[cost] += 1
    require(len(counts) == 3, "degrees not exercised")
    print("All 65535 nonzero four-variable functions passed minimum weight. 256 nonlinear cuts passed Warning and output bounds.")


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRONT = ROOT / "RhoFloor" / "Frontier"
STATUS = FRONT / "TRACK48_LEAN_STATUS.md"
FILES = [FRONT / f"Track48{x}.lean" for x in
         ("PartRankUniversal", "SquareFreeQIdeal", "UnstructuredDeg8MM", "VarietyMM", "")]
ORIGINALS = {
    "SKETCH.md": "00d866c6a67a5af1e2bb447c76e1a7f50f8fb29fb60b8c2e1a7dbfd9de857cff",
    "WISH_PROOFS.md": "ea7678d01ac5f95d41a518a3911bfa04fe5d0d335863d7d0647c867f30e33ff6",
    "probe_track48.py": "4f637de7f1926dddceee6e59eca682f2768e4d27d003d413324d06fa9b7a7f22",
}
CAP_HASH = "c1cbccfc81a9779395c9683f3acdc4ccf85254364c6231592b58e5f0e46809af"
DECL = re.compile(r"^(private )?(def|abbrev|lemma|theorem) ([\w.]+)", re.M)
NAMESPACE = "RhoFloor.Frontier.Track48."
BAD = re.compile(r"sorry|admit|axiom |native_decide|unsafe|implemented_by|extern |"
                 r"maxHeartbeats|maxRecDepth|linter\.", re.I)


def recorded(status, heading):
    return status.split("## " + heading + "\n\n```text\n", 1)[1].split("```", 1)[0]


def source_checks(status):
    for filename, digest in ORIGINALS.items():
        require(sha256((HERE / filename).read_bytes()).hexdigest() == digest, filename)
    require(set(FRONT.glob("Track48*.lean")) == set(FILES), "unexpected modules")
    docs = [STATUS, HERE / "BRIEF.md", HERE / "PROOF_DRAFT.md"]
    for path in [*FILES, STATUS, *HERE.iterdir()]:
        if path.is_file():
            require(b"file:" + b"//" not in path.read_bytes().lower(), f"local URL in {path.name}")
    for path in docs:
        for ref, number in re.findall(r"\(([^()\s]+)#L([0-9]+)\)", path.read_text()):
            target = (path.parent / ref).resolve()
            require(target in FILES, f"unexpected anchor {ref}")
            require(DECL.match(target.read_text().splitlines()[int(number)-1]), f"bad anchor {ref}")
    imports = {"RhoFloor.Frontier.Track44", *("RhoFloor.Frontier." + p.stem for p in FILES)}
    public, headlines, total, lines = {}, [], 0, 0
    for path in FILES:
        text = path.read_text()
        size = len(text.splitlines())
        require(size < 4000 and text.startswith("module\n"), path.name)
        require(not BAD.search(text), f"forbidden token in {path.name}")
        require("@[expose] public section" in text, f"exports {path.name}")
        require(re.findall(r"^set_option (.+)$", text, re.M) ==
                ["autoImplicit false", "relaxedAutoImplicit false"], f"options {path.name}")
        used = re.findall(r"^(.*?\bimport) (\S+)", text, re.M)
        require(used and all(pre == "public import" and mod in imports for pre, mod in used),
                f"imports {path.name}")
        counts = Counter()
        for match in DECL.finditer(text):
            private, kind, name = match.groups()
            counts["private" if private else kind] += 1
            if not private:
                require(name not in public, f"duplicate {name}")
                public[name] = (path.name, 1+text.count("\n", 0, match.start()))
                if kind == "theorem" and path != FILES[-1]:
                    headlines.append(name)
        lines += size
        total += counts.total()
        record = [size, counts["def"], counts["abbrev"], counts["lemma"], counts["theorem"],
                  counts.total()-counts["private"], counts["private"], counts.total()]
        require("| " + path.name + " | " + " | ".join(map(str, record)) + " |" in status,
                f"missing count row for {path.name}")
    anchors = re.findall(r"\[`([\w.]+)`\]\((Track48\w*\.lean)#L(\d+)\)", status)
    require(len(anchors) == len(public) and
            {n: (p, int(i)) for n, p, i in anchors} == public, "declaration index mismatch")
    cap = FILES[-1].read_text().split("theorem track48_master_capstone", 1)[1]
    require(cap.startswith(" :\n"), "outer capstone arguments")
    labels = re.findall(r"^    -- (\w+)$", cap, re.M)
    require(labels == headlines and len(headlines) == 36, "capstone statement list")
    proof = cap.split(" :=\n  ⟨", 1)[1].split("⟩", 1)[0]
    require(proof.split(",\n   ") == ["@" + n for n in headlines], "capstone proof list")
    require(sha256(cap.encode()).hexdigest() == CAP_HASH, "capstone changed since Lean comparison")
    print(f"Provenance 3/3. Hygiene passed for 5 modules, {lines} lines and {total} source declarations.")
    print(f"All {len(public)} public anchors and {len(headlines)} capstone statements and proof terms matched.")
    return public, headlines


def transcript_checks(public, status):
    text = recorded(status, "Lean dependency transcript")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    pattern = re.compile(r"'RhoFloor\.Frontier\.Track48\.([\w.]+)' "
                         r"(?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)\n")
    names = set()
    end = 0
    for match in pattern.finditer(text):
        name, deps = match.groups()
        require(end == match.start() and name not in names, "unexpected dependency output")
        if deps:
            require({x.strip() for x in deps.split(",")} <= allowed, f"extra dependency {name}")
        names.add(name)
        end = match.end()
    require(end == len(text) and set(public) <= names and len(names) == 137, "incomplete dependency audit")
    require(all(n.split(".")[0] in public for n in names-set(public)), "unrecognized generated name")
    print(f"Dependency transcript passed for {len(names)} names including {len(names)-len(public)} generated constants.")
    return text


def lean_replay(headlines, transcript):
    """Optional live check. Run after building the umbrella."""
    names = ",\n".join("    ``" + NAMESPACE + n for n in headlines)
    src = """import RhoFloor.Frontier.Track48
open Lean Lean.Meta Lean.Elab.Command
run_meta do
  let cap ← mkConstWithFreshMVarLevels ``RhoFloor.Frontier.Track48.track48_master_capstone
  let mut ty ← inferType cap
  let names := #[
""" + names + """]
  for i in [:names.size] do
    let name := names[i]!
    let stmt ← inferType (← mkConstWithFreshMVarLevels name)
    let last := i + 1 == names.size
    unless last || ty.isAppOfArity ``And 2 do throwError "expected conjunction"
    let actual := if last then ty else ty.appFn!.appArg!
    unless ← isDefEq actual stmt do throwError "mismatched type for {name}"
    if !last then ty := ty.appArg!
run_cmd do
  let env ← getEnv
  let mut names := #[]
  for (n,_) in env.constants do
    if (`RhoFloor.Frontier.Track48).isPrefixOf n then names := names.push n
  for n in names.qsort (fun x y => x.toString < y.toString) do
    elabCommand (← `(#print axioms $(mkIdent n)))
"""
    with tempfile.TemporaryDirectory() as directory:
        target = Path(directory) / "Audit.lean"
        target.write_text(src)
        cmd = ["systemd-run", "--user", "--scope", "-p", "MemoryMax=8G", "-p", "MemorySwapMax=0",
               "taskset", "-c", "6", "env", "LEAN_NUM_THREADS=1",
               "lake", "env", "lean", "-DwarningAsError=true", str(target)]
        result = subprocess.run(cmd, cwd=ROOT, text=True, capture_output=True, check=False)
        require(result.returncode == 0, result.stderr + result.stdout)
        require(result.stdout == transcript, "live dependency transcript differs")


def run(live=False):
    status = STATUS.read_text()
    public, headlines = source_checks(status)
    transcript = transcript_checks(public, status)
    if live:
        lean_replay(headlines, transcript)
    exterior_tests()
    diagonal_tests()
    cut_tests()
    cascade_tests()
    weight_tests()
    determinantal_tests()
    variety_tests()
    print("Track 48 verification passed.")


if __name__ == "__main__":
    require(sys.argv[1:] in ([], ["--lean"]), "only --lean is supported")
    output = StringIO()
    with redirect_stdout(output):
        run("--lean" in sys.argv)
    require(output.getvalue() == recorded(STATUS.read_text(), "Independent verifier transcript"),
            "verifier transcript differs")
    print(output.getvalue(), end="")
