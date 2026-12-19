"""Independent v1 certificate replay. See README.md for the mathematical contracts."""
import argparse
import hashlib
import json
import sys
from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd
from pathlib import Path


class Failure(ValueError):
    def __init__(self, name, detail):
        self.name = name
        super().__init__(f"{name}: {detail}")


def need(ok, name, detail):
    if not ok:
        raise Failure(name, detail)


def fields(obj, names, where):
    need(type(obj) is dict and set(obj) == set(names.split()), "shape", f"{where} expects {names}")


def seq(value, low, high, where):
    need(type(value) in (tuple, list) and low <= len(value) <= high,
         "shape", f"{where} expects {low}..{high} entries")
    return value


def integer(x, low, high, where):
    need(type(x) is int and low <= x <= high, "integer", f"{where} expects {low}..{high}")
    return x


def pair(x):
    return (x.numerator, x.denominator)


def rational(entry, where):
    a, b = seq(entry, 2, 2, where)
    integer(a, -10**60, 10**60, where)
    integer(b, 1, 10**60, where)
    need(gcd(a, b) == 1, "reduced", where)
    return Fraction(a, b)


def check_lp(d, p, w):
    fields(d, "rows cols", "domain")
    fields(p, "A b c bound strict", "problem")
    fields(w, "y", "witness")
    m, n = integer(d["rows"], 1, 256, "rows"), integer(d["cols"], 1, 256, "cols")

    def vector(row, size, label):
        return tuple(rational(a, f"{label}[{j}]") for j, a in enumerate(seq(row, size, size, label)))

    A = tuple(vector(row, n, f"A[{i}]") for i, row in enumerate(seq(p["A"], m, m, "A")))
    b, c = vector(p["b"], m, "b"), vector(p["c"], n, "c")
    bound = rational(p["bound"], "bound")
    need(type(p["strict"]) is bool, "shape", "strict expects a Boolean")
    last = -1
    lhs, cost = [Fraction()] * n, Fraction()
    for item in seq(w["y"], 0, m, "y"):
        i, q = seq(item, 2, 2, "sparse row")
        last = integer(i, last + 1, m - 1, "increasing row index")
        y = rational(q, f"y[{i}]")
        need(y > 0, "nonnegative", f"stored y[{i}]={y} must be positive, omit zeros")
        cost += y * b[i]
        for j, a in enumerate(A[i]):
            lhs[j] += y * a
    for j, (a, target) in enumerate(zip(lhs, c)):
        need(a >= target, "dominance", f"column {j}: {a} < {target}")
    slack = bound - cost
    need(slack > 0 if p["strict"] else slack >= 0, "slack",
         f"bound minus dual cost = {slack}, strict={p['strict']}")
    return dict(cost=pair(cost), slack=pair(slack), surplus=[pair(a-t) for a, t in zip(lhs, c)])


def sign(i):
    return 1 - 2 * (i.bit_count() % 2)


def check_puncture(d, p, w):
    fields(d, "bits", "domain")
    fields(p, "identity", "problem")
    fields(w, "weights", "witness")
    n = 2**integer(d["bits"], 2, 8, "bits")
    weights = seq(w["weights"], n//2, n//2, "weights")
    # Push forward the signed prefix weights to both endpoints. Work in
    # integers after multiplying all measures by the punctured cube size.
    row_g = [0] * n
    col_g, row_e, col_e = row_g.copy(), row_g.copy(), row_g.copy()
    for u, a in enumerate(weights):
        integer(a, -1, 1, f"weights[{u}]")
        c = 2*u + 1
        for x, coeff in ((2*u, a), (c, -a)):
            for y in range(n):
                g = (n-1) * coeff * (y == c)
                e = coeff * ((y != 0) - (n-1) * (y == c))
                target = sign(x) * (y != 0)
                need(g + e == target, "contrast", f"({x},{y}): G+E={g+e}, expected {target}")
                row_g[x] += g
                col_g[y] += g
                row_e[x] += e
                col_e[y] += e
    for x in range(n):
        need((row_g[x], col_g[x], row_e[x], col_e[x]) == ((n-1)*sign(x), 0, 0, 0),
             "marginals", f"coordinate {x}")
    return dict(cells=n*n, scale=n-1)


def check_rank_one(d, p, w):
    fields(d, "prime rows cols", "domain")
    fields(p, "identity matrix", "problem")
    fields(w, "left right", "witness")
    q = integer(d["prime"], 2, 3, "prime")
    m, n = integer(d["rows"], 1, 128, "rows"), integer(d["cols"], 1, 128, "cols")

    def residues(items, k):
        return tuple(integer(x, 0, q-1, "residue") for x in seq(items, k, k, "vector"))

    left, right = residues(w["left"], m), residues(w["right"], n)
    support = set()
    for i, row in enumerate(seq(p["matrix"], m, m, "matrix")):
        for j, x in enumerate(residues(row, n)):
            v = left[i] * right[j] % q
            need(x == v, "outer_product", f"({i},{j}): got {v}, expected {x}")
            if x:
                support.add(j)
    need(support, "nonzero", "zero matrix has rank zero")
    return dict(rank=1, support=sorted(support))


def cube(n):
    full = (1 << (1 << n)) - 1
    return full, tuple(full ^ (full // (1 + (1 << (1 << j)))) for j in range(n))


def meet(full, masks, letters):
    value = full
    for t in letters:
        value &= masks[t-1] if t > 0 else full ^ masks[-t-1]
    return value


def neg(word):
    return tuple(-t for t in word)


def signed(names, limit):
    for k in range(limit + 1):
        for ids in combinations(names, k):
            for values in product(*[(t, -t) for t in ids]):
                yield frozenset(values)


def letters(word, n, limit, label, minimum=0):
    ts = tuple(integer(t, -n, n, label) for t in seq(word, minimum, limit, label))
    need(0 not in ts and len(set(map(abs, ts))) == len(ts), "literals", label)
    return ts


def flag_prefix(live, count):
    lines = []
    for i in range(count):
        j = 3*i
        lines.extend([((live+j+1,), ()), ((live+j+2,), ()), ((live+j+3,), (j, j+1))])
    return lines


def dictionary(d, p):
    """Give each flag a fresh split bit. Project it only at the designated inference."""
    bits, live = d["bits"], d["live"]
    full, raw = cube(bits)
    signs = list(raw[:live])
    flags = []
    cap = d["input_width"] - 1
    for i, parts in enumerate(seq(p["flags"], 1, 64, "flags")):
        left, right = (letters(x, bits, cap, f"flag {i}") for x in seq(parts, 2, 2, "split"))
        clause = set(left + right)
        need(clause and not clause.intersection(neg(clause)), "split", f"flag {i}")
        value = full ^ meet(full, raw, neg(clause))
        flags.append(value)
        signs.extend([None, None, value])  # private inputs cannot occur after the prefix
    covered, joints = set(), []
    for i, js in enumerate(seq(p["joints"], 0, 64, "joints")):
        ids = {integer(j, 0, len(flags)-1, "joint member") for j in seq(js, 2, 3, "joint")}
        need(len(ids) == len(js), "joint", f"repeated member in joint {i}")
        # Common tail D and distinct leading guards g give the single
        # threshold |ids| sum(D) >= sum(neg g), as in 60N.
        rows = [tuple(dict.fromkeys(sum((tuple(x) for x in p["flags"][j]), ()))) for j in js]
        need(all(row[1:] == rows[0][1:] for row in rows), "joint", f"joint {i} tails differ")
        letters([row[0] for row in rows] + list(rows[0][1:]), bits, bits, "joint guards")
        value = full
        for j in ids:
            value &= flags[j]
        covered.update(ids)
        joints.append(value)
        signs.append(value)
    seen = {0, full}
    for i, value in enumerate(signs, 1):
        if value is not None:
            need(value not in seen, "distinct", f"constant, equal or opposite sign {i}")
            seen.update((value, full ^ value))
    # Every paid name can be strengthened to one of these actual paid
    # signs for unit cost. Retaining dominated resources is harmless.
    resources = [v for i, v in enumerate(flags) if i not in covered] + joints
    resources = [a for a in resources if not any(a != b and a & b == b for b in resources)]
    return full, signs, resources


def check_lines(d, p, w, full, signs):
    live, width, n = d["live"], d["width"], len(signs)
    length = integer(p["line_count"], 1, 512, "line_count")
    lines = seq(w["lines"], length, length, "lines")
    prefix = flag_prefix(live, len(p["flags"]))
    need(len(prefix) < length, "prefix", "no body")
    used, names, extracted, values, clauses = set(), set(), set(), [], []
    for i, line in enumerate(lines):
        c, refs = seq(line, 2, 2, f"line {i}")
        c = letters(c, n, width, f"line {i}")
        refs = tuple(integer(j, 0, i-1, f"premise at {i}") for j in seq(refs, 0, 2, "premises"))
        used.update(refs)
        names.update(map(abs, c))
        clauses.append(c)
        if i < len(prefix):
            need((c, refs) == prefix[i], "prefix", f"line {i}")
            values.append(signs[c[0]-1])
        else:
            need(refs and len(set(refs)) == len(refs)
                 and all(signs[abs(t)-1] is not None for t in c)
                 and all(values[j] is not None for j in refs), "scope", f"line {i}")
            failure = meet(full, signs, neg(c))
            values.append(full ^ failure)
            for j in refs:
                failure &= values[j]
            need(not failure, "inference", f"line {i}, raw assignment {(failure & -failure).bit_length()-1}")
        for choice in product(*(clauses[j] for j in refs)):
            word = frozenset(choice + neg(c))
            if not word.intersection(neg(word)):
                extracted.add(word)
    need(not clauses[-1] and all(clauses[:-1]), "empty_clause", "only the last line must be empty")
    need(used == set(range(length-1)) and names == set(range(1, n+1)), "coverage", "unused line or name")
    fixed = set()
    while True:
        residual = {word - fixed for word in extracted if not fixed.intersection(neg(word))}
        gain = {-next(iter(word)) for word in residual if len(word) == 1}
        need(frozenset() not in residual and not gain.intersection(neg(gain)), "peel", "conflicting units")
        if not gain:
            break
        fixed.update(gain)
    need(fixed == set(range(live+1, n+1)), "peel", "expected exactly all paid signs")
    return {v for v in residual if not any(t < v for t in residual)}


def saturation(d, bans, full, masks, resources):
    cap = d["width"] + 2
    live = d["live"]
    budget = sum(2**k * comb(live, k) * sum(comb(len(resources), j) for j in range(cap-k+1))
                 for k in range(cap+1))
    need(budget <= 3000000, "limit", f"{budget} projected cases")
    layers = [[full]] + [[] for _ in range(cap)]
    for resource in resources:
        for k in range(cap, 0, -1):
            layers[k].extend(mask & resource for mask in layers[k-1])
    for v in signed(range(1, live+1), cap):
        mask = meet(full, masks, v)
        obstructed = any(not (mask & a) for layer in layers[:cap-len(v)+1] for a in layer)
        expected = any(b <= v for b in bans)
        need((not obstructed or expected) and (v not in bans or obstructed), "saturation",
             f"word {sorted(v)}: obstruction={obstructed}, expected {expected}")
    return budget


def trials(d, bans):
    n = d["live"]
    full, masks = cube(n)
    names = range(1, n+1)
    forbidden = [(w, meet(full, masks, w)) for w in bans]
    union = 0
    for _, mask in forbidden:
        union |= mask
    need(union == full, "cover", "a formal live valuation satisfies all bans")
    counts = [0] * (d["seed_cap"]+1)
    imports = 0
    passes = [{} for _ in counts]
    for seed in signed(names, d["seed_cap"]):
        if any(w <= seed for w in bans):
            continue
        pins, step = seed, 0
        while True:
            step += 1
            models = meet(full, masks, pins)
            for w, mask in forbidden:
                if len(w - pins) <= d["oracle"]:
                    models &= full ^ mask
            need(models, "backbone", f"seed {sorted(seed)}, pins {sorted(pins)}: unsatisfiable")
            gain = frozenset(i if models & masks[i-1] else -i for i in names
                             if models & masks[i-1] in (0, models)) - pins
            if not gain:
                break
            need(seed, "backbone", f"unseeded import {sorted(gain)}")
            pins |= gain
            imports += len(gain)
        counts[len(seed)] += 1
        histogram = passes[len(seed)]
        histogram[step] = histogram.get(step, 0) + 1
    return counts, imports, passes


def check_stall(d, p, w):
    fields(d, "bits live width input_width oracle seed_cap", "domain")
    fields(p, "flags joints bans line_count", "problem")
    fields(w, "lines", "witness")
    bits = integer(d["bits"], 1, 14, "bits")
    live = integer(d["live"], 1, min(12, bits), "live")
    width = integer(d["width"], 2, 3, "width")
    integer(d["input_width"], 2, 4, "input_width")
    integer(d["oracle"], 2, 3, "oracle")
    integer(d["seed_cap"], 0, width-1, "seed_cap")
    full, masks, resources = dictionary(d, p)
    found = check_lines(d, p, w, full, masks)
    raw = seq(p["bans"], 1, 512, "bans")
    bans = {frozenset(letters(v, live, width+2, "ban", 2)) for v in raw}
    need(len(bans) == len(raw) and found == bans, "extraction", "wrong residual antichain")
    cases = saturation(d, bans, full, masks, resources)
    counts, imports, passes = trials(d, bans)
    return dict(lines=p["line_count"], signs=len(masks), words=len(bans), projected_cases=cases,
                stable_by_seed_size=counts, imports=imports, passes=passes)


# The obligation schedule is fixed by version and kind. The sender cannot
# choose a weaker subset, even after recomputing the envelope digest.
CHECKS = {
    "lp_rational": (check_lp, ("reduced", "nonnegative", "dominance", "slack")),
    "stall_proof": (check_stall, ("split", "joint", "distinct", "prefix", "scope", "inference",
                                 "empty_clause", "coverage", "peel", "extraction",
                                 "saturation", "cover", "backbone")),
    "paired_puncture": (check_puncture, ("contrast", "marginals")),
    "rank_one": (check_rank_one, ("outer_product", "nonzero")),
}


def kind_of(family, p):
    if family == "finite_identity":
        need(type(p) is dict and p.get("identity") in ("paired_puncture", "rank_one"),
             "identity", "unknown identity")
        return p["identity"]
    need(family in ("stall_proof", "lp_rational"), "family", "unknown certificate family")
    return family


def digest(doc):
    payload = {k: v for k, v in doc.items() if k != "binding"}
    return hashlib.sha256(json.dumps(payload, sort_keys=True, separators=(",", ":"),
                                     allow_nan=False).encode("ascii")).hexdigest()


def make(family, domain, problem, witness):
    kind = kind_of(family, problem)
    doc = dict(version=1, family=family, domain=domain, problem=problem, witness=witness,
               obligations=CHECKS[kind][1])
    doc["binding"] = digest(doc)
    return doc


def replay(doc):
    fields(doc, "version family domain problem witness obligations binding", "certificate")
    integer(doc["version"], 1, 1, "version")
    kind = kind_of(doc["family"], doc["problem"])
    checker, schedule = CHECKS[kind]
    need(tuple(seq(doc["obligations"], 1, 32, "obligations")) == schedule,
         "obligations", "wrong schedule")
    need(doc["binding"] == digest(doc), "binding", "canonical SHA-256 mismatch")
    return checker(doc["domain"], doc["problem"], doc["witness"])


def corrupt(doc):
    """Rebind the damage, so a digest failure cannot pass as a mathematical test."""
    bad = json.loads(json.dumps(doc))
    w = bad["witness"]
    kind = kind_of(doc["family"], doc["problem"])
    if kind == "lp_rational":
        w["y"] = [[0, [-1, 1]]]
        expected = "nonnegative"
    elif kind == "stall_proof":
        w["lines"][-1] = [[], [2]]  # one nonconstant flag alone cannot imply false
        expected = "inference"
    elif kind == "paired_puncture":
        w["weights"][0] *= -1
        expected = "contrast"
    else:
        w["left"] = [0] * len(w["left"])
        expected = "outer_product"
    bad["binding"] = digest(bad)
    return bad, expected


def verify(doc):
    result = replay(doc)
    bad, expected = corrupt(doc)
    try:
        replay(bad)
    except Failure as exc:
        need(exc.name == expected, "self_test", f"expected {expected}, got {exc}")
        return dict(status="checked witness", binding=doc["binding"], family=doc["family"],
                    obligations=doc["obligations"], negative_control=expected, result=result)
    raise Failure("self_test", "damaged witness survived")


def lp(A, b, c, y, bound=0, strict=True):
    return make("lp_rational", dict(rows=len(A), cols=len(c)),
                dict(A=[list(map(pair, row)) for row in A], b=list(map(pair, b)),
                     c=list(map(pair, c)), bound=pair(bound), strict=strict),
                dict(y=[(i, pair(v)) for i, v in enumerate(y) if v]))


def main_leaf():
    # 60N (2), t=1 side. x=(a,b,t,left,right). Last row is the input slack.
    return lp([(-1,-1,0,0,0), (0,0,-1,0,0), (0,0,0,-1,0), (0,0,0,0,1), (1,1,2,2,-2)],
              [-1,-1,-1,0,4], [0]*5, [Fraction(1,2), 1, 1, 1, Fraction(1,2)])


def branch_prices():
    # 60F (13)-(15). First-moment calculation in integer exponent * mass
    # units. Keep ties and right limits separate at each marginal atom.
    o, v, g, e, mass = 100000, 62220, 24440, 2, 10000000
    fx = fy = mx = my = 0
    atoms = []
    cx = 2*o - v + 2*e
    for t in range(0, g, 100):
        cy = cx - 2*g + 2*t
        s = (4*o - 4*v - 2*g + 2*t)*mass - cx*fx - mx - cy*fy - my
        if fx < mass:
            dx, dy = min(mass-fx, s//(cx+t)), 0
        else:
            dx, dy = 0, min(530000-fy, s//(cy+t))
        need(min(dx, dy) >= 0, "mass", f"negative allocation at {t}")
        if dx or dy:
            atoms.append((t, dx, dy))
        fx, fy, mx, my = fx+dx, fy+dy, mx+t*dx, my+t*dy
    need((fx, fy) == (mass, 530000), "mass", "incomplete marginals")
    my += (mass-fy)*g
    u = (3*v + 2*e - 2*o)*mass + mx + 2*o*fy
    r = (6*v + 4*e - 4*o)*mass + mx + my
    mixed, split = [], []
    x = y = sx = sy = 0
    for t, dx, dy in atoms + [(g, 0, 0)]:
        for right in range(1 if t == g else 2):
            x, y, sx, sy = x+right*dx, y+right*dy, sx+right*t*dx, sy+right*t*dy
            jy = (cx-2*g+2*t)*y + sy
            mixed.append((5*v + 2*g - 2*t + 2*e - 4*o)*mass + mx + jy)
            split.append((4*v + 2*g - 2*t - 4*o)*mass + jy + cx*x + sx)
    return len(split), [Fraction(z, mass*o) for z in (u, r, max(mixed), max(split))]


def branch_lp():
    # A nonnegative mixture of total mass at least one has strict negative price.
    _, costs = branch_prices()
    return lp([[-1]*4], [-1], costs, [-max(costs)])


def puncture(bits=5):
    return make("finite_identity", dict(bits=bits), dict(identity="paired_puncture"),
                dict(weights=[sign(u) for u in range(2**(bits-1))]))


def partners():
    # 60S partners(): project away the sampled coordinate of (a,b,b,0).
    rows = [(b,b,0) for a,b in product(range(3), repeat=2)]
    return make("finite_identity", dict(prime=3, rows=9, cols=3),
                dict(identity="rank_one", matrix=rows), dict(left=[r[0] for r in rows], right=(1,1,0)))


class ProofBuilder:
    """Untrusted proposal helpers. Use symbolic references until the prefix size is known."""
    def __init__(self, live):
        self.live, self.flags, self.joints, self.body = live, [], [], []

    def flag(self, row, duplicate=False):
        self.flags.append((row, row) if duplicate else (row[:2], row[2:]))
        return ("flag", len(self.flags)-1)

    def line(self, c, *refs):
        self.body.append((c, refs))
        return ("body", len(self.body)-1)

    def joint(self, ids, a, b):
        self.joints.append([i for _, i in ids])
        return self.line(("joint", len(self.joints)), a, b)

    def finish(self, bits, width, input_width, seed_cap, bans):
        lines = flag_prefix(self.live, len(self.flags))
        offset = len(lines)
        for c, refs in self.body:
            if c and c[0] == "joint":
                c = (self.live + offset + c[1],)
            lines.append((c, [3*i+2 if kind == "flag" else offset+i for kind, i in refs]))
        return make("stall_proof", dict(bits=bits, live=self.live, width=width, input_width=input_width,
                                        oracle=width, seed_cap=seed_cap),
                    dict(flags=self.flags, joints=self.joints, bans=bans, line_count=len(lines)),
                    dict(lines=lines))


def cycle():
    # 52N (8), topologically sorted with all private splits first.
    p = ProofBuilder(3)
    clauses = [(-1,2), (-2,3), (-3,1)]
    a, b, c = [p.line(row, p.flag((-i,), True), p.flag((i,)+row, True))
               for i, row in enumerate(clauses, 4)]
    pos = p.line((1,2), p.flag((1,2,3), True), c)
    minus = p.line((-1,-2), p.flag((-1,-2,-3), True), b)
    mid = p.line((1,-2), b, c)
    t, f = p.line((1,), mid, pos), p.line((-1,), a, minus)
    p.line((), t, f)
    return p.finish(6, 2, 4, 0, [neg(c) for c in clauses]+[(-1,-2,-3), (1,2,3)])


def ten_signs():
    # 60N loop 5. Only this proposal knows the guarded path construction.
    root = (-7,4,3)
    first = [(1,-7,3), (-1,4,-2), (3,5,-7), (1,-2,-7)]
    blocks = [(1,2,3), (-1,4,5), (-2,-4,6), (-3,-5,-6)]
    mid = blocks[:2] + [(-2,5,6), (4,-7,-6)]
    corners = list(product((8,-8), (9,-9), (10,-10)))
    steps = [(root, d) for d in first] + list(zip(first, mid)) + list(zip(mid[2:], blocks[2:]))
    steps += [(blocks[i], neg(z)) for i,z in zip((0,1,2,3,3,2,1,0), corners)]
    p = ProofBuilder(10)
    bans = [neg(root)]
    proved = {root: p.line(root, p.flag((-11,)), p.flag((11,)+root))}
    for old, new in steps:
        guards = [t for t in old if t not in new]
        bans.extend((u,)+neg(new) for u in guards)
        ids = [p.flag((-u,)+new) for u in guards]
        ref = ids[0]
        for i in range(1, len(ids)):
            ref = p.joint(ids[:i+1], ref, ids[i])
        proved[new] = p.line(new, proved[old], ref)
    level = [(neg(z), proved[neg(z)]) for z in corners]
    while len(level) > 1:
        level = [(c[:-1], p.line(c[:-1], a, b))
                 for (c, a), (_, b) in zip(level[::2], level[1::2])]
    return p.finish(11, 3, 3, 2, bans)


EXAMPLES = {"60n-leaf": main_leaf, "60f-prices": branch_lp, "55x": puncture,
            "60s": partners, "52n": cycle, "60n": ten_signs}


def unique(items):
    obj = dict(items)
    need(len(obj) == len(items), "json", "duplicate object key")
    return obj


def reject_number(value):
    raise Failure("json", f"non-integer {value[:48]}")


def read(path):
    with open(path, "rb") as stream:
        data = stream.read(2**20 + 1)
    need(len(data) <= 2**20, "limit", "over 1 MiB")
    return json.loads(data.decode("utf8"), object_pairs_hook=unique,
                      parse_float=reject_number, parse_constant=reject_number)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("example").add_argument("name", choices=tuple(EXAMPLES))
    commands.add_parser("verify").add_argument("file")
    emit = commands.add_parser("emit-lean")
    emit.add_argument("file")
    emit.add_argument("--out", required=True, type=Path)
    args = parser.parse_args(argv)
    try:
        if args.command == "example":
            result = EXAMPLES[args.name]()
        else:
            doc = read(args.file)
            result = verify(doc)
            if args.command == "emit-lean":
                from lean_emit import emit_lean
                need(args.out.suffix == ".lean", "output", "expected a .lean path")
                source = emit_lean(doc)
                with args.out.open("x", encoding="utf8") as stream:
                    stream.write(source)
                result["lean"] = "emitted, kernel verification pending"
        print(json.dumps(result, sort_keys=True, separators=(",", ":")))
        return 0
    except (OSError, ValueError, RecursionError) as exc:
        print(json.dumps(dict(status="tool failure" if isinstance(exc, OSError) else "invalid",
                              error=str(exc))), file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
