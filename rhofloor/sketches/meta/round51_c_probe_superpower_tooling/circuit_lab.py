#!/usr/bin/env python3
"""Tiny exact formula/DAG searches. Row x assigns input i the bit (x >> i) & 1.

Truth masks use bit x for row x. B2 tables instead use bit 2*a+b for the
ordered pair (a,b). No search prunes by behavior or by input permutations.
"""
import argparse
from collections import defaultdict
from itertools import permutations, product
import json
from math import factorial, prod
import sys
from typing import NamedTuple


class SearchLimit(RuntimeError):
    """An interrupted search has no exhaustion result."""


class Gate(NamedTuple):
    kind: str
    params: tuple

    def validate(self, arity, n):
        p = self.params
        if any(type(i) is not int for i in p):
            raise TypeError("gate parameters must be integers")
        if self.kind == "input":
            if arity == 0 and len(p) == 2 and 0 <= p[0] < n and p[1] in (0, 1):
                return
        elif self.kind == "b2":
            if arity == 2 and len(p) == 1 and 0 <= p[0] < 16:
                return
        elif self.kind == "threshold":
            if arity > 0 and len(p) == arity + 1:  # cutoff, *weights
                return
        elif self.kind == "mod":
            if arity > 0 and len(p) == arity + 2 and 0 <= p[1] < p[0] and p[0] >= 2:
                return  # modulus, residue, *weights
        raise ValueError(("invalid gate or arity", self, arity))

    @property
    def symmetric(self):
        if self.kind == "b2":
            t, = self.params
            return ((t >> 1) & 1) == ((t >> 2) & 1)
        if self.kind == "input":
            return False
        return len(set(self.params[1 if self.kind == "threshold" else 2:])) == 1


class Node(NamedTuple):
    gate: Gate
    children: tuple   # local topological IDs
    leaves: int       # input occurrences in the unfolded formula
    occurrences: int  # gate occurrences in the unfolded formula
    lines: frozenset  # distinct non-input gates

    @property
    def dag_gates(self):
        return len(self.lines)


def _packed(gate, children, rows):
    p = gate.params
    if gate.kind == "input":
        i, neg = p
        return sum((((x >> i) & 1) ^ neg) << j for j, x in enumerate(rows))
    if gate.kind == "b2":
        a, b = children
        mask = (1 << len(rows)) - 1
        terms = (~a & ~b, ~a & b, a & ~b, a & b)
        return sum(t for i, t in enumerate(terms) if (p[0] >> i) & 1) & mask

    weights = p[1:] if gate.kind == "threshold" else p[2:]
    result = 0
    for j in range(len(rows)):
        score = sum(w*((col >> j) & 1) for w, col in zip(weights, children, strict=True))
        hit = score >= p[0] if gate.kind == "threshold" else score % p[0] == p[1]
        result |= int(hit) << j
    return result


def inverse(perm):
    perm = tuple(perm)
    if any(type(i) is not int for i in perm) or sorted(perm) != list(range(len(perm))):
        raise ValueError("expected a permutation")
    result = [0]*len(perm)
    for i, j in enumerate(perm):
        result[j] = i
    return tuple(result)


class Orbit(NamedTuple):
    key: tuple
    inverse: tuple


class CircuitLab:
    """One immutable node pool, ordered sample and explicit input role labels."""

    def __init__(self, roles, domain=()):
        self.roles = tuple(roles)
        if not self.roles or not all(type(r) is str and r for r in self.roles):
            raise ValueError("supply a nonempty role label for each input")
        self.n = len(self.roles)
        self._nodes = []
        self._ids = {}
        self._columns = {}
        self._domain = ()
        self.extend_domain(domain)

    def __getitem__(self, i):
        if type(i) is not int or not 0 <= i < len(self._nodes):
            raise ValueError("unknown node ID")
        return self._nodes[i]

    def make(self, gate, *children):
        gate.validate(len(children), self.n)
        nodes = [self[i] for i in children]
        if gate.symmetric:
            children = tuple(sorted(children))
        key = gate, children
        if key not in self._ids:
            i = len(self._nodes)
            lines = frozenset((i,)).union(*(n.lines for n in nodes)) if nodes else frozenset()
            node = Node(gate, children, sum(n.leaves for n in nodes) or 1,
                        int(bool(nodes)) + sum(n.occurrences for n in nodes), lines)
            self._nodes.append(node)
            self._ids[key] = i
        return self._ids[key]

    def literal(self, i, neg=0):
        return self.make(Gate("input", (i, neg)))

    def b2(self, table, a, b):
        return self.make(Gate("b2", (table,)), a, b)

    @property
    def domain(self):
        return self._domain

    def extend_domain(self, rows):
        """Append new rows. Cached columns grow only when next requested."""
        rows = tuple(rows)
        if any(type(x) is not int or not 0 <= x < 1 << self.n for x in rows):
            raise ValueError("row outside the Boolean cube")
        combined = self._domain + rows
        if len(set(combined)) != len(combined):
            raise ValueError("duplicate domain row")
        self._domain = combined

    def column(self, root):
        node = self[root]
        length, mask = self._columns.get(root, (0, 0))
        if length < len(self.domain):
            tail = self.domain[length:]
            children = [self.column(i) >> length for i in node.children]
            mask |= _packed(node.gate, children, tail) << length
            self._columns[root] = len(self.domain), mask
        return mask

    def behavior_key(self, root):
        return self.domain, self.column(root)

    def buckets(self, roots):
        result = defaultdict(list)
        for i in roots:
            result[self.behavior_key(i)].append(i)
        return dict(result)

    def _permutation(self, perm):
        perm = tuple(perm)
        inverse(perm)
        if len(perm) != self.n or any(self.roles[i] != self.roles[j] for i, j in enumerate(perm)):
            raise ValueError("permutation changes input roles")
        return perm

    def _reachable(self, root):
        gates = self[root].lines
        inputs = {c for i in gates for c in self[i].children if not self[c].children}
        return sorted(gates | inputs | {root})

    def relabel(self, root, perm):
        """Map old input i to perm[i]. All non-input parameters stay fixed."""
        perm = self._permutation(perm)
        ids = {}
        for i in self._reachable(root):
            gate, children = self[i][:2]
            if not children:
                j, neg = gate.params
                ids[i] = self.literal(perm[j], neg)
            else:
                ids[i] = self.make(gate, *(ids[c] for c in children))
        return ids[root]

    def _permutations(self):
        groups = defaultdict(list)
        for i, label in enumerate(self.roles):
            groups[label].append(i)
        if prod(factorial(len(g)) for g in groups.values()) > 40320:
            raise SearchLimit("symmetry partition too large, refine the roles")
        for images in product(*(permutations(g) for g in groups.values())):
            perm = list(range(self.n))
            for group, image in zip(groups.values(), images, strict=True):
                for i, j in zip(group, image, strict=True):
                    perm[i] = j
            yield tuple(perm)

    def structure_key(self, root, perm=None):
        """A syntax key independent of allocation order, with optional renaming."""
        perm = tuple(range(self.n)) if perm is None else self._permutation(perm)
        keys = {}
        for i in self._reachable(root):
            gate, children = self[i][:2]
            if not children:
                j, neg = gate.params
                gate = Gate("input", (perm[j], neg))
            kids = tuple(keys[c] for c in children)
            keys[i] = gate, tuple(sorted(kids)) if gate.symmetric else kids
        return keys[root]

    def symmetry_key(self, root):
        key, perm = min((self.structure_key(root, p), p) for p in self._permutations())
        return Orbit((self.roles, key), inverse(perm))

    def scalar(self, root, x):
        """Fresh topological evaluation. No columns, minterms or sample assumptions."""
        if type(x) is not int or not 0 <= x < 1 << self.n:
            raise ValueError("invalid row")
        values = {}
        for i in self._reachable(root):
            gate, children = self[i][:2]
            p = gate.params
            args = [values[c] for c in children]
            if gate.kind == "input":
                value = ((x >> p[0]) & 1) ^ p[1]
            elif gate.kind == "b2":
                value = p[0] >> (2*args[0] + args[1]) & 1
            elif gate.kind == "threshold":
                value = int(sum(w for w, a in zip(p[1:], args, strict=True) if a) >= p[0])
            else:
                value = int(sum(w for w, a in zip(p[2:], args, strict=True) if a) % p[0] == p[1])
            values[i] = value
        return values[root]

    def counterexample(self, root, target):
        _target(target, self.n)
        for x in range(1 << self.n):
            if self.scalar(root, x) != ((target >> x) & 1):
                return x
        return None

    def witness(self, root):
        """Emit the reachable canonical DAG, with its return map to the query."""
        orbit = self.symmetry_key(root)
        canonical = self.relabel(root, inverse(orbit.inverse))
        if self.relabel(canonical, orbit.inverse) != root:
            raise ArithmeticError("inverse relabeling failed")
        order = self._reachable(canonical)
        ids = {i: j for j, i in enumerate(order)}
        nodes = [[self[i].gate.kind, self[i].gate.params,
                  [ids[c] for c in self[i].children]] for i in order]
        return dict(roles=self.roles, nodes=nodes, inverse=orbit.inverse)


def _target(target, n):
    if type(target) is not int or target < 0 or target.bit_length() > 1 << n:
        raise ValueError("expected a truth mask over the full input cube")


class Basis(NamedTuple):
    gates: tuple
    signed: bool = False


def basis(name="b2", *, modulus=2, weights=(1, 1), cutoff=1):
    """Binary search bases. make() also accepts arbitrary fan-in mod and threshold."""
    weights = tuple(weights)
    if name in ("b2", "demorgan"):
        tables = range(16) if name == "b2" else (8, 14)
        return Basis(tuple(Gate("b2", (t,)) for t in tables), name == "demorgan")
    if name == "mod":
        if type(modulus) is not int or not 2 <= modulus <= 256:
            raise ValueError("enumeration modulus must be in 2..256")
        gates = tuple(Gate("mod", (modulus, r, *weights)) for r in range(modulus))
    elif name == "threshold":
        gates = (Gate("threshold", (cutoff, *weights)),)
    else:
        raise ValueError("unknown basis")
    for gate in gates:
        gate.validate(2, 0)
    return Basis(gates)


def enumerate_roots(lab, family, gates, *, metric="formula", limit=100000):
    """Yield every structure in increasing cost, including shared subcircuits."""
    if metric not in ("formula", "dag") or type(gates) is not int or gates < 0:
        raise ValueError("invalid search metric or gate budget")
    if type(limit) is not int or limit < 1:
        raise ValueError("expected a positive candidate limit")
    levels = [[]]
    count = 0
    for i in range(lab.n):
        for neg in range(1 + family.signed):
            if count >= limit:
                raise SearchLimit("candidate limit")
            root = lab.literal(i, neg)
            levels[0].append(root)
            count += 1
            yield root
    for size in range(1, gates + 1):
        level = []
        for left, right in product(range(size), repeat=2):
            if left+right < size-1 or (metric == "formula" and left+right != size-1):
                continue
            for a, b in product(levels[left], levels[right]):
                if metric == "dag" and len(lab[a].lines | lab[b].lines) != size-1:
                    continue
                for gate in family.gates:
                    if gate.symmetric and a > b:
                        continue
                    if count >= limit:
                        raise SearchLimit("candidate limit")
                    root = lab.make(gate, a, b)
                    level.append(root)
                    count += 1
                    yield root
        levels.append(level)


class Search(NamedTuple):
    root: int | None
    tested: int
    failures: tuple


def cegis(lab, roots, target):
    """Sample filter followed by independent whole-cube checks, in generation order."""
    _target(target, lab.n)
    wanted = sum(((target >> x) & 1) << j for j, x in enumerate(lab.domain))
    failures = []
    tested = 0
    for tested, root in enumerate(roots, 1):
        if lab.column(root) == wanted:
            row = lab.counterexample(root, target)
            if row is None:
                return Search(root, tested, tuple(failures))
            wanted |= ((target >> row) & 1) << len(lab.domain)
            lab.extend_domain([row])
            failures.append(row)
    return Search(None, tested, tuple(failures))


def peel_span(space, width):
    """Project the supplied full binary span again after every short mask."""
    space = set(space)
    if type(width) is not int or width < 0 or not space or any(
            type(w) is not int or w < 0 for w in space):
        raise ValueError("invalid mask family or width")
    if any(a ^ b not in space for a in space for b in space):
        raise ValueError("expected a full binary span")
    steps = []
    while len(space) > 1:
        short = min(space - {0}, key=lambda x: (x.bit_count(), x))
        if short.bit_count() > width:
            break
        steps.append(short)
        space = {x & ~short for x in space}
    return tuple(steps), tuple(sorted(space))


def costs(lab, root):
    node = lab[root]
    return dict(leaves=node.leaves, formula=node.occurrences, dag=node.dag_gates)


def replay(witness, roles, family):
    """Reconstruct a reachable, hash-consed, topologically ordered witness."""
    lab = CircuitLab(roles)
    if tuple(witness["roles"]) != lab.roles:
        raise ValueError("role labels differ")
    for i, (kind, params, children) in enumerate(witness["nodes"]):
        gate = Gate(kind, tuple(params))
        gate.validate(len(children), lab.n)
        if kind == "input":
            if params[1] and not family.signed:
                raise ValueError("signed literal outside basis")
        elif gate not in family.gates:
            raise ValueError("gate outside basis")
        if lab.make(gate, *children) != i:
            raise ValueError("duplicate structural line")
    # Independently price the serialized DAG by propagating occurrences
    # backward through each edge, including repeated uses of the same line.
    nodes = witness["nodes"]
    if not nodes:
        raise ValueError("empty witness")
    root = len(nodes) - 1
    uses = [0]*len(nodes)
    uses[root] = 1
    leaves = formula = dag = 0
    for i in range(root, -1, -1):
        if not uses[i]:
            raise ValueError("unreachable lines")
        children = nodes[i][2]
        if children:
            dag += 1
            formula += uses[i]
            for child in children:
                uses[child] += uses[i]
        else:
            leaves += uses[i]
    restored = lab.relabel(root, witness["inverse"])
    if costs(lab, restored) != dict(leaves=leaves, formula=formula, dag=dag):
        raise ArithmeticError("inconsistent occurrence or line count")
    return lab, restored


def demo():
    """Small independently checked F fixtures, including the one-pass trap."""
    steps, residual = peel_span({0, 3, 13, 14}, 2)
    if (steps, residual) != ((3, 12), (0,)):
        raise ArithmeticError("two-pass projection")
    result = dict(peeling=dict(steps=steps, residual=residual))
    # XOR is sensitive to both inputs on every row. A signed literal,
    # AND or OR of two signed literals cannot have this property.
    for name, size in (("b2", 1), ("demorgan", 3)):
        lab = CircuitLab(("payload", "payload"), [0])
        family = basis(name)
        run = cegis(lab, enumerate_roots(lab, family, size), 6)
        if run.root is None or lab[run.root].occurrences != size:
            raise ArithmeticError("XOR search")
        restored, root = replay(lab.witness(run.root), lab.roles, family)
        values = [restored.scalar(root, x) for x in range(4)]
        sensitivity = [sum(values[x] != values[x ^ m] for m in (1, 2)) for x in range(4)]
        if values != [0, 1, 1, 0] or min(sensitivity) != 2:
            raise ArithmeticError("XOR replay")
        result[name] = dict(costs=costs(restored, root), sensitivity=sensitivity,
                            tested=run.tested, failures=run.failures)
    # The selector uses an ordered asymmetric gate (~a & x) and a & y.
    lab = CircuitLab(("address", "payload", "payload"), range(8))
    a, x, y = map(lab.literal, range(3))
    root = lab.b2(14, lab.b2(2, a, x), lab.b2(8, a, y))
    target = sum(((r >> (1+(r & 1))) & 1) << r for r in range(8))
    if lab.column(root) != target or lab.counterexample(root, target) is not None:
        raise ArithmeticError("selector replay")
    result["selector"] = dict(target=target, costs=costs(lab, root))
    return result


def _problem(args):
    if not 1 <= args.inputs <= 12:
        raise ValueError("CLI supports 1..12 inputs")
    roles = args.roles.split(",") if args.roles else [str(i) for i in range(args.inputs)]
    if len(roles) != args.inputs:
        raise ValueError("role count must match inputs")
    spec = {"name": args.basis}
    if args.basis in ("mod", "threshold"):
        spec["weights"] = args.weights
        if args.basis == "mod":
            spec["modulus"] = args.modulus
        else:
            spec["cutoff"] = args.cutoff
    return dict(roles=roles, basis=spec, gates=args.gates, metric=args.metric)


def _search(args):
    problem = _problem(args)
    domain = args.sample
    if domain is None:
        domain = range(1 << args.inputs) if args.command == "enum" else [0]
    lab = CircuitLab(problem["roles"], domain)
    family = basis(**problem["basis"])
    roots = enumerate_roots(lab, family, args.gates, metric=args.metric, limit=args.limit)
    result = dict(version=1, problem=problem)
    if args.command == "enum":
        if args.show < 0:
            raise ValueError("negative display count")
        buckets = lab.buckets(roots)
        result.update(status="enumerated", structures=sum(map(len, buckets.values())),
                      behaviors=len(buckets), sample=lab.domain,
                      examples=[dict(mask=mask, costs=costs(lab, ids[0]), witness=lab.witness(ids[0]))
                                for (_, mask), ids in list(buckets.items())[:args.show]])
    else:
        problem["target"] = args.target
        run = cegis(lab, roots, args.target)
        result.update(tested=run.tested, counterexamples=run.failures, sample=lab.domain)
        if run.root is None:
            result.update(status="bounded exhaustion")
        else:
            result.update(status="checked witness", costs=costs(lab, run.root),
                          witness=lab.witness(run.root))
            if _check(result)["status"] != "checked witness":
                raise ArithmeticError("search witness failed replay")
    return result


def _check(record, target=None):
    if type(record["version"]) is not int or record["version"] != 1:
        raise ValueError("unsupported record version")
    p = record["problem"]
    if not 1 <= len(p["roles"]) <= 12:
        raise ValueError("expected 1..12 roles")
    lab, root = replay(record["witness"], p["roles"], basis(**p["basis"]))
    actual = costs(lab, root)
    if actual != record["costs"] or any(type(x) is not int for x in record["costs"].values()):
        raise ValueError("costs disagree with replay")
    if p["metric"] not in ("formula", "dag") or type(p["gates"]) is not int or (
            actual[p["metric"]] > p["gates"]):
        raise ValueError("gate budget")
    target = p["target"] if target is None else target
    row = lab.counterexample(root, target)
    if row is not None:
        return dict(status="counterexample", row=row, actual=lab.scalar(root, row),
                    expected=(target >> row) & 1)
    return dict(status="checked witness", costs=actual, rows=1 << lab.n, target=target)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, epilog=(
        "Try synth check --demo, or synth cegis --target 0x6 | synth check"))
    commands = parser.add_subparsers(dest="command", required=True)
    for name, help_text in (("enum", "count structures and behavior buckets"),
                            ("cegis", "search for a full truth mask and emit a JSON witness")):
        sub = commands.add_parser(name, help=help_text)
        sub.add_argument("--inputs", type=int, default=2)
        sub.add_argument("--roles", help="comma-separated role labels, default all distinct")
        sub.add_argument("--basis", choices=("b2", "demorgan", "mod", "threshold"), default="b2")
        sub.add_argument("--modulus", type=int, default=2, help="mod basis uses every residue")
        sub.add_argument("--weights", type=int, nargs=2, default=(1, 1), help="mod or threshold")
        sub.add_argument("--cutoff", type=int, default=1, help="weak threshold (score >= cutoff)")
        sub.add_argument("--metric", choices=("formula", "dag"), default="formula")
        sub.add_argument("--gates", type=int, default=1, help="maximum non-input gates")
        sub.add_argument("--limit", type=int, default=100000, help="candidate budget")
        sub.add_argument("--sample", nargs="*", type=int, help="initial ordered input rows")
        if name == "enum":
            sub.add_argument("--show", type=int, default=0, help="show first N bucket examples")
        else:
            sub.add_argument("--target", required=True, type=lambda s: int(s, 0), help="truth mask")
    check = commands.add_parser("check", help="independently replay a cegis record or run --demo")
    check.add_argument("record", nargs="?", default="-", help="JSON file, default stdin")
    check.add_argument("--target", type=lambda s: int(s, 0), help="check against this truth mask")
    check.add_argument("--demo", action="store_true", help="two-pass peeling, selector and XOR")
    args = parser.parse_args(argv)
    try:
        if args.command != "check":
            result = _search(args)
        elif args.demo:
            result = demo()
        elif args.record == "-":
            result = _check(json.load(sys.stdin), args.target)
        else:
            with open(args.record, encoding="utf-8") as source:
                result = _check(json.load(source), args.target)
    except SearchLimit as error:
        print(json.dumps(dict(status="unknown", reason=str(error))))
        return 2
    except (OSError, ValueError, TypeError, KeyError, IndexError) as error:
        parser.error(str(error))
    print(json.dumps(result, sort_keys=True))
    return int(result.get("status") == "counterexample")


if __name__ == "__main__":
    sys.exit(main())
