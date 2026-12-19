"""Replay the three 60N scalar cancellation policies on one stored SP tree.

A vector is indexed by retained answer occurrences (or actual input names).
An affine form is indexed by Boolean variables, with "1" the constant. All
identities hold over the reals. Only the coverage checks use Boolean domains.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product


POLICIES = ("inherited", "proactive", "reexpress")
ONE = {"1": 1}


def add(*vectors):
    out = {}
    for v in vectors:
        for key, x in v.items():
            out[key] = out.get(key, 0) + x
            if not out[key]:
                del out[key]
    return out


def scale(c, v):
    return {k: c*x for k, x in v.items() if c*x}


def combine(weights, slacks):
    return add(*(scale(x, slacks[k]) for k, x in weights.items()))


def encode(v):
    return {k: str(x) for k, x in v.items()}


def literal(name):
    return {"1": 1, name[1:]: -1} if name.startswith("!") else {name: 1}


def evaluate(form, point):
    return form.get("1", 0) + sum(c*point[k] for k, c in form.items() if k != "1")


def points(forms, domain):
    """Exact projection of the entire current cube, without store assumptions."""
    names = set().union(*forms) - {"1"}
    if "s" in domain or "r" in domain:
        names.update(("a", "b"))
    fixed = {k: x for k, x in domain.items() if k.startswith("t")}
    free = sorted(names - fixed.keys())
    for bits in product((0, 1), repeat=len(free)):
        point = dict(fixed, **dict(zip(free, bits)))
        s = point.get("a", 0) + point.get("b", 0) - 1
        if domain.get("s", s >= 0) != (s >= 0) or domain.get("r", s <= 0) != (s <= 0):
            continue
        yield point


def gap(left, right):
    return left < 0 and right < 0 and left + right >= -1


class Tree:
    """The + and - edges at a vertex have separately named stored slacks."""

    def __init__(self, n):
        if type(n) is not int or not 2 <= n <= 8:
            raise ValueError("use 2..8 gadgets")
        self.n = n
        self.store, self.children, self.slacks = {}, {}, {}
        self.inputs, self.raw, self.guards = {}, {}, {}
        self.variables = ["a", "b"] + [f"y{i}" for i in range(1, n)]
        self.variables += [f"{x}{i}" for i in range(1, n+1) for x in "tuv"]
        for x in self.variables:
            for lit in (x, "!"+x):
                self.inputs["box:"+lit] = literal(lit)

        def split(node, store, form, yes, no):
            self.store[node] = store
            self.children[node] = (yes, no)
            self.slacks[node+"+"] = form
            self.slacks[node+"-"] = add(scale(-1, ONE), scale(-1, form))

        s = {"a": 1, "b": 1, "1": -1}
        for i in range(1, n+1):
            left = (f"y{i-1}+",) if i > 1 else ()
            right = (f"y{i}-",) if i < n else ()
            if right:
                split(f"y{i}", left, {f"y{i}": 1, "1": -1},
                      f"y{i+1}" if i+1 < n else f"s{n}", f"s{i}")
            guards = self.guards[i] = left + right
            first, second = f"s{i}", f"r{i}"
            split(first, guards, s, second, f"u{i}")
            split(second, guards+(first+"+",), scale(-1, s), f"t{i}", f"v{i}")
            for x, old in (("t", (first+"+", second+"+")),
                           ("u", (first+"-",)), ("v", (second+"-",))):
                node = f"{x}{i}"
                split(node, guards+old, {node: 1, "1": -1}, node+"+", node+"-")
                for j, sign in enumerate("+-"):
                    leaf = node+sign
                    self.store[leaf] = guards+(old[j % len(old)], leaf)
                    self.raw[leaf] = self.clauses(leaf, i)
        self.width = max(map(len, self.store.values()))
        if len(self.store) != 12*n-1 or self.width != (3 if n == 2 else 4):
            raise ArithmeticError("stored proof dimensions")
        for node, children in self.children.items():
            for answer, child in zip("+-", children):
                store = set(self.store[child])
                if node+answer not in store or store - {node+answer} - set(self.store[node]):
                    raise ArithmeticError(("illegal retention", node, child))

    def guard_literals(self, i):
        return ([f"!y{i-1}"] if i > 1 else []) + ([f"y{i}"] if i < self.n else [])

    def clauses(self, leaf, i):
        """Expand (2) into actual <=3-literal input slacks with private bits."""
        bit, positive = leaf[:-1], leaf[-1] == "+"
        invert = "!" if positive else ""
        g = self.guard_literals(i)
        if bit[0] == "t":
            rows = [[invert+x, invert+bit] + g for x in "ab"]
        else:
            z = ["a", "b"] if bit[0] == "u" else ["!a", "!b"]
            copy = bit+"'"
            rows = [z + [invert+bit, invert+copy] + g,
                    ["!"+bit, copy] if positive else [bit, "!"+copy]]
        weights = {}

        def emit(literals):
            name = f"input:{leaf}:{len(weights)}"
            self.inputs[name] = add({"1": -1}, *map(literal, literals))
            weights[name] = 1

        for row in rows:
            while len(row) > 3:
                private = f"p:{leaf}:{len(weights)}"
                emit(row[:2]+[private])
                row = ["!"+private]+row[2:]
            emit(row)
        return weights

    def policy_leaf(self, leaf, policy, domain):
        """Propose dual multipliers. The checker separately expands both sides."""
        i = int(leaf[1:-1])
        old = self.store[leaf][-2]
        weights = {g: 2 for g in self.guards[i]}
        weights.update({old: 1, leaf: 2})
        inputs = self.raw[leaf].copy()
        if leaf.startswith("t"):
            if policy == "reexpress" and domain.get("r") == 1 and i > 1 and leaf.endswith("-"):
                weights[leaf] += 2
                inputs["box:"+leaf[:-1]] = 2
        else:
            # Padded repair. At the second test of the first gadget, add
            # another 2(s-1) and compensate with the two negative boxes.
            extra = 2 if policy == "reexpress" and leaf.startswith("v1") and set(domain) == {"t1"} else 0
            weights[old] = 2 + extra
            for x in ("a", "b") if leaf.startswith("u") else ("!a", "!b"):
                inputs["box:"+x] = 1 + extra
            for x in self.guard_literals(i):
                inputs["box:"+x] = 1
        return weights, inputs


class Invalid(Exception):
    def __init__(self, result):
        self.result = result


class Obstruction(Exception):
    def __init__(self, result):
        self.result = result


class Replay:
    """Build or check a JSON transcript, following actual child coefficients.

    A path names a cell of the *outer* decision tree. Within that cell node
    IDs refer to the same stored proof on every restart. No restriction is
    ever added to the LP.
    """

    def __init__(self, tree, policy, certificate):
        self.tree, self.policy = tree, policy
        self.supplied = certificate
        self.cells, self.events, self.leaves = {}, [], []
        self.checks = Counter()
        self.path, self.domain = "*", {}

    def fail(self, node, obligation, **details):
        raise Invalid(dict(status="invalid", node=node, cell=self.path, domain=self.domain,
                           obligation=obligation, **details))

    def witness(self, node, forms, test, domain=None):
        """Omitted coordinates have zero coefficients. Prefer an off-store witness."""
        store = {k: self.tree.slacks[k] for k in self.tree.store[node]}
        found = None
        for p in points([*forms, *store.values()], self.domain if domain is None else domain):
            values = [evaluate(f, p) for f in forms]
            if not test(*values):
                continue
            failed = [k for k, f in store.items() if evaluate(f, p) < 0]
            point = dict.fromkeys(self.tree.variables, 0)
            point.update(p)
            found = dict(point=point, violated_store=failed, values=list(map(str, values)))
            if failed:
                break
        return found

    def identity(self, node, obligation, got, want):
        self.checks["identities"] += 1
        if got == want:
            return
        diff = add(got, scale(-1, want))
        # A damaged dual may mention many private bits. Only store variables
        # and domain tests need enumeration. For the other affine coefficients
        # zero and a single differing unit vector suffice.
        local = set().union(*(self.tree.slacks[k] for k in self.tree.store[node]))
        local.update(("1", "a", "b", *self.domain))
        other = sorted(diff.keys()-local)
        local.update(other[:1])
        projected = [{k: x for k, x in f.items() if k in local} for f in (got, want)]
        witness = self.witness(node, projected, lambda x, y: x != y)
        # Affine identities must hold even away from a restricted cell.
        if not witness:
            witness = self.witness(node, projected, lambda x, y: x != y, {})
            if witness:
                witness["outside_domain"] = True
        self.fail(node, obligation, difference=encode(diff), **(witness or {}))

    def vector(self, node, field, default, available=None):
        if self.given is not None and not isinstance(self.given.get(node), dict):
            self.fail(node, "missing.node")
        raw = self.given[node].get(field) if self.given is not None else encode(default)
        return self.parse(node, field, raw, available)

    def parse(self, node, field, raw, available=None):
        if not isinstance(raw, dict):
            self.fail(node, field+".vector")
        result = {}
        for k, x in raw.items():
            if not isinstance(k, str) or (available is not None and k not in available):
                self.fail(node, field+".unavailable", slack=k)
            try:
                if type(x) not in (str, int):
                    raise ValueError
                value = Q(x)
            except (ValueError, ZeroDivisionError):
                self.fail(node, field+".rational", slack=k)
            if available is not None and value < 0:
                self.fail(node, field+".negative", slack=k)
            if value:
                result[k] = value
        return result

    def save(self, node, rule, weights, children=(), **details):
        """Check inherited coordinates before permitting a zero-answer bypass."""
        store = self.tree.store[node]
        alternative = details.pop("alternative", weights)
        proposed = self.vector(node, "weights", alternative, store)
        actual = combine(proposed, self.tree.slacks)
        if rule == "reexpress":
            self.identity(node, "reexpression.affine", actual, combine(weights, self.tree.slacks))
        elif proposed != weights:
            self.identity(node, "inherited.affine", actual, combine(weights, self.tree.slacks))
            self.fail(node, "inherited.coordinates", expected=encode(weights), observed=encode(proposed))
        form = self.vector(node, "form", actual)
        self.identity(node, "store.affine", form, actual)
        record = dict(rule=rule, store=list(store), children=list(children),
                      weights=encode(proposed), form=encode(form), **details)
        if self.given is not None:
            given = self.given[node]
            if rule == "merge":
                pair = given.get("normalized")
                if not isinstance(pair, list) or len(pair) != 2:
                    self.fail(node, "merge.normalized")
                for i, raw in enumerate(pair):
                    field = f"merge.normalized[{i}]"
                    self.identity(node, field, self.parse(node, field, raw),
                                  self.parse(node, field, record["normalized"][i]))
            for key, expected in record.items():
                if given.get(key) != expected:
                    self.fail(node, rule+"."+key, expected=expected)
            if given.keys() != record.keys():
                self.fail(node, "node.fields")
        self.nodes[node] = record
        self.checks[rule] += 1
        return proposed

    def leaf(self, node):
        weights, inputs = self.tree.policy_leaf(node, self.policy, self.domain)
        weights = self.vector(node, "dual", weights, self.tree.store[node])
        inputs = self.vector(node, "inputs", inputs, self.tree.inputs)
        total = add(combine(weights, self.tree.slacks), combine(inputs, self.tree.inputs))
        self.identity(node, "leaf.dual", total, {"1": -1})
        reduced = weights.copy()
        if self.policy == "proactive":
            for k in weights:
                if k.startswith("s"):
                    self.drop(node, reduced, k)
        return self.save(node, "leaf", reduced, dual=encode(weights), inputs=encode(inputs))

    def drop(self, node, weights, key):
        form = self.tree.slacks[key]
        failure = self.witness(node, [form], lambda x: x < 0)
        if failure:
            self.fail(node, "delete.false_answer", slack=key, **failure)
        weights.pop(key, None)
        self.checks["true_deletions"] += 1

    def visit(self, node):
        tree = self.tree
        if node not in tree.children:
            return self.leaf(node)
        yes, no = tree.children[node]
        left, right = node+"+", node+"-"
        test = tree.slacks[left]
        decisions = {evaluate(test, p) >= 0 for p in points([test], self.domain)}
        if len(decisions) == 1:
            child, key = (yes, left) if True in decisions else (no, right)
            weights = self.visit(child).copy()
            self.drop(node, weights, key)
            if self.policy == "reexpress" and node == "t1" and set(self.domain) == {"t1"}:
                # Both old occurrences are in THIS store. Change coordinates
                # only after deleting the fixed t1 answer.
                s, r = (3, 2) if self.domain["t1"] else (5, 6)
                alternative = dict(weights, **{"s1+": s, "r1+": r})
                return self.save(node, "reexpress", weights, [child], inherited=encode(weights),
                                 alternative=alternative)
            return self.save(node, "constant", weights, [child], removed=key)

        # At address splits visit the dropping gadget before the continuation.
        # Only the order is chosen here. Every restart must justify its pivot.
        if node.startswith("y"):
            b = self.visit(no)
            a = self.visit(yes)
        else:
            a = self.visit(yes)
            if left not in a:
                return self.save(node, "zero", a, [yes], bypass=left)
            b = self.visit(no)
        if left not in a or right not in b:
            weights, child, key = (a, yes, left) if left not in a else (b, no, right)
            return self.save(node, "zero", weights, [child], bypass=key)

        alpha, beta = a[left], b[right]
        e0 = scale(Q(1)/alpha, combine(a, tree.slacks))
        e1 = scale(Q(1)/beta, combine(b, tree.slacks))
        weights = add(scale(Q(1)/alpha, a), scale(Q(1)/beta, b))
        if weights.pop(left) != 1 or weights.pop(right) != 1:
            self.fail(node, "normalization.unit")
        parent = combine(weights, tree.slacks)
        self.identity(node, "merge.identity", parent, add(ONE, e0, e1))
        failure = self.witness(node, [e0, e1, parent], lambda x, y, z: gap(x, y))
        self.checks["domain_tests"] += 1
        self.save(node, "merge", weights, [yes, no], divisors=[str(alpha), str(beta)],
                  normalized=[encode(e0), encode(e1)])
        if failure:
            raise Obstruction(dict(status="obstruction", node=node, obligation="merge.cover", **failure))
        return weights

    def cell(self, path, domain):
        self.path, self.domain, self.nodes = path, domain, {}
        self.given = None
        if self.supplied is not None:
            cell = self.supplied.get(path)
            if not isinstance(cell, dict) or not isinstance(cell.get("nodes"), dict):
                self.fail("y1", "missing.cell")
            self.given = cell["nodes"]
        if path == "*" and self.policy == "proactive":
            verdict = dict(status="proactive", node="s1", obligation="preliminary.partition")
            pivot = "s"
        else:
            try:
                root = self.visit("y1")
                if root:
                    self.fail("y1", "root.nonzero")
                verdict = dict(status="certified_cover", node="y1", obligation="root.cover")
                pivot = None
            except Obstruction as event:
                verdict = event.result
                node = verdict["node"]
                pivot = node[0] if node[0] in "sr" else node
        record = dict(domain=domain, nodes=self.nodes, verdict=verdict)
        if self.supplied is not None and record != self.supplied[path]:
            if verdict["status"] == "obstruction" and self.supplied[path].get("verdict") != verdict:
                raise Obstruction(dict(verdict, cell=path, domain=domain))
            self.fail(verdict["node"], "cell.binding")
        self.cells[path] = record
        if pivot is None:
            self.leaves.append(domain)
        else:
            self.events.append(dict(verdict, cell=path, domain=domain))
            if pivot in domain:
                self.fail(pivot, "repeated.pivot")
            for sign, bit in zip("+-", (1, 0)):
                self.cell(path+sign, dict(domain, **{pivot: bit}))

    def run(self, trace):
        try:
            if self.supplied is not None and not isinstance(self.supplied, dict):
                self.fail("y1", "certificate.type")
            self.cell("*", {})
            if self.supplied is not None and self.cells.keys() != self.supplied.keys():
                self.fail("y1", "extra.cell")
            result = dict(status="certified_cover", leaves=len(self.leaves), domains=self.leaves,
                          branches=self.events, checks=self.checks)
            if trace:
                result["certificate"] = self.cells
        except (Invalid, Obstruction) as error:
            result = error.result
        return dict(result, calculus=self.policy, n=self.tree.n,
                    vertices=len(self.tree.store), width=self.tree.width)


def run(n=4, calculus="all", certificate=None, trace=False):
    tree = Tree(n)
    if type(trace) is not bool:
        raise ValueError("trace must be boolean")
    if calculus in POLICIES:
        return Replay(tree, calculus, certificate).run(trace)
    if calculus != "all" or certificate is not None:
        raise ValueError("select one calculus to replay a certificate")
    return {p: Replay(tree, p, None).run(trace) for p in POLICIES}
