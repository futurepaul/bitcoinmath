"""Search for a smallest fixed set of guards that makes every branch peel to conflict."""
from itertools import combinations, product
import json
import sys


def bans(words):
    """Each signed word forbids exactly one combination. Keep certificates separate."""
    rules = []
    for word in words:
        if any(type(lit) is not int or lit == 0 for lit in word):
            raise ValueError("use signed nonzero integer literals")
        scope = tuple(map(abs, word))
        if len(set(scope)) != len(scope) or len(word) > 8:
            raise ValueError("use at most 8 distinct variables per word")
        bad = tuple(int(lit > 0) for lit in word)
        rules.append((scope, frozenset(t for t in product(range(2), repeat=len(scope)) if t != bad)))
    return rules


def validate(rules, q):
    if type(q) is not int or not 2 <= q <= 16:
        raise ValueError("alphabet must have 2..16 values")
    variables = set()
    for scope, allowed in rules:
        if (len(scope) > 8 or len(set(scope)) != len(scope)
                or any(type(v) is not int or v <= 0 for v in scope)):
            raise ValueError("need up to 8 distinct positive variable IDs per constraint")
        if any(len(t) != len(scope) or any(type(x) is not int or x not in range(q) for x in t)
               for t in allowed):
            raise ValueError("bad allowed tuple")
        variables.update(scope)
    if len(variables) > 64 or len(rules) > 1024:
        raise ValueError("at most 64 variables and 1024 constraints")
    return sorted(variables)


def peel(rules, q, start):
    """Record one reason per force, followed by conflict or a stable partial valuation."""
    fixed, trace = dict(start), []
    while True:
        unresolved = set()
        for i, (scope, allowed) in enumerate(rules):
            unknown = [v for v in scope if v not in fixed]
            if len(unknown) > 1:
                unresolved.update(unknown)
                continue
            if not unknown:
                if tuple(fixed[v] for v in scope) not in allowed:
                    return trace + [(i, None, None)], fixed, None
                continue
            v, = unknown
            possible = [x for x in range(q)
                        if tuple(x if u == v else fixed[u] for u in scope) in allowed]
            if not possible:
                return trace + [(i, None, None)], fixed, None
            if len(possible) == 1:
                fixed[v] = possible[0]
                trace.append((i, v, possible[0]))
                break
            unresolved.add(v)
        else:
            return trace, fixed, tuple(sorted(unresolved))


def check_trace(rules, start, trace):
    """Check each original reason by filtering its allowed rows, independently of peel."""
    fixed = dict(start)
    for j, (idx, v, value) in enumerate(trace):
        if type(idx) is not int or not 0 <= idx < len(rules):
            raise ValueError("missing reason")
        scope, allowed = rules[idx]
        unknown = set(scope) - fixed.keys()
        rows = [row for row in allowed if all(u not in fixed or fixed[u] == x
                                              for u, x in zip(scope, row))]
        if len(unknown) > 1:
            raise ValueError("unpaid inputs")
        if v is None:
            if rows or j + 1 != len(trace) or value is not None:
                raise ValueError("invalid conflict")
            return
        if unknown != {v} or {t[scope.index(v)] for t in rows} != {value}:
            raise ValueError("unjustified force")
        fixed[v] = value
    raise ValueError("missing conflict")


def check_stop(rules, fixed, cut):
    """Even assigning every variable outside the cut consistently must leave a stall."""
    if set(cut) & fixed.keys():
        raise ValueError("assigned cut variable")
    for scope, allowed in rules:
        unknown = set(scope) - fixed.keys()
        if not unknown.issubset(cut):
            raise ValueError("guard outside the cut can affect this rule")
        if len(unknown) <= 1:
            matches = sum(all(v not in fixed or fixed[v] == x for v, x in zip(scope, row))
                          for row in allowed)
            if matches < 1 + len(unknown):
                raise ValueError("this purported stopping set peels")


def search(rules, q=2, cap=4, limit=100000):
    """Minimum transversal of learned stopping sets, with a shared finite search budget."""
    variables = validate(rules, q)
    if type(cap) is not int or not 0 <= cap <= 64:
        raise ValueError("cap must be in 0..64")
    cuts, spent = [], 0
    # Every failing guard set misses the cut it produces. Scanning combinations
    # once by size is sufficient, since learned cuts only remove candidates.
    for d in range(min(cap, len(variables)) + 1):
        for guards in combinations(variables, d):
            spent += 1
            if spent > limit:
                return dict(status="unknown", cuts=cuts)
            if any(set(guards).isdisjoint(cut) for _, cut in cuts):
                continue
            traces = []
            for vals in product(range(q), repeat=d):
                spent += 1
                if spent > limit:
                    return dict(status="unknown", cuts=cuts)
                start = dict(zip(guards, vals))
                trace, fixed, stall = peel(rules, q, start)
                if stall is None:
                    check_trace(rules, start, trace)
                    traces.append((vals, trace))
                else:
                    check_stop(rules, fixed, stall)
                    if not stall:
                        return dict(status="model", model=fixed, cuts=cuts)
                    cuts.append((fixed, stall))
                    break
            else:
                return dict(status="replay", guards=guards, traces=traces, cuts=cuts)
    return dict(status="over cap", cuts=cuts)


def incidence(rules, q):
    """Recognize signed vertex equations from allowed tuples. Return a tree certificate."""
    ids = validate(rules, q)
    if not ids:
        return None
    endpoints = {v: [] for v in ids}
    charges = []
    for j, (scope, rows) in enumerate(rules):
        if not scope or len(rows) != q**(len(scope)-1):
            return None
        # Normalize the first coefficient to +1. Completeness follows by row count.
        charge = next((t[0] for t in rows if not any(t[1:])), None)
        if charge is None:
            return None
        for tail in product((1, -1), repeat=len(scope)-1):
            signs = (1,) + tail
            if all(sum(x*y for x, y in zip(t, signs)) % q == charge for t in rows):
                break
        else:
            return None
        charges.append(charge)
        for v, sign in zip(scope, signs):
            endpoints[v].append((j, sign))
    adj = [[] for _ in rules]
    for v, pair in endpoints.items():
        if len(pair) != 2:
            return None
        (i, a), (j, b) = pair
        adj[i].append((j, v, -a*b))
        adj[j].append((i, v, -a*b))
    # Choose row signs coherently so every edge cancels in the sum.
    todo, orientation, tree = [0], {0: 1}, set()
    while todo:
        i = todo.pop()
        for j, v, relative in adj[i]:
            sign = orientation[i]*relative
            if j not in orientation:
                orientation[j] = sign
                tree.add(v)
                todo.append(j)
            elif (orientation[j]-sign) % q:
                return None
    if len(tree) != len(rules)-1:
        return None
    total = sum(orientation[i]*c for i, c in enumerate(charges)) % q
    return dict(charge=total, tree=sorted(tree), chords=sorted(set(ids)-tree))


def card(data):
    if (not isinstance(data, dict) or set(data) - {"words", "rules", "q", "cap"}
            or ("words" in data) == ("rules" in data)):
        raise ValueError("supply either words or allowed-table rules")
    cap = data.get("cap", 4)
    if type(cap) is not int or not 0 <= cap <= 64:
        raise ValueError("cap must be in 0..64")
    q = data.get("q", 2)
    if "words" in data and q != 2:
        raise ValueError("signed words are Boolean")
    rules = (bans(data["words"]) if "words" in data else
             [(tuple(scope), frozenset(map(tuple, rows))) for scope, rows in data["rules"]])
    network = incidence(rules, q)
    if network is not None:
        if not network["charge"]:
            return "Incidence equations -> balanced. Tree elimination gives a model. Reject conflict."
        d = len(network["chords"])
        return (f"Signed incidence -> erasure stopping cycles. Net charge {network['charge']} mod {q}."
                f" Minimum static guards {d} (tree complement), {q}^{d} branches."
                " Compare 50S §1. No proof-volume implication.")
    result = search(rules, q, cap)
    text = f"Erasure peeling -> {result['status']}. Learned {len(result['cuts'])} stopping sets."
    if result["status"] == "replay":
        ids = result["guards"]
        witness = f" {ids}" if ids and len(str(ids)) <= 70 else ""
        text += (f" Minimum static guards {len(ids)}{witness}. Branch count {len(result['traces'])}."
                 " For 50N audit original certificates and union-of-prefix costs.")
    elif result["cuts"]:
        cut = result['cuts'][0][1]
        witness = str(cut) if len(str(cut)) <= 70 else f"size {len(cut)} (see search)"
        text += f" First unresolved set {witness}."
    return text


if __name__ == "__main__":
    try:
        print(card(json.load(sys.stdin)))
    except (KeyError, TypeError, ValueError) as e:
        sys.exit(f"invalid peeling instance ({e})")
