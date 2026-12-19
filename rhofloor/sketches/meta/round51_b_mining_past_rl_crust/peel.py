"""Guard search, signed binary closure, trial stalls and forced partial traces."""
from collections import Counter
from itertools import combinations, product
import json
import sys

if __package__:
    from . import windows
else:
    import windows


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


def legacy_card(data):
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


# Signed words use positive for true. A forbidden {x,y} gives x -> -y and y -> -x.
def _family(words, seed=()):
    if (isinstance(words, (str, dict)) or len(words) > 1024 or isinstance(seed, (str, dict))
            or any(isinstance(w, (str, dict)) for w in words)):
        raise ValueError("use up to 1024 signed words and a signed seed")
    variables = validate(bans(words), 2)
    if (any(type(x) is not int or abs(x) not in variables for x in seed)
            or len(set(map(abs, seed))) != len(seed)):
        raise ValueError("seed needs distinct signed variables from words")
    return variables, set(map(frozenset, words))


def _residual(words, facts):
    false = {-x for x in facts}
    return {w - facts for w in words if w.isdisjoint(false)}


def _binary(words):
    """Reachability in the implication graph. Mutual reachability gives the SCCs."""
    reach = {}
    for word in words:
        if not word:
            return {"conflict": []}, {}
        if len(word) > 2:
            continue
        for x in word:
            y = -next(iter(word - {x}), x)
            reach.setdefault(x, {x}).add(y)
            reach.setdefault(-x, {-x})
    order = sorted(reach)
    for k in order:
        for row in reach.values():
            if k in row:
                row.update(reach[k])
    forced = [x for x in order if x in reach[-x]]
    for x in forced:
        if -x in forced:
            return {"conflict": [abs(x), -abs(x)]}, reach
    classes = []
    for x in order:
        component = sorted(y for y in reach[x] if x in reach[y])
        if len(component) > 1 and component[0] == x:
            classes.append(component)
    return dict(forced=forced, components=classes), reach


def _trial(words, seed, once=False):
    fixed, imports = frozenset(seed), []
    while True:
        info, _ = _binary(_residual(words, fixed))
        if once or "conflict" in info or not info["forced"]:
            status = "consistent" if once else "stable"
            return dict(status="conflict" if "conflict" in info else status,
                        fixed=sorted(fixed), imports=imports, **info)
        imports.append(info["forced"])
        fixed = fixed.union(info["forced"])


def backbone(words, seed=(), once=False):
    """One SCC pass or repeat after importing every binary consequence of size one."""
    _, family = _family(words, seed)
    return _trial(family, seed, once)


def _subsumed(word, family):
    return any(frozenset(t) in family for k in range(len(word)+1)
               for t in combinations(word, k))


def _directed(words, budget):
    """Close B under directed substitution. Keep only needed antecedents.

    In satisfiable 2-CNF without backbone, B and a feasible T entail x iff
    one member of T reaches x. Infeasibility already has a forbidden pair.
    So choose one predecessor per letter of a ban, coalescing equal choices.
    """
    while True:
        info, reach = _binary(words)
        if "conflict" in info or info["forced"] or not reach:
            return info, words
        extra = {frozenset((x, -y)) for x in reach for y in reach[x] if x != y}
        for word in sorted(words, key=len):
            if len(word) <= 2:
                continue
            # Contraposition gives the predecessor sets directly.
            sources = [tuple(-a for a in reach.get(-x, {-x})) for x in word]
            for letters in product(*sources):
                budget.take()
                t = frozenset(letters)
                if (t == word or any(-x in t for x in t)
                        or _subsumed(t, words) or _subsumed(t, extra)):
                    continue
                extra.add(t)
        enlarged = words | extra
        if not any(len(t) <= 2 for t in extra - words):
            return info, enlarged
        words = enlarged


class _Budget:
    def __init__(self):
        self.left = 500000

    def take(self, n=1):
        self.left -= n
        if self.left < 0:
            raise ValueError("search budget exhausted, reduce instance size")


def _models(variables, family):
    """Bit-parallel full-cube check, independent of the trial decoder."""
    size = 1 << len(variables)
    full = (1 << size) - 1
    mask = {}
    for i, x in enumerate(variables):
        run = 1 << i
        mask[-x] = full // ((1 << run) + 1)
        mask[x] = full ^ mask[-x]
    models = full
    for w in family:
        hit = full
        for x in w:
            hit &= mask[x]
        models &= ~hit
    first = models & -models
    return models.bit_count(), [x if mask[x] & first else -x for x in variables] if first else None


def _binary_trials(words, width=2, depth=None, minimize=False, immediate=False):
    """Learn all newly failing seeds simultaneously per pass, then restart."""
    variables, family = _family(words)
    if type(width) is not int or not 2 <= width <= 6:
        raise ValueError("width must be in 2..6")
    depth = width-1 if depth is None else depth
    if (len(variables) > 12 or any(len(w) > width+2 for w in family)
            or type(depth) is not int or not 1 <= depth <= width or type(minimize) is not bool
            or type(immediate) is not bool):
        raise ValueError("need <=12 signs, arity <=width+2, depth 1..width, boolean minimize and immediate")
    budget = _Budget()

    def run(original):
        count, model = _models(variables, original)
        fixed, active, history = set(), original, []
        result = dict(signs=len(variables), words=len(original), width=width, depth=depth,
                      models=count, rounds=history)
        while True:
            info, rules = _directed(_residual(active, fixed), budget)
            if "conflict" in info:
                if count:
                    raise ArithmeticError("decoder rejected a model")
                return dict(result, status="conflict", fixed=sorted(fixed), conflict=info["conflict"])
            if info["forced"]:
                fixed.update(info["forced"])
                history.append({"import": info["forced"]})
                continue
            names = [v for v in variables if v not in fixed and -v not in fixed]
            failed, seen, skipped = [], Counter(), 0
            for k in range(1, depth+1):
                for ids in combinations(names, k):
                    for seed in product(*[(i, -i) for i in ids]):
                        budget.take()
                        if _subsumed(seed, rules):
                            skipped += 1
                            continue
                        trial = _trial(rules, seed, once=immediate and k == depth)
                        seen[k, len(trial["imports"])+1] += 1
                        if trial["status"] == "conflict":
                            failed.append(seed)
            batch = dict(tested=sum(seen.values()), excluded=skipped,
                         passes=[[k, p, n] for (k, p), n in sorted(seen.items())],
                         failed=len(failed), examples=failed[:5])
            history.append(batch)
            if not failed:
                return dict(result, status="model" if count else "stall", model=model,
                            fixed=sorted(fixed), live=len(names),
                            binary=sum(len(w) == 2 for w in rules))
            active = active.union(map(frozenset, failed))

    result = run(family)
    if minimize and result["status"] == "stall":
        # Deletion can remove a learned shortcut. Revisit previously retained
        # words until every single deletion destroys this particular verdict.
        def ordered(ws):
            return sorted(sorted(w) for w in ws)

        while True:
            for w in ordered(family):
                smaller = family - {frozenset(w)}
                if run(smaller)["status"] == "stall":
                    family = smaller
                    break
            else:
                result["core"] = ordered(family)
                result["core_signs"] = sorted({abs(x) for w in family for x in w})
                break
    return result


def oracle(words, seed=(), oracle="binary", b=None, engine="cover"):
    """One private trial, without learning. Preserve row order in query IDs."""
    b = windows.window(oracle, b)
    header = dict(version=3, oracle=oracle, b=b)
    if oracle == "binary":
        if engine != "cover":
            raise ValueError("binary uses the SCC engine")
        return dict(header, **backbone(words, seed))
    names = windows.family(words, seed)
    solver = windows.Packed(names, words, oracle, b, engine)
    history = solver.trace(seed, budget=_Budget())
    fixed = set(seed)
    for _, gain, reason in history:
        if reason == "again":
            fixed.update(gain)
    return dict(header, status="stable" if reason == "stable" else "conflict",
                reason=reason, fixed=sorted(fixed), passes=windows.transcript(history),
                stats=solver.stats)


def _outer(active, fixed, budget):
    """Permanent binary closure is separate from the private trial oracle."""
    while True:
        info, rules = _directed(_residual(active, fixed), budget)
        if "conflict" in info or not info["forced"]:
            return rules, info
        fixed.update(info["forced"])


def trials(words, width=None, depth=None, minimize=False, immediate=False, *,
           oracle=None, b=None, learn=True, engine="cover"):
    """Legacy width controls limits only. Explicit ternary trials use width 3."""
    kind = "binary" if oracle is None else oracle
    b = windows.window(kind, b)
    if kind == "binary":
        if learn is not True or engine != "cover":
            raise ValueError("binary trials use SCC and simultaneous learning")
        result = _binary_trials(words, 2 if width is None else width, depth, minimize, immediate)
        return result if oracle is None else dict(result, version=3, oracle=kind, b=b)

    windows.validate_engine(engine, b)
    names = windows.family(words)
    depth = 2 if depth is None else depth
    if (width is not None and (type(width) is not int or width != 3)
            or type(depth) is not int or not 1 <= depth <= 3
            or any(type(x) is not bool for x in (learn, minimize, immediate))):
        raise ValueError("ternary trials use width 3, depth 1..3 and boolean flags")
    budget = _Budget()

    def run(original):
        count, model = _models(names, original)
        fixed, active, history = set(), original, []
        result = dict(version=3, oracle=kind, b=b, learn=learn, width=3, depth=depth,
                      signs=len(names), words=len(original), models=count, rounds=history)
        while True:
            rules, info = _outer(active, fixed, budget)
            if "conflict" in info:
                return dict(result, status="conflict", fixed=sorted(fixed), conflict=info["conflict"])
            free = tuple(x for x in names if x not in fixed and -x not in fixed)
            solver = windows.Packed(free, rules, kind, b, engine)
            failed, seen, skipped = [], Counter(), 0
            for seed in windows.seeds(free, depth):
                if _subsumed(seed, rules):
                    skipped += 1
                    continue
                trace = solver.trace(seed, immediate and len(seed) == depth, budget)
                reason = trace[-1][2]
                seen[len(seed), len(trace), reason] += 1
                if reason in ("unsat", "clash"):
                    failed.append(seed)
            history.append(dict(tested=sum(seen.values()), excluded=skipped,
                                passes=[[*key, n] for key, n in sorted(seen.items())],
                                failed=len(failed), failures=failed, stats=solver.stats))
            if not failed or not learn or () in failed:
                status = ("conflict" if () in failed else "failed" if failed else
                          "model" if count else "stall")
                return dict(result, status=status, model=model, fixed=sorted(fixed), live=len(free))
            active = active.union(map(frozenset, failed))

    family = set(map(frozenset, words))
    result = run(family)
    if minimize and result["status"] == "stall":
        while True:
            ordered = sorted(sorted(w) for w in family)
            for w in ordered:
                smaller = family - {frozenset(w)}
                if run(smaller)["status"] == "stall":
                    family = smaller
                    break
            else:
                result.update(core=ordered, core_signs=sorted({abs(x) for w in family for x in w}))
                break
    return result


def scan(candidates, oracle="ternary_full", b=None, engine="cover", seed_order=(),
         reorder=True, traces=False):
    """Screen projected families. Move only the failing seed to the front.

    Fixed pins and all proofs of failure are local to one candidate. A survivor
    must have no model and pass every eligible seed, including the empty one.
    """
    b = windows.window(oracle, b)
    windows.validate_engine(engine, b)
    if (not isinstance(candidates, (tuple, list)) or not 1 <= len(candidates) <= 10000
            or not isinstance(seed_order, (tuple, list))
            or type(reorder) is not bool or type(traces) is not bool):
        raise ValueError("expected 1..10000 candidate families, seed_order and boolean flags")
    order = []
    for s in seed_order:
        if (not isinstance(s, (tuple, list)) or len(s) > 2
                or any(type(x) is not int or not x for x in s)
                or len(set(map(abs, s))) != len(s)):
            raise ValueError("invalid seed priority")
        seed = tuple(sorted(s, key=abs))
        if seed not in order:
            order.append(seed)
    results, totals = [], Counter()
    budget = _Budget()
    for index, words in enumerate(candidates):
        names = windows.family(words)
        row = dict(index=index, signs=len(names), tested=0)
        results.append(row)
        fixed = set()
        # With no short words the family is already binary-closed. Preserve
        # its row IDs, including the original order of the 60N antichain.
        if any(len(w) <= 2 for w in words):
            rules, info = _outer(set(map(frozenset, words)), fixed, budget)
            if "conflict" in info:
                row.update(status="conflict", conflict=info["conflict"])
                continue
            words = sorted(sorted(w) for w in rules)
            names = tuple(x for x in names if x not in fixed and -x not in fixed)
            row.update(fixed=sorted(fixed), rows=words)
        solver = windows.Packed(names, words, oracle, b, engine)
        if solver.all_models:
            row.update(status="model")
            continue
        if traces:
            row["traces"] = []
        short = {frozenset(w) for w in words if len(w) <= 2}
        priority = [s for s in order if all(abs(t) in names for t in s)]
        for seed in dict.fromkeys((*priority, *windows.seeds(names, 2))):
            if short and _subsumed(seed, short):
                continue
            history = solver.trace(seed, budget=budget)
            row["tested"] += 1
            totals["passes"] += len(history)
            if traces:
                row["traces"].append(dict(seed=seed, passes=windows.transcript(history)))
            if history[-1][2] != "stable":
                row.update(status="failed", seed=seed, reason=history[-1][2])
                if reorder:
                    if seed in order:
                        order.remove(seed)
                    order.insert(0, seed)
                break
        else:
            row.update(status="stall")
        totals.update(solver.stats)
    return dict(version=3, oracle=oracle, b=b, results=results, seed_order=order,
                stats=totals, counts=Counter(r["status"] for r in results))


def shatter(columns, rows=None, min_count=1):
    """Count fully forced traces. Stars cannot witness either side of a split."""
    if (not isinstance(columns, (tuple, list)) or not 1 <= len(columns) <= 4096
            or not isinstance(columns[0], str)
            or len(columns[0]) > 64 or any(not isinstance(c, str) or len(c) != len(columns[0])
                                         or set(c) - set("01*") for c in columns)):
        raise ValueError("need 1..4096 equal-length columns over 01* on <=64 rows")
    n = len(columns[0])
    if type(min_count) is not int or not 1 <= min_count <= len(columns):
        raise ValueError("min_count must be in 1..number of columns")
    if rows is not None and (not isinstance(rows, (tuple, list)) or any(
            type(i) is not int or not 0 <= i < n for i in rows) or len(set(rows)) != len(rows)):
        raise ValueError("rows must be distinct zero-based indices")
    masks = [[sum(1 << j for j, c in enumerate(columns) if c[i] == bit)
              for bit in "01"] for i in range(n)]
    all_cols = (1 << len(columns))-1
    budget = _Budget()
    levels = Counter()
    best = ()

    def visit(chosen, start, groups):
        nonlocal best
        levels[len(chosen)] += 1
        if len(chosen) > len(best):
            best = chosen
        if len(groups)*2*min_count > len(columns):
            return
        for i in range(start, n):
            budget.take(len(groups))
            parts = [g & side for g in groups for side in masks[i]]
            if all(g.bit_count() >= min_count for g in parts):
                visit(chosen+(i,), i+1, parts)

    def witness(selected):
        groups = [all_cols]
        for i in selected:
            groups = [g & side for g in groups for side in masks[i]]
            for j, g in enumerate(groups):
                if g.bit_count() < min_count:
                    prefix = format(j, f"0{len(groups).bit_length()-1}b")
                    return dict(rows=list(selected), missing=prefix.ljust(len(selected), "0"))
        return dict(rows=list(selected), columns=[(g & -g).bit_length()-1 for g in groups],
                    counts=[g.bit_count() for g in groups])

    visit((), 0, [all_cols])
    result = dict(dimension=len(best), potential=sum(levels.values()), min_count=min_count,
                  levels=[levels[i] for i in range(len(best)+1)], witness=witness(best))
    if rows is not None:
        result["query"] = witness(rows)
    return result


def card(data):
    if not isinstance(data, dict) or "mode" not in data:
        return legacy_card(data)
    mode = data["mode"]
    fields = {"scc": {"words", "seed"}, "backbone": {"words", "seed"},
              "trials": {"words", "width", "depth", "minimize", "immediate",
                         "oracle", "b", "learn", "engine"},
              "oracle": {"words", "seed", "oracle", "b", "engine"},
              "scan": {"candidates", "oracle", "b", "engine", "seed_order", "reorder", "traces"},
              "lp": {"n", "calculus", "certificate", "trace"},
              "vc": {"columns", "rows", "min_count"}}
    if not isinstance(mode, str) or mode not in fields or set(data) - fields[mode] - {"mode"}:
        raise ValueError("unknown mode or option, see --help")
    options = {k: v for k, v in data.items() if k != "mode"}
    for key in ("width", "oracle", "b", "certificate"):
        if key in options and options[key] is None:
            raise ValueError(f"{key} cannot be null")
    if mode == "vc":
        result = shatter(**options)
    elif mode == "oracle":
        result = oracle(**options)
    elif mode == "scan":
        result = scan(**options)
    elif mode == "lp":
        if __package__:
            from . import lp_cancel
        else:
            import lp_cancel
        result = lp_cancel.run(**options)
    elif mode == "trials":
        result = trials(**options)
    else:
        result = backbone(**options, once=mode == "scc")
    return json.dumps(result, separators=(",", ":"))


if __name__ == "__main__":
    from discovery_cli import main
    command = sys.argv.pop(1) if sys.argv[1:2] and sys.argv[1] in (
        "oracle", "trials", "scan", "lp") else None

    def cli_card(data):
        if command:
            if not isinstance(data, dict) or data.get("mode", command) != command:
                raise ValueError("expected an object matching the command")
            data = dict(data, mode=command)
        return card(data)

    main("peel", """Read one JSON object on stdin. A word [1,-2] bans x1=1 AND x2=0.
No mode   words or allowed-table rules, optional q and cap -> guard card.
scc       words, optional seed -> one binary pass, forced signs and nontrivial SCCs.
backbone  same input, import forced signs and repeat on shorter words.
trials    words, width d (2..6), depth (default d-1), optional minimize=true.
          Default binary even at width=3. Width controls limits, never inference.
          <=12 signs, arity <=d+2. Binary rows are [seed size, passes, count].
          immediate=true runs just one pass at the deepest seed size.
          Stall requires zero models. Supply already projected semantic bans.
oracle    words, optional seed, oracle=binary|ternary_table|ternary_full|ternary_quat.
          Also in trials. Ternary width 3, <=12 names, b defaults to 1 for
          ternary_quat. trials learns failed seeds in batches unless learn=false.
          Ternary rows are [seed size, passes, reason, count].
scan      candidates (array of word lists), optional seed_order. Tests through
          pairs. Default ternary_full. engines plain, cover or transpose (W_1).
lp        n=2..8, calculus=inherited|proactive|reexpress|all, optional trace=true.
          Supply a single certificate for local replay.
          oracle, trials, scan and lp can also precede stdin as subcommands.
vc        columns of 01* strings. Optional rows (zero-based), min_count per trace.
          Witness column IDs follow 00..0 through 11..1. A star forces neither bit.
New modes return JSON. Run --examples for copyable commands.""", [
        {"words": [[-1], [-2], [1, 2, -3], [3]]},
        {"mode": "scc", "words": [[1, -2], [2, -1]]},
        {"mode": "backbone", "words": [[1, 2], [1, -2], [-1, 3, 4], [-1, -3, 4]]},
        {"mode": "trials", "width": 2, "minimize": True, "words": [[-1,-2],[1,3,4],[2,3,4],[-3,5,6],
         [-4,5,6],[1,5,-6],[2,-5,6],[2,3,5],[3,-5,-6],[1,3,6],[1,-3,-5],[2,-3,-6]]},
        {"mode": "vc", "columns": ["0*0", "0*1", "1*0", "111"], "rows": [0, 1]},
    ], cli_card, "peeling")
