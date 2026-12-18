"""Exact marginal collisions, additive obstructions and small-group witnesses."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import prod
import json


def graph(rows, prior):
    if len(prior) != 2 or any(type(x) is not int or x < 1 for x in prior):
        raise ValueError("need two positive integer prior weights")
    if not 1 <= len(rows) <= 4096:
        raise ValueError("need 1..4096 records")
    a, b = prior
    ids, edges = {}, []
    for i, (left, right, out) in enumerate(rows):
        if (any(type(x) not in (int, str) for x in (left, right))
                or type(out) not in (int, bool) or out not in (0, 1)):
            raise ValueError("expected [left bin, right bin, bit]")
        u = ids.setdefault((0, left), len(ids))
        v = ids.setdefault((1, right), len(ids))
        edges.extend(((u, v, a * int(1 - out), i), (v, u, b * int(out), i)))
    if len(ids) > 256:
        raise ValueError("at most 256 bins total")
    return len(ids), edges


def verify(rows, prior, cert):
    """A matching feasible pair and a feasible potential suffice, without the optimizer."""
    n, edges = graph(rows, prior)
    pos, neg = cert["positive"], cert["negative"]
    potentials, rate = cert["potential"], Fraction(cert["error"])
    if not pos or len(pos) != len(neg) or len(potentials) != n:
        raise ValueError("bad certificate lengths")
    if any(type(i) is not int or not 0 <= i < len(rows) for i in pos + neg):
        raise ValueError("bad record index")
    for side in (0, 1):
        if Counter(rows[i][side] for i in pos) != Counter(rows[i][side] for i in neg):
            raise ValueError("marginal mismatch")
    loss = prior[0] * sum(1 - rows[i][2] for i in pos) + prior[1] * sum(rows[i][2] for i in neg)
    if rate * sum(prior) * len(pos) != loss:
        raise ValueError("wrong primal cost")
    h = list(map(Fraction, potentials))
    if any(2 * (w + h[u] - h[v]) < rate * sum(prior) for u, v, w, _ in edges):
        raise ValueError("negative reduced edge")


def solve(rows, prior=(1, 4)):
    """Rows are possible records. The two classes can mix them in different proportions."""
    n, edges = graph(rows, prior)
    # Minimum mean cycle. All vertices are free starts, including disconnected components.
    dist = [[0] * n]
    for _ in range(n):
        d = [None] * n
        for u, v, w, _ in edges:
            x = dist[-1][u] + w
            if d[v] is None or x < d[v]:
                d[v] = x
        dist.append(d)
    mu = min(max(Fraction(dist[n][v] - dist[k][v], n - k) for k in range(n))
             for v in range(n))
    # Shortest paths for cost w-mu. Prune sinks until every remaining
    # vertex has a tight successor. Any optimal cycle survives.
    p, q = mu.numerator, mu.denominator
    h = [min(q * d[v] - p * k for k, d in enumerate(dist)) for v in range(n)]
    tight = [[] for _ in range(n)]
    for j, (u, v, w, _) in enumerate(edges):
        if q * w - p + h[u] == h[v]:
            tight[u].append(j)
    live = set(range(n))
    while True:
        kept = {u for u in live if any(edges[j][1] in live for j in tight[u])}
        if live == kept:
            break
        live = kept
    if not live:
        raise ArithmeticError("no tight cycle")
    u, path, seen = min(live), [], {}
    while u not in seen:
        seen[u] = len(path)
        j = next(j for j in tight[u] if edges[j][1] in live)
        path.append(j)
        u = edges[j][1]
    cycle = path[seen[u]:]
    cert = dict(error=str(2 * mu / sum(prior)),
                positive=[edges[j][3] for j in cycle if j % 2 == 0],
                negative=[edges[j][3] for j in cycle if j % 2 == 1],
                potential=[str(Fraction(x, q)) for x in h])
    verify(rows, prior, cert)
    return cert


def sensitivity(rows, prior, cert):
    """Penalty per unit of marginal total variation on the left and right."""
    verify(rows, prior, cert)
    _, edges = graph(rows, prior)
    h = list(map(Fraction, cert["potential"]))

    def coefficient(side):
        values = [h[e[side]] for e in edges[::2]]
        return (max(values) - min(values)) / sum(prior)

    return coefficient(0), coefficient(1)


def repair(rows, prior, floor):
    """Minimum number of colors of the right bins exposed jointly with the left bin."""
    graph(rows, prior)
    bins = tuple(dict.fromkeys(r for _, r, _ in rows))
    if len(bins) > 10 or len(rows) > 256:
        raise ValueError("repair capped at 10 right bins and 256 records")
    if type(floor) not in (str, int, Fraction):
        raise ValueError("use an exact fraction string for the floor")
    floor = Fraction(floor)
    if not 0 <= floor <= 1:
        raise ValueError("floor must be in [0,1]")

    @cache
    def admissible(group):
        sub = [row for row in rows if row[1] in group]
        return Fraction(solve(sub, prior)["error"]) >= floor

    @cache
    def best(rest):
        if not rest:
            return ()
        if admissible(rest):
            return (rest,)
        ans = None
        for size in range(len(rest) - 2, -1, -1):
            for other in combinations(rest[1:], size):
                group = (rest[0],) + other
                if not admissible(group):
                    continue
                tail = best(tuple(b for b in rest if b not in group))
                if tail is not None and (ans is None or 1 + len(tail) < len(ans)):
                    ans = (group,) + tail
                    if len(ans) == 2:
                        return ans
        return ans

    return best(bins)


def chains(rows):
    """Detect a complete table and certify its minimum colors for *positive* error."""
    graph(rows, (1, 1))
    cells = {}
    for a, b, z in rows:
        if cells.setdefault((a, b), z) != z:
            return None
    left = {a for a, _ in cells}
    right = list(dict.fromkeys(b for _, b in cells))
    if len(cells) != len(left) * len(right):
        return None
    classes = {}
    for b in right:
        support = frozenset(a for a in left if cells[a, b])
        classes.setdefault(support, []).append(b)
    sets = list(classes)
    adj = [[j for j, t in enumerate(sets) if s < t] for s in sets]
    prev = {}

    def augment(i, seen):
        for j in adj[i]:
            if j in seen:
                continue
            seen.add(j)
            if j not in prev or augment(prev[j], seen):
                prev[j] = i
                return True
        return False

    ids = set(range(len(sets)))
    for i in range(len(sets)):
        augment(i, set())
    nxt = {v: k for k, v in prev.items()}
    groups = []
    for i in sorted(ids - prev.keys()):
        group = []
        while True:
            group.extend(classes[sets[i]])
            if i not in nxt:
                break
            i = nxt[i]
        groups.append(group)
    # Alternating reachability produces a matching lower bound in the original poset.
    l_seen, r_seen = ids - nxt.keys(), set()
    todo = sorted(l_seen)
    while todo:
        i = todo.pop()
        for j in adj[i]:
            if j not in r_seen:
                r_seen.add(j)
                if prev[j] not in l_seen:
                    l_seen.add(prev[j])
                    todo.append(prev[j])
    anti = [sets[i] for i in sorted(l_seen - r_seen)]
    if Counter(b for g in groups for b in g) != Counter(right):
        raise ArithmeticError("incomplete chain partition")
    if len(anti) != len(groups) or any(s <= t or t <= s for s, t in combinations(anti, 2)):
        raise ArithmeticError("bad antichain")
    return groups, [classes[s][0] for s in anti]


def legacy_card(data):
    if not isinstance(data, dict):
        raise ValueError("expected an object")
    rows, prior = data["rows"], data.get("prior", [1, 4])
    if type(rows) is not list or set(data) - {"rows", "prior", "floor"}:
        raise ValueError("only rows, prior and floor are supported")
    cert = solve(rows, prior)
    k = len(cert["positive"])
    pair = f"+{cert['positive'][:6]} -{cert['negative'][:6]}"
    if k > 6:
        pair += f" (first 6 of {k} per law)"
    result = f"Two marginals -> min-mean cycle. Exact error {cert['error']}. Uniform row IDs {pair}."
    if Fraction(cert["error"]) > 0:
        left, right = sensitivity(rows, prior, cert)
        result += f" Subtract {left}*TV(left) + {right}*TV(right) for drift."
    cover = chains(rows)
    if cover is not None:
        result += f" 49N §4 chain cover needs {len(cover[0])} right colors for positive error."
    elif k > 2:
        result += " Compare 50W loop 4. A 2x2 scan can miss longer cycles."
    if "floor" in data:
        groups = repair(rows, prior, data["floor"])
        count = "infeasible" if groups is None else str(len(groups))
        result += f" Colors needed at requested floor = {count}."
    result += " Check joint measurement cost and realizability before transfer."
    if len(result) > 480:
        return "Oversized exact result. Inspect solve() and sensitivity() locally."
    return result


def _multi_problem(rows, prior):
    if len(prior) != 2 or any(type(x) is not int or x < 1 for x in prior):
        raise ValueError("need two positive integer prior weights")
    if not 1 <= len(rows) <= 128 or not 3 <= len(rows[0]) <= 9:
        raise ValueError("multi needs 1..128 rows of 2..8 bins followed by a bit")
    d = len(rows[0])-1
    bins = {}
    for row in rows:
        if (len(row) != d+1 or any(type(x) not in (int, str) for x in row[:-1])
                or type(row[-1]) not in (int, bool) or row[-1] not in (0, 1)):
            raise ValueError("ragged rows, non-integer/string bins or invalid bit")
        for j, x in enumerate(row[:-1]):
            bins.setdefault((j, x), len(bins))
    if len(bins) > 128:
        raise ValueError("multi supports at most 128 bins total")
    return bins


def _drift(bins, prior, weights):
    scores = {}
    for (observer, _), i in bins.items():
        scores.setdefault(observer, []).append(weights[i])
    return [str((max(vals)-min(vals))/sum(prior)) for vals in scores.values()]


def verify_multi(rows, prior, cert):
    """Check sparse laws and additive dual scores without a simplex tableau."""
    bins = _multi_problem(rows, prior)
    weights = list(map(Fraction, cert["weights"]))
    if len(weights) != len(bins):
        raise ValueError("need one dual weight per bin")
    if cert["drift"] != _drift(bins, prior, weights):
        raise ValueError("wrong TV penalty")
    alpha, beta = map(Fraction, cert["offsets"])
    target = Fraction(cert["error"]) * sum(prior)
    if alpha + beta != target:
        raise ValueError("wrong dual value")
    for row in rows:
        score = sum(weights[bins[k]] for k in enumerate(row[:-1]))
        if alpha+score > prior[0]*(1-row[-1]) or beta-score > prior[1]*row[-1]:
            raise ValueError("dual violation")
    balance, loss = Counter(), 0
    for sign, law in ((1, cert["positive"]), (-1, cert["negative"])):
        mass = 0
        for i, raw in law:
            p = Fraction(raw)
            if type(i) is not int or not 0 <= i < len(rows) or p <= 0:
                raise ValueError("bad atom")
            mass += p
            for k in enumerate(rows[i][:-1]):
                balance[k] += sign*p
            z = rows[i][-1]
            loss += p * (prior[0]*(1-z) if sign == 1 else prior[1]*z)
        if mass != 1:
            raise ValueError("law is not normalized")
    if any(balance.values()) or loss != target:
        raise ValueError("marginal or cost mismatch")


def multi(rows, prior=(1, 4)):
    """Exact LP for separate observer histograms. Columns alternate P_i and Q_i."""
    bins = _multi_problem(rows, prior)
    m, n = 2+len(bins), 2*len(rows)
    # Ax=b: two normalizations, then P[bin] - Q[bin] = 0.
    # Append the identity to retain the row operations for the dual certificate.
    tab = [[Fraction(0)] * (n+m) for _ in range(m)]
    for i, row in enumerate(tab):
        row[n+i] = Fraction(1)
    cost = []
    for j, row in enumerate(rows):
        tab[0][2*j] = tab[1][2*j+1] = Fraction(1)
        for key in enumerate(row[:-1]):
            r = tab[2+bins[key]]
            r[2*j], r[2*j+1] = Fraction(1), Fraction(-1)
        cost.extend([prior[0]*(1-row[-1]), prior[1]*row[-1]])

    def pivot(i, j):
        row = tab[i]
        scale = row[j]
        tab[i] = [x/scale for x in row]
        for k, other in enumerate(tab):
            if k != i and other[j]:
                tab[k] = [x-other[j]*y for x, y in zip(other, tab[i])]
        basis[i] = j

    # b = A[P_0] + A[Q_0]. Extending these two independent columns to
    # any basis gives a feasible point, even with redundant histogram rows.
    basis = [None]*m
    rank = 0
    for j in range(n):
        i = next((i for i in range(rank, m) if tab[i][j]), None)
        if i is not None:
            tab[i], tab[rank] = tab[rank], tab[i]
            pivot(rank, j)
            rank += 1
    del tab[rank:], basis[rank:]
    for _ in range(4096):
        mass = [row[n]+row[n+1] for row in tab]
        priced = [(cost[b], row) for b, row in zip(basis, tab) if cost[b]]

        def price(j):
            return sum((c*row[j] for c, row in priced), Fraction(0))

        # Bland's rule for both choices, including zero-length pivots.
        j = next((j for j in range(n) if cost[j] < price(j)), None)
        if j is None:
            dual = [price(k) for k in range(n, n+m)]
            cert = dict(error=str((dual[0]+dual[1])/sum(prior)),
                        offsets=list(map(str, dual[:2])), weights=list(map(str, dual[2:])),
                        drift=_drift(bins, prior, dual[2:]), positive=[], negative=[])
            for b, p in zip(basis, mass):
                if p:
                    cert["negative" if b % 2 else "positive"].append([b//2, str(p)])
            verify_multi(rows, prior, cert)
            return cert
        _, _, i = min((mass[i]/row[j], basis[i], i) for i, row in enumerate(tab) if row[j] > 0)
        pivot(i, j)
    raise ValueError("multi pivot budget exhausted")


def _group(mod, values):
    mods = tuple(mod) if isinstance(mod, (list, tuple)) else (mod,)
    if (not 1 <= len(mods) <= 12 or any(type(m) is not int or m < 2 for m in mods)
            or prod(mods) > 65536):
        raise ValueError("use cyclic order or list of orders >=2, product <=65536")
    if isinstance(values, (str, dict)) or len(values) > 4096:
        raise ValueError("at most 4096 group elements")

    def normalize(x):
        v = tuple(x) if isinstance(x, (list, tuple)) else (x,)
        if len(v) != len(mods) or any(type(t) is not int for t in v):
            raise ValueError("wrong vector width or non-integer entry")
        return tuple(t % m for t, m in zip(v, mods))

    return mods, [normalize(x) for x in values]


def _add(a, b, mods):
    return tuple((x+y) % m for x, y, m in zip(a, b, mods))


def zero_sum(mod, values, target=None):
    """Shortest NONEMPTY subsequence with the requested sum. Keep positions distinct."""
    mods, seq = _group(mod, values)
    goal = (0,)*len(mods) if target is None else _group(mod, [target])[1][0]
    best = {}
    work = 0
    for i, x in enumerate(seq):
        work += 1+len(best)
        if work > 2000000:
            raise ValueError("subset sum budget exhausted")
        prev = list(best.items())
        # A sum need never reuse position i, including when x itself is zero.
        if x not in best or len(best[x]) > 1:
            best[x] = (i,)
        for y, path in prev:
            z = _add(x, y, mods)
            if z not in best or len(best[z]) > len(path)+1:
                best[z] = path+(i,)
    if goal not in best:
        return dict(status="absent", target=goal, reachable=len(best))
    return dict(status="found", target=goal, indices=best[goal], reachable=len(best))


def davenport(mod):
    """Exact small-group threshold by extending sorted zero-sum-free sequences."""
    mods, _ = _group(mod, [])
    if prod(mods) > 16:
        raise ValueError("Davenport search needs a group of order <=16")
    elements = list(product(*(range(m) for m in mods)))
    index = {x: i for i, x in enumerate(elements)}
    shifts = [[1 << index[_add(x, y, mods)] for y in elements] for x in elements]

    @cache
    def extend(start, support):
        longest = ()
        for i in range(start, len(elements)):
            shifted = sum(b for j, b in enumerate(shifts[i]) if support >> j & 1)
            if shifted & 1:
                continue
            candidate = (i,) + extend(i, support | shifted)
            if len(candidate) > len(longest):
                longest = candidate
        return longest

    free = extend(1, 1)  # empty subsequence initially realizes the identity
    return dict(constant=len(free)+1, zero_sum_free=[elements[i] for i in free])


def coset(mod, values):
    """A nonempty support is an affine subgroup iff S - anchor is closed under addition."""
    mods, seq = _group(mod, values)
    if not seq or len(seq) > 1024:
        raise ValueError("coset needs 1..1024 observations")
    freq = Counter(seq)
    shift = tuple(-x for x in seq[0])
    out = dict(uniform=len(set(freq.values())) == 1, anchor=seq[0], size=len(freq))
    for x in freq:
        delta = _add(x, shift, mods)
        for y in freq:
            z = _add(delta, y, mods)
            if z not in freq:
                return dict(out, coset=False, x=x, y=y, missing=z)
    return dict(out, coset=True)


def card(data):
    if not isinstance(data, dict) or "mode" not in data:
        return legacy_card(data)
    engines = {"multi": multi, "zero_sum": zero_sum, "davenport": davenport, "coset": coset}
    if data["mode"] not in engines:
        raise ValueError("unknown mode, see --help")
    result = engines[data["mode"]](**{k: v for k, v in data.items() if k != "mode"})
    return json.dumps(result, separators=(",", ":"))


if __name__ == "__main__":
    from discovery_cli import main
    main("margins", """Read one JSON object on stdin. Default prior [1,4].
No mode    rows [left,right,bit], optional prior and floor -> cycle/chain card.
multi      rows [bin,...,bit] with 2..8 separate views -> exact LP error,
           [row ID,mass] laws, dual offsets, bin weights in first-seen order
           and one TV drift penalty per view.
zero_sum   mod and values -> shortest nonempty subset of positions, optional target.
davenport  mod -> exact threshold and sharp example for group order <=16.
coset      mod and values -> affine support and uniformity, or missing x+y-anchor.
Use mod=6 for scalars or mod=[2,3] for vectors. Positions are zero-based.
New modes return JSON. For Boolean spectra use tools/spectre. See --examples.""", [
        {"rows": [[0,0,1],[0,1,0],[1,0,0],[1,1,1]], "floor": "1/10"},
        {"mode": "multi", "rows": [[0,0,0,1],[1,1,1,1],[0,1,0,0],[1,0,1,0]]},
        {"mode": "zero_sum", "mod": 6, "values": [1,2,4,5]},
        {"mode": "davenport", "mod": [2,3]},
        {"mode": "coset", "mod": 6, "values": [1,3,3,5]},
    ], card, "marginal")
