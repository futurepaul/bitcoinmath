"""Find the sharp error floor under two equal marginal laws. JSON in, one card out."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
import json
import sys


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


def card(data):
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


if __name__ == "__main__":
    try:
        print(card(json.load(sys.stdin)))
    except (KeyError, TypeError, ValueError, ZeroDivisionError) as e:
        sys.exit(f"invalid marginal instance ({e})")
