"""Independent small oracles, scope controls and real wall adapters. No solver dependencies."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product

import margins
import peel


def check(ok, label):
    if not ok:
        raise AssertionError(label)


def reject(f, *args):
    try:
        f(*args)
    except ValueError:
        return
    raise AssertionError(f"bad input accepted by {f.__name__}")


def brute_error(rows):
    # Two left bins imply at most two positive records on a simple cycle.
    optimum = Fraction(1)
    for k in (1, 2):
        bins = {}
        for law in combinations_with_replacement(rows, k):
            key = tuple(sorted(row[0] for row in law)), tuple(sorted(row[1] for row in law))
            bins.setdefault(key, []).append(sum(row[2] for row in law))
        for counts in bins.values():
            optimum = min(optimum, Fraction(k - max(counts) + 4 * min(counts), 5 * k))
    return optimum


def tables():
    errors = Counter()
    for bits in product(range(2), repeat=6):
        rows = [(a, b, bits[3*a+b]) for a in range(2) for b in range(3)]
        cert = margins.solve(rows)
        risk = Fraction(cert["error"])
        check(risk == brute_error(rows), "independent two-bin oracle")
        u, v = margins.sensitivity(rows, (1, 4), cert)
        for (a, b, x), (c, d, y) in product(rows, repeat=2):
            check(Fraction(1-x+4*y, 5) >= risk-u*(a != c)-v*(b != d), "TV penalty")
        types = set(zip(bits[:3], bits[3:]))
        check((risk == 0) == ({(0, 1), (1, 0)} <= types), "opposite columns")
        renamed = [(str(1-a), 10-b, z) for a, b, z in reversed(rows)]
        check(margins.solve(renamed)["error"] == cert["error"], "relabel")
        check(len(margins.repair(rows, (1, 4), "1/10")) == 1 + (risk == 0), "repair")
        check(len(margins.chains(rows)[0]) == 1 + (risk == 0), "chain threshold")
        errors[str(risk)] += 1
    check(errors == {"0": 18, "1/10": 24, "1/5": 21, "4/5": 1}, "table counts")
    print("50I 64 tables, exact error counts", sorted(errors.items()))

    costs = []
    for t in range(1, 4):
        rows = [(a, b, int(bool(a & b))) for a, b in product(range(2**t), repeat=2)]
        mild = margins.repair(rows, (1, 4), "1/100")
        strong = margins.repair(rows, (1, 4), "1/10")
        costs.append((len(mild), len(strong)))
        # Expose the color of b with a and independently evaluate that measurement.
        tagged = [(a + (j << t), b, z) for j, group in enumerate(strong)
                  for a, b, z in rows if b in group]
        check(len(tagged) == len(rows) and margins.solve(tagged)["error"] == "1/10", "color")
    check(costs == [(1, 1), (2, 2), (3, 4)], "reverse OR cost")
    wide = [(a, b, int(bool(a & b))) for a, b in product(range(64), repeat=2)]
    check(len(margins.chains(wide)[1]) == 20, "middle layer")
    chain = [(a, b, int(bool(a & b))) for a in range(8) for b in (0, 1, 3, 7)]
    check(margins.solve(chain)["error"] == "1/20", "nested can be too cheap")
    print("50I reverse OR t=1..3, colors for 1/100 and 1/10", costs, "chain error 1/20")


def translates():
    counts = Counter()
    for bits in product(range(2), repeat=4):
        rows = [(a, b, bits[a ^ b]) for a, b in product(range(4), repeat=2)]
        groups = margins.repair(rows, (1, 4), "1/10")
        periods = sum(all(bits[x] == bits[x ^ h] for x in range(4)) for h in range(4))
        check(len(groups) * periods == 4, "translation orbits")
        check(len(margins.chains(rows)[1]) == len(groups), "distinct translate antichain")
        counts[len(groups)] += 1
    print("50F all 2-bit outer functions, histogram by minimum colors", sorted(counts.items()))


def scores():
    for p, q in ((3, 5), (5, 7), (7, 11)):
        rows = [(i % p, i % q, int(i >= p)) for i in range(p+q)]
        before = margins.solve(rows[:-1], (1, 1))
        after = margins.solve(rows, (1, 1))
        check(margins.chains(rows) is None, "incomplete table")
        check(before["error"] == "1/2" and after["error"] == "0", "rank edge")
        check(set(after["positive"]) == set(range(q, q+p))
              and set(after["negative"]) == set(range(p)), "long cycle")
        # Real Boolean columns of one threshold-of-thresholds circuit.
        m = 1 << (p-1).bit_length()
        laws = [[sum(i >= j for j in range(1, p)) - (p-1)*(i >= p)
                 + q*(m*b-i >= m-p+1) for i in range(m)] for b in range(2)]
        for prime in (p, q):
            check(Counter(i % prime for i in laws[0]) == Counter(i % prime for i in laws[1]),
                  "prime histograms")
        check([sum(i >= p for i in law) for law in laws] == [0, p], "threshold gap")
        print(f"50W primes {p},{q}, cycle {2*p}, padded Boolean gap {p}/{m}")
    # Labels, full Cartesian support, injectivity of each pair are all unnecessary.
    duplicate = [(0, 0, 0), (0, 0, 1)]
    check(margins.chains(duplicate) is None, "ambiguous cells")
    check(margins.repair(duplicate, (1, 1), "1/10") is None, "unrepairable")
    cert = margins.solve(duplicate)
    reject(margins.verify, duplicate, (1, 4), dict(cert, negative=cert["positive"]))
    reject(margins.verify, duplicate, (1, 4), dict(cert, potential=["0", "1"]))
    reject(margins.card, {"rows": duplicate, "third": []})
    reject(margins.solve, [], (1, 1))
    reject(margins.solve, duplicate, (1, 0))


def posets():
    for bits in product(range(2), repeat=9):
        rows = [(a, b, bits[3*a+b]) for a, b in product(range(3), repeat=2)]
        groups, anti = margins.chains(rows)
        check(len(anti) == len(margins.repair(rows, (1, 4), "1/100")), "chain vs DP")
        check(sorted(b for group in groups for b in group) == list(range(3)), "partition")
        for group in groups:
            check(all(bits[3*a+i] <= bits[3*a+j] for i, j in combinations(group, 2)
                      for a in range(3)), "nesting")
    print("Chain cover vs cycle optimizer: 512 full 3x3 tables and width 20 at t=6")


def oracle(words):
    # Enumerate ALL stable partial valuations: no violated or unit residual word.
    stable = []
    for vals in product((0, 1, None), repeat=2):
        for word in words:
            status = [vals[abs(x)-1] for x in word]
            if any(v is not None and v != int(x > 0) for v, x in zip(status, word)):
                continue
            if status.count(None) <= 1:
                break
        else:
            stable.append({i+1 for i, val in enumerate(vals) if val is None})
    return next((d for d in range(3) for g in combinations((1, 2), d)
                 if all(not s.isdisjoint(g) for s in stable)), None)


def check_guards():
    bank = [(-1,), (1,), (-2,), (2,)] + list(product((-1, 1), (-2, 2)))
    counts = Counter()
    for mask in range(256):
        words = [w for j, w in enumerate(bank) if (mask >> j) & 1]
        result = peel.search(peel.bans(words))
        cost = len(result["guards"]) if result["status"] == "replay" else None
        if cost is None:
            check(result["status"] == "model", "SAT control")
        check(cost == oracle(words), "stable partial assignment oracle")
        counts[str(cost)] += 1
    print("50N 256 binary systems, min guards incl. None for SAT", sorted(counts.items()))


def merges():
    actual = [(x, y, x*y) for x, y in product(range(2), repeat=2)]
    fake = (1, 1, 0)
    check(fake not in actual and all(any(all(row[i] == fake[i] for i in pair)
                                         for row in actual) for pair in combinations(range(3), 2)),
          "50N missing triple")
    # Every leaf is an actual sign. Internal signs AND the leaves below them.
    for n in (2, 4, 8, 16):
        words = [(-j,) for j in range(n, 2*n)] + [(2*j, 2*j+1, -j) for j in range(1, n)] + [(1,)]
        rules = peel.bans(words)
        result = peel.search(rules, cap=0)
        check(result["guards"] == (), "AND cascade")
        trace = result["traces"][0][1]
        check(len(trace) == 2*n, "full cascade")
        reject(peel.check_trace, rules, {}, trace[:-1])
        reject(peel.check_trace, rules, {}, [(n, 1, 0)] + trace)
        if n <= 8:
            # Exhaustively run each formal valuation down the *reverse* reasons.
            reason = {v: (i, x) for i, v, x in trace[:-1]}
            for values in product(range(2), repeat=2*n-1):
                i, target = trace[-1][0], None
                while True:
                    wrong = next((v for v in rules[i][0] if v != target
                                  and values[v-1] != reason[v][1]), None)
                    if wrong is None:
                        break
                    i, target = reason[wrong][0], wrong
                check(all(values[abs(x)-1] == int(x > 0) for x in words[i]), "reverse replay")
    # Same scopes, different sign patterns. Erasure-only reasoning misses this distinction.
    cube = list(product((-1, 1), (-2, 2), (-3, 3)))
    result = peel.search(peel.bans(cube))
    check(len(result["guards"]) == 2 and len(result["traces"]) == 4, "whole cube")
    check(peel.search(peel.bans(cube), cap=1)["status"] == "over cap", "guard cutoff")
    check(peel.search(peel.bans(cube[:-1]))["status"] == "model", "one hole")
    check(peel.search(peel.bans(cube), limit=1)["status"] == "unknown", "work cutoff")
    check(peel.search(peel.bans([()]))["guards"] == (), "empty word")
    check(peel.search(peel.bans([(1, 2, 3, -4), (-1,), (-2,), (-3,), (4,)]))["guards"] == (),
          "four signs")
    reject(peel.bans, [(1, -1)])
    reject(peel.check_stop, peel.bans([(1,)]), {}, (1,))
    print("50N AND trees through 16 leaves: 0 guards, all triples: 2, delete one: SAT")


def equations(n, charge):
    # K_n square K_3 for n=2 (one prism) or 4 (a cubic base).
    edges = [(3*b+i, 3*b+(i+1) % 3) for b in range(n) for i in range(3)]
    edges += [(3*b+i, 3*c+i) for b, c in combinations(range(n), 2) for i in range(3)]
    rules = []
    for v in range(3*n):
        scope = tuple(i+1 for i, e in enumerate(edges) if v in e)
        signs = [1 if edges[i-1][0] == v else -1 for i in scope]
        rows = frozenset(t for t in product(range(5), repeat=len(scope))
                         if sum(x*y for x, y in zip(signs, t)) % 5 == charge*(v == 0))
        rules.append((scope, rows))
    return rules


def prism():
    for charge in (1, 0):
        rules = equations(2, charge)
        net = peel.incidence(rules[::-1], 5)
        check(bool(net["charge"]) == bool(charge), "global orientation")
        result = peel.search(rules, 5)
        if charge:
            check(len(result["guards"]) == len(net["chords"]) == 4, "cycle rank")
            check(len(result["traces"]) == 625, "all branches")
            print("50S charged local prism: 4 guards, 625 branches,", len(result["cuts"]), "cuts")
        else:
            check(result["status"] == "model", "balanced control")
            print("50S identical scopes, balanced charge: SAT")
    rules = equations(4, 1)
    net = peel.incidence(rules, 5)
    check(len(net["chords"]) == 19 and len(net["tree"]) == 11, "cubic base")
    scope, rows = rules[0]
    # Negate one coefficient. Each equation still gives unique local peeling.
    flipped = frozenset(((-t[0]) % 5,) + t[1:] for t in rows)
    check(peel.incidence([(scope, flipped)] + rules[1:], 5) is None, "inconsistent signs")
    check(peel.incidence([(scope, rows - {min(rows)})] + rules[1:], 5) is None, "hole")
    print("50S K4 x K3: 19 guards by recognized incidence, inconsistent sign/hole rejected")


def cards():
    samples = [
        margins.card({"rows": [(i % 3, i % 5, int(i >= 3)) for i in range(8)], "prior": [1, 1]}),
        margins.card({"rows": [(a, b, int(bool(a & b))) for a, b in product(range(8), repeat=2)],
                      "floor": "1/10"}),
        peel.card({"words": [[-1], [-2], [1, 2, -3], [3]]}),
        peel.card({"q": 5, "rules": equations(4, 1)}),
    ]
    for card, required in zip(samples, ("longer cycles", "floor = 4", "guards 0", "5^19")):
        check(required in card and len(card) <= 480, "card")
    reject(margins.card, {"rows": [[0, 0, 1]], "floor": 0.1})
    reject(peel.card, {"words": [[-1]], "q": 5})
    print("Card lengths in characters", [len(card) for card in samples])


if __name__ == "__main__":
    tables()
    translates()
    scores()
    posets()
    check_guards()
    merges()
    prism()
    cards()
    print("PASS")
