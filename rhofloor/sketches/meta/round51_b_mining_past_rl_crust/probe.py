"""Independent small oracles, scope controls and real wall adapters. No solver dependencies."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb
from pathlib import Path
import json
import os
from random import Random
import shlex
import subprocess
import sys

import margins
import peel
import spectre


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


def multi_tests():
    for bits in product(range(2), repeat=6):
        rows = [(a, b, bits[3*a+b]) for a in range(2) for b in range(3)]
        cert = margins.multi(rows)
        check(cert["error"] == margins.solve(rows)["error"], "cycle vs simplex")
        redundant = [("same", a, b, a, b, bit) for a, b, bit in rows]
        redundant.append(redundant[0])
        check(margins.multi(redundant)["error"] == cert["error"], "dependent observations")
    for cut, risk in ((2, "3/10"), (5, "0")):
        rows = [(i % 5, i % 7, int(i >= cut)) for i in range(12)]
        check(margins.multi(rows, (1, 1))["error"] == risk, "52W two-prime cut")
    rows = [(i, i, 1) for i in range(3)] + [((i+1) % 3, i, 0) for i in range(3)]
    check(margins.multi(rows, (1, 1))["error"] == "0", "56N cyclic collision")
    check(margins.multi([(x, y, (x-y) % 3, z) for x, y, z in rows],
                        (1, 1))["error"] == "1/2", "56N repair by mixed view")
    # Even all three PAIR views lose parity. A three-way view recovers it.
    cube = list(product(range(2), repeat=3))
    pairs = [(2*x+y, 2*x+z, 2*y+z, x ^ y ^ z) for x, y, z in cube]
    check(margins.multi(pairs)["error"] == "0", "three pair marginals")
    check(margins.multi([(i, *r) for i, r in enumerate(pairs)])["error"] == "1/5",
          "one joint record")
    rows = [(*u, int(all(u))) for u in cube]
    cert = margins.multi(rows, (1, 1))
    check(cert["error"] == "1/6" and [7, "2/3"] in cert["positive"], "nonuniform optimum")
    for x, y in product(rows, repeat=2):
        penalty = sum(Fraction(p) for p, a, b in zip(cert["drift"], x, y) if a != b)
        check(Fraction(1-x[-1]+y[-1], 2) >= Fraction(cert["error"])-penalty, "multi TV drift")
    for change in (dict(error="0"), dict(drift=["0"]*3), dict(weights=["0"]*6),
                   dict(negative=cert["positive"]),
                   dict(positive=[[7, "2/3"]]), dict(positive=[[8, "1"]])):
        reject(margins.verify_multi, rows, (1, 1), dict(cert, **change))
    reject(margins.multi, [(0, 0, 0), (1, 1, 1, 1)])
    reject(margins.multi, [(False, 0, 0)])
    reject(margins.multi, [(0, 0, 0)], (1, 0))
    print("multi: 64 legacy + 64 redundant LPs, 52W 3/10 and 0, 56N 0 -> 1/2, AND3 1/6")


def group_tests():
    sizes = Counter()
    for row in combinations_with_replacement(range(6), 6):
        found = margins.zero_sum(6, row)
        ids = found["indices"]
        check(len(set(ids)) == len(ids) and ids and sum(row[i] for i in ids) % 6 == 0,
              "56S Davenport witness")
        best = next(k for k in range(1, 7) if any(sum(x) % 6 == 0 for x in combinations(row, k)))
        check(len(ids) == best, "shortest subsequence")
        sizes[best] += 1
    check(sum(sizes.values()) == 462, "multiset count")
    check(margins.zero_sum(6, [1]*5)["status"] == "absent", "sharp failure")
    check(margins.zero_sum(6, [])["status"] == "absent", "no empty witness")
    check(margins.zero_sum(6, [-1], 4)["status"] == "absent", "no repeated index")
    check(margins.zero_sum([2, 3], [(1, 2), (0, 1)], (1, 0))["indices"] == (0, 1),
          "prescribed vector target")
    for group, expected in ((6, 6), ([2, 2], 3), ([2, 3], 6), ([3, 3], 5), ([4, 4], 7)):
        result = margins.davenport(group)
        free = result["zero_sum_free"]
        check(result["constant"] == expected == len(free)+1
              and margins.zero_sum(group, free)["status"] == "absent", "sharp lower witness")
    for mask in range(1, 64):
        support = [i for i in range(6) if mask >> i & 1]
        c = margins.coset(6, support)
        check(c["coset"] == all((x+y-z) % 6 in support for x, y, z in product(support, repeat=3)),
              "coset iff affine closure")
        if not c["coset"]:
            check(c["missing"] == ((c["x"][0]+c["y"][0]-c["anchor"][0]) % 6,)
                  and c["missing"][0] not in support, "coset obstruction")
    check(not margins.coset(6, [1, 3, 3, 5])["uniform"], "55S weights matter")
    reject(margins.davenport, 17)
    reject(margins.zero_sum, [2, 3], [[1]])
    reject(margins.zero_sum, 6, [True])
    reject(margins.coset, 6, [])
    print("56S C6 all 462 multisets, shortest by size", sorted(sizes.items()), "63 coset tests")


SIX = [(-1, -2), (1, 3, 4), (2, 3, 4), (-3, 5, 6), (-4, 5, 6),
       (1, 5, -6), (2, -5, 6), (2, 3, 5), (3, -5, -6),
       (1, 3, 6), (1, -3, -5), (2, -3, -6)]


def signed(ids):
    return product(*[(-i, i) for i in ids])


def payload(d):
    # 56N (14). Opposite guard triples on the same three names.
    groups = ((1, 2, 3), (-1, -2, -3))
    return list(groups) + [z+(g,) for z in signed(range(4, d+4))
                           for g in groups[sum(i > 0 for i in z) % 2]]


def brute_trial(words, seed, n):
    """Filter the whole cube by currently visible bans, without implications."""
    fixed = set(seed)
    universe = list(map(set, signed(range(1, n+1))))
    rounds = []
    while True:
        small = [set(w) for w in words if len(set(w)-fixed) <= 2]
        survivors = [v for v in universe if fixed <= v and not any(w <= v for w in small)]
        if not survivors:
            return "conflict", rounds
        more = set.intersection(*survivors) - fixed
        if not more:
            return "stable", rounds
        rounds.append(sorted(more))
        fixed.update(more)


def binary_tests():
    bank = [(-1,), (1,), (-2,), (2,)] + list(signed([1, 2]))
    for mask in range(256):
        words = [w for j, w in enumerate(bank) if mask >> j & 1]
        answer = peel.backbone(words)
        check((answer["status"], answer["imports"]) == brute_trial(words, (), 2), "binary oracle")
    scc = peel.backbone([(1, -2), (2, -1), (2, -3)], once=True)
    check(scc["components"] == [[-2, -1], [1, 2]], "one-way arc is not an equivalence")
    for a, b, c in signed((1, 3, 5)):
        chain = [(u, t, -v) for u, j, v in ((a, 2, b), (b, 4, c)) for t in (j, -j)]
        end = [(c, *w) for w in signed([6, 7])]
        first = peel.backbone(chain+end, [a], once=True)
        full = peel.backbone(chain+end, [a])
        check(first["forced"] == [b] and full["status"] == "conflict"
              and full["imports"] == [[b], [c]], "56N two signed imports")
    family = [(1, -2), (1, 2, -3), (1, 3, -4), (4, 5, 6)]
    _, rules = peel._directed(set(map(frozenset, family)), peel._Budget())
    check(all(frozenset(w) in rules for w in [(1, -3), (1, -4), (1, 5, 6)]),
          "54N two rounds of directed substitution")
    check(frozenset((4, -1)) not in rules, "do not reverse implication")
    check(peel.trials([()])["status"] == "conflict", "empty ban")
    check(peel.trials([])["status"] == "model", "empty family")
    reject(peel.backbone, [(1, 2)], [-1, 1])
    reject(peel.backbone, [(1, 2)], [3])
    reject(peel.trials, [(1, 2, 3, 4, 5)], 2)
    reject(peel.trials, [], 2, 3)
    print("SCC vs 256 complete binary systems, signed two-stage imports 8/8")


def directed_tests():
    # Compute the semantics of each antecedent over an explicit Boolean cube.
    # Unlike _directed, this uses no graph, reachability or predecessor lists.
    rng = Random(57)
    for n in (3, 4, 5):
        signs = range(1, n+1)
        cube = list(map(set, signed(signs)))
        support = {frozenset(t): sum(1 << j for j, v in enumerate(cube) if set(t) <= v)
                   for k in signs for ids in combinations(signs, k) for t in signed(ids)}
        for _ in range(1000):
            family = {w for w in support if len(w) > 1 and rng.randrange(15) == 0}
            info, rules = peel._directed(family, peel._Budget())
            allowed = (1 << len(cube))-1

            def excluded(s):
                hits = allowed & s
                return not hits or any(not (hits & ~support[w]) for w in family)

            while True:
                nxt = allowed
                for t, s in support.items():
                    if len(t) <= 2 and excluded(s):
                        nxt &= ~s
                if nxt == allowed:
                    break
                allowed = nxt
            if "conflict" in info:
                check(not allowed, "directed conflict")
            elif info["forced"]:
                check(all(not (allowed & ~support[frozenset([x])]) for x in info["forced"]),
                      "premature force")
            else:
                check(allowed and all(excluded(s) == any(u <= t for u in rules)
                                      for t, s in support.items()), "directed consequences")
    print("Directed substitution vs truth tables: 3000 systems on 3..5 signs")


def stalls():
    five = [(-1, -2)] + [(t, x, -y) for t in (1, 2) for x, y in ((3, 4), (4, 5), (5, 3))]
    five += [(3, 4, 5), (-3, -4, -5)]
    cycle = [(-1, -2), (-1, 2), (1, -2), (2, 3), (1, 2, -3)]
    for k, family in enumerate((cycle, five), 1):
        check(f"Minimum static guards {k}" in peel.card({"words": family}), "52N/53N CLI")
    check(peel.trials(five)["status"] == "conflict", "53N repeated import breaks old stall")
    groups = [(1, 2, 3), (4, 5, 6)]
    nine = [tuple(-i for i in g) for g in groups] + [
        z+(u,) for z in signed((7, 8, 9)) for u in groups[sum(i > 0 for i in z) % 2]]
    check(peel.trials(nine, 3)["status"] == "stall", "55N disjoint triples")
    for width, words in ((2, SIX), (3, payload(3))):
        out = peel.trials(words, width, minimize=True)
        check(out["status"] == "stall" and out["models"] == 0 and out["live"] == 6,
              "unsatisfiable closed stall")
        check(len(words) == (12 if width == 2 else 26), "projected census")
        check(all(any(set(w) <= set(v) for w in words) for v in signed(range(1, 7))),
              "full cube covered")
        counts = Counter()
        for k in range(1, width):
            for ids in combinations(range(1, 7), k):
                for seed in signed(ids):
                    oracle = brute_trial(words, seed, 6)
                    result = peel.backbone(words, seed)
                    check(oracle == ("stable", result["imports"]) and result["status"] == "stable",
                          "every seed agrees with model enumeration")
                    counts[k, 1+len(oracle[1])] += 1
        check(out["rounds"][0]["passes"] == [[k, p, c] for (k, p), c in sorted(counts.items())],
              "pass census")
        core = out["core"]
        check((len(core), out["core_signs"]) == ((9, [1, 2, 3, 5, 6]) if width == 2 else
                                                 (26, [1, 2, 3, 4, 5, 6])), "formal core signs")
        check(peel.trials(core, width)["status"] == "stall" and all(
            peel.trials(core[:i]+core[i+1:], width)["status"] != "stall" for i in range(len(core))),
            "single deletion minimal")
        guard = peel.search(peel.bans(words))
        check(len(guard["guards"]) == width, "legacy static guard cost")
        check(peel.trials(words, width, width)["status"] == "conflict", "next width")
        print(f"{52+2*(width-1)}N {len(words)} words, stall", sorted(counts.items()),
              "static guards", guard["guards"], "formal core", len(core))
    for immediate, expected in ((True, 37), (False, 51)):
        result = peel.trials(SIX, 2, 2, immediate=immediate)
        check(result["rounds"][0]["failed"] == expected and result["status"] == "conflict",
              "54N simultaneous pair timing")
    for d in (3, 4, 5, 6):
        words = payload(d)
        final = peel.trials(words, d)
        batch = final["rounds"][0]
        check(final["status"] == "stall" and 1+batch["tested"]+batch["excluded"]
              == (73, 379, 1697, 6883)[d-3], "56N higher-width trials")
        check(all(peel.backbone(words, t)["status"] == "conflict"
                  for t in signed(range(4, d+4))), "payload corner")
    control = peel.trials(payload(3)[:-1], 3)
    check(control["status"] == "model" and all(not set(w) <= set(control["model"])
                                               for w in payload(3)[:-1]), "satisfiable control")
    print("54N immediate / iterated failed pairs 37 / 51, 56N widths 3..6: 73, 379, 1697, 6883 seeds")
def traces():
    tests = 0
    bank = ["".join(c) for c in product("01*", repeat=3)]
    subsets = [ids for k in range(4) for ids in combinations(range(3), k)]
    for k in range(1, 5):
        for cols in combinations(bank, k):
            # Independent projection oracle. Stars on selected coordinates erase a column.
            good = [ids for ids in subsets if len({tuple(c[i] for i in ids) for c in cols
                                                   if all(c[i] != "*" for i in ids)}) == 2**len(ids)]
            ans = peel.shatter(cols)
            witness = ans["witness"]
            rows = witness["rows"]
            check(ans["potential"] == len(good) and len(rows) == ans["dimension"]
                  == max(map(len, good)), "56N partial dimension")
            check([tuple(cols[j][i] for i in rows) for j in witness["columns"]]
                  == list(product("01", repeat=len(rows))), "star-free witnesses")
            tests += 1
    check(tests == 20853, "56N partial-column census")
    tight = 0
    for f in range(1, 256):
        cols = [format(x, "03b") for x in range(8) if f >> x & 1]
        ans = peel.shatter(cols)
        tight += ans["potential"] == len(cols)
        check(len(cols) <= ans["potential"] <= sum(comb(3, i) for i in range(ans["dimension"]+1)),
              "56F Sauer bound")
    check(tight == 127, "56F tight cases")
    thick = peel.shatter(["00", "01", "10", "11", "00", "11"], [1, 0], 2)
    check(thick["dimension"] == 1 and thick["query"]["missing"] == "01", "thin fiber")
    check(peel.shatter(["**", "01", "10"], [0, 1])["query"]["missing"] == "00",
          "no wildcard completion")
    reject(peel.shatter, "01")
    reject(peel.shatter, ["0", "10"])
    reject(peel.shatter, ["1?"])
    reject(peel.shatter, ["1"], [0, 0])
    print("56N 20853 partial families, 56F 255 total families with 127 tight")


def direct_walsh(bits):
    return [sum((1-2*y)*(-1)**(x & m).bit_count() for x, y in enumerate(bits))
            for m in range(len(bits))]


def boolean_tests():
    for bits in product(range(2), repeat=8):
        ans = spectre.spectrum(bits, coefficients=True)
        check(ans["walsh"] == direct_walsh(bits), "56F Walsh signs")
        # Integer multilinear coefficients from differences at the origin.
        degree = max([0] + [s.bit_count() for s in range(8)
                           if sum(v*(-1)**(s ^ x).bit_count() for x, v in enumerate(bits) if x & s == x)])
        check(ans["degree"] == degree, "56F real degree")
        sizes, sens = [], []
        for x in range(8):
            masks = [m for m in range(1, 8) if bits[x] != bits[x ^ m]]
            sens.append(sum(m.bit_count() == 1 for m in masks))
            optimum = max(k for k in range(4) for blocks in combinations(masks, k)
                          if all(not (a & b) for a, b in combinations(blocks, 2)))
            packing = spectre._packing(bits, x)
            used = sum(packing)
            check(len(packing) == optimum and set(packing) <= set(masks) and all(
                not a & b for a, b in combinations(packing, 2)), "exact disjoint packing")
            check(all(m.bit_count() <= degree and not any(j != m and j & m == j for j in masks)
                      for m in packing) and all(m & used for m in masks), "minimal blocks certify")
            sizes.append(optimum)
        check(max(sizes) == ans["block_sensitivity"] == sizes[ans["blocks_at"]]
              and max(sens) == ans["sensitivity"], "56F maxima")
    # Two disjoint adjacent ANDs have bs(0)=2 even though s(0)=0.
    table = [int((x & 3) == 3 or (x & 12) == 12) for x in range(16)]
    check(set(spectre._packing(table, 0)) == {3, 12}, "nonsingleton optimum")
    check(spectre.spectrum("0"*512)["block_sensitivity"] is None, "packing size limit")
    reject(spectre.spectrum, "101")
    reject(spectre.spectrum, [0, 2])
    reject(spectre.spectrum, "01", 0.5)
    reject(spectre.spectrum, "01", "3/2")
    print("56F Walsh, real degree, sensitivity and optimal disjoint blocks: 256 tables, 2048 points")


def restrictions():
    # Exactly the four 56X formulas, low bit first.
    tables = [[] for _ in range(4)]
    for x in range(32):
        a, b, c, d, e = (x >> j & 1 for j in range(5))
        values = [(a & ((1-b) | c)) | (d & (1-e)),
                  ((a & b) | ((1-a) & (1-c))) & (a | ((1-d) & e)),
                  (a & (b | (1-c))) | ((1-a) & ((1-b) | d)), a ^ b]
        for table, v in zip(tables, values):
            table.append(v)
    for table in tables:
        result = spectre.spectrum(table, "1/2")
        full = direct_walsh(table)
        check([sum(Fraction(c*c, 32**2) for j, c in enumerate(full) if j.bit_count() >= k)
               for k in range(6)] == list(map(Fraction, result["tails"])), "Fourier tails")
        expected = [Fraction(0)]*6
        for pattern in product((-1, 0, 1), repeat=5):
            bits = [v for x, v in enumerate(table)
                    if all(t == -1 or (x >> j & 1) == t for j, t in enumerate(pattern))]
            mass = Fraction(len(bits), 4**5)
            for j, c in enumerate(direct_walsh(bits)):
                expected[j.bit_count()] += mass * Fraction(c, len(bits))**2
        check(expected == list(map(Fraction, result["restricted_levels"])), "56X restriction law")
    check(spectre.spectrum("0110", 0)["restricted_levels"] == ["1", "0", "0"],
          "all bits fixed")
    print("56X exact Fourier tails and restriction identity on 4 formulas x 243 restrictions")


def phases():
    def quartic(x, y):
        a, b, c, d, e = (x >> j & 1 for j in range(5))
        f, g, h, i, j = (y >> j & 1 for j in range(5))
        return (a*b+c*g+e*j)*(h*i+d*f+a*e)+b*c*j+a+2*g

    def quadratic(x, y):
        a, b, c = (x >> j & 1 for j in range(3))
        d, e, f = (y >> j & 1 for j in range(3))
        return 1+a+2*c+e+a*b+b*f+2*a*e+c*d+d*f+a*f

    for width, fn in ((3, quadratic), (5, quartic)):
        n = 1 << width
        table = [fn(x, y) for y in range(n) for x in range(n)]
        for p in (2, 3, 5):
            result = spectre.puncture(p, [width, width], table)
            hist = [[0]*p for _ in range(2)]
            for x, y in product(range(1, n), repeat=2):
                for j, gap in enumerate((fn(0, y), fn(x, 0))):
                    hist[j][gap % p] += 1
                    hist[j][fn(x, y) % p] -= 1
            check(result["denominator"] == (n-1)**2 and result["gaps"] == hist, "56X puncture")
            if width == 5:
                check(hist != hist[::-1], "orientation matters")
    reject(spectre.puncture, 3, [1, 2], [0, 1])
    print("56X punctures in both orientations mod 2,3,5 on quadratic and quartic, quartic mod 5", hist)


def endpoints():
    for d in (0, 1, 2, 3, 4, 5, 17, 33, 64):
        expected = [0]*(d+1)
        # Real part of (x + i sqrt(1-x^2))^d, independent of the recurrence.
        for j in range(d//2+1):
            for k in range(j+1):
                expected[d-2*j+2*k] += (-1)**(j+k)*comb(d, 2*j)*comb(j, k)
        ans = spectre.chebyshev(d)
        check(expected == ans["coefficients"] and ans["derivative"] == d*d
              and ans["norm"] == str(d*d), "56W Chebyshev expansion")
    check(spectre.chebyshev(3)["weights"] == ["19/6", "-4", "4/3", "-1/2"],
          "56F endpoint weights")
    nodes = [1, "1/2", "-1/2", -1]
    check(spectre.lagrange(nodes, values=[1, -1, 1, -1])["attains"] and
          not spectre.lagrange(nodes, values=[1, 1, 1, -1])["attains"], "extremal signs")
    for d in range(1, 9):
        nodes = [2*i*i for i in range(d+1)]
        for derivative in (False, True):
            data = spectre.lagrange(nodes, derivative=derivative)
            w = list(map(Fraction, data["weights"]))
            check(all(sum(a*x**k for a, x in zip(w, nodes)) == (k if derivative else 1)
                      for k in range(d+1)), "56X square-node interpolation at 1")
    reject(spectre.lagrange, [1, 1])
    reject(spectre.lagrange, [1, -1], 0.5)
    reject(spectre.lagrange, [1, -1], 1, True, [2, 0])
    reject(spectre.chebyshev, -1)
    print("56F cubic endpoint 19/6,-4,4/3,-1/2 norm 9, 56W T17,T33 and 56X square nodes")


def interfaces():
    root = Path(__file__).resolve().parents[4]
    total = 0
    for name, module in (("peel", peel), ("margins", margins), ("spectre", spectre)):
        path = root / "tools" / name

        def run(*args, raw="", good=True):
            proc = subprocess.run([path, *args], input=raw, text=True, capture_output=True,
                                  env=dict(os.environ, PYTHONOPTIMIZE=str(sys.flags.optimize)),
                                  cwd=root, timeout=10)
            check((proc.returncode == 0 and not proc.stderr) if good else
                  (proc.returncode != 0 and not proc.stdout and "invalid" in proc.stderr
                   and "Traceback" not in proc.stderr), "CLI " + name)
            return proc.stdout

        check("--examples" in run("--help"), "document examples")
        for line in run("--examples").splitlines():
            echo, raw, pipe, tool = shlex.split(line)
            check((echo, pipe, tool) == ("echo", "|", "tools/"+name), "copyable command")
            check(run(raw=raw) == module.card(json.loads(raw))+"\n", "CLI matches API")
            total += 1
        for raw in ("{", "[]", '{"mode":"typo"}', '{"mode":[]}'):
            run(raw=raw, good=False)
    print("CLI examples", total, "invalid requests 12")


if __name__ == "__main__":
    tables()
    translates()
    scores()
    posets()
    check_guards()
    merges()
    prism()
    cards()
    multi_tests()
    group_tests()
    binary_tests()
    directed_tests()
    stalls()
    traces()
    boolean_tests()
    restrictions()
    phases()
    endpoints()
    interfaces()
    print("PASS")
