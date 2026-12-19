"""Exact finite signed-word trials on a fixed, named Boolean cube.

A query key is a tuple of zero-based row indices. In a support table the
indices name the entire ternary group. In W_b they name only the extras.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb


ORACLES = ("binary", "ternary_table", "ternary_full", "ternary_quat")
ENGINES = ("plain", "cover", "transpose")


def window(oracle, b):
    if oracle not in ORACLES:
        raise ValueError("unknown oracle")
    if b is None:
        return int(oracle == "ternary_quat")
    if type(b) is not int or b < 0 or (b and oracle != "ternary_quat"):
        raise ValueError("only ternary_quat admits a positive integer window b")
    return b


def validate_engine(engine, b):
    if engine not in ENGINES or (engine == "transpose" and b != 1):
        raise ValueError("expected plain, cover, or transpose (W_1 only)")


@lru_cache(maxsize=32)
def literal_masks(names):
    full = (1 << (1 << len(names))) - 1
    lit = {}
    for i, x in enumerate(names):
        lit[-x] = full // ((1 << (1 << i)) + 1)
        lit[x] = full ^ lit[-x]
    return full, lit


@lru_cache(maxsize=128)
def seeds(names, depth):
    return tuple(s for k in range(depth+1) for ids in combinations(names, k)
                 for s in product(*[(i, -i) for i in ids]))


def family(words, seed=()):
    """Validate directly, without constructing the allowed-table complement."""
    if not isinstance(words, (list, tuple)) or len(words) > 1024:
        raise ValueError("expected a list of up to 1024 words")
    names = set()
    for w in words:
        if (not isinstance(w, (list, tuple, frozenset)) or len(w) > 5
                or any(type(t) is not int or not t for t in w)
                or len(set(map(abs, w))) != len(w)):
            raise ValueError("expected at most five distinct signed names per ban")
        names.update(map(abs, w))
    if len(names) > 12:
        raise ValueError("packed trials admit at most 12 names")
    if (not isinstance(seed, (list, tuple)) or any(type(t) is not int or abs(t) not in names for t in seed)
            or len(set(map(abs, seed))) != len(seed)):
        raise ValueError("expected distinct signed seed names from words")
    return tuple(sorted(names))


def transcript(history):
    return [dict(queries=[dict(rows=list(key), gain=sorted(gain) if gain != "empty" else None)
                          for key, gain in answers.items()],
                 imports=sorted(imports), reason=reason)
            for answers, imports, reason in history]


class Packed:
    """Masks and caches are local to one family with fixed coordinates."""

    def __init__(self, names, words, oracle="ternary_full", b=None, engine="cover"):
        self.b = window(oracle, b)
        validate_engine(engine, self.b)
        self.oracle, self.engine = oracle, engine
        self.names = tuple(names)
        self.full, self.lit = literal_masks(self.names)
        self.rows, self.forbid = [], []
        axes = {x: 1 << i for i, x in enumerate(names)}
        self.axes = axes
        self.all_models = self.full
        for i, word in enumerate(words):
            pos = neg = 0
            mask = self.full
            for t in word:
                mask &= self.lit[t]
                if t > 0:
                    pos |= axes[t]
                else:
                    neg |= axes[-t]
            self.rows.append((pos, neg, mask, i))
            self.forbid.append(mask)
            self.all_models &= ~mask
        self.cache = {}
        self.violations = None
        self.stats = Counter()

    def restrict(self, pins):
        """Use only surviving rows, with size measured *after* restriction."""
        pos = neg = 0
        base = self.full
        for t in pins:
            base &= self.lit[t]
            if t > 0:
                pos |= self.axes[t]
            else:
                neg |= self.axes[-t]
        free = ~(pos | neg)
        extras, groups = [], {}
        table = self.oracle == "ternary_table"
        limit = 2 if table or self.oracle == "binary" else 3
        for p, n, mask, j in self.rows:
            if p & neg or n & pos:
                continue
            support = (p | n) & free
            size = support.bit_count()
            if size <= limit:
                base &= ~mask
            elif size == 4 and self.b:
                extras.append(j)
            elif size == 3 and table:
                groups.setdefault(support, []).append(j)
        return base, extras, groups

    def forced(self, models):
        # The caller handles emptiness. Never memoize gains after subtracting pins.
        if models not in self.cache:
            self.cache[models] = frozenset(-t for t, m in self.lit.items() if not models & m)
        return self.cache[models]

    def support(self, base):
        """One least witness per possible polarity, at most 2v in their union."""
        witnesses = 0
        for m in self.lit.values():
            possible = base & m
            witnesses |= possible & -possible
        return witnesses

    def transpose(self):
        """Build V[x] by intersecting the rows compatible with each bit of x."""
        v = [(1 << len(self.rows))-1]
        for axis in self.axes.values():
            positive = negative = 0
            for p, n, _, j in self.rows:
                if p & axis:
                    positive |= 1 << j
                if n & axis:
                    negative |= 1 << j
            # Current coordinate is the most significant bit of this prefix.
            v = [rows & ~positive for rows in v] + [rows & ~negative for rows in v]
        return v

    def singletons(self, base, extras, pins):
        if self.violations is None:
            self.violations = self.transpose()
        v = self.violations
        active = sum(1 << j for j in extras)

        def blocked(models):
            bad = active
            while bad and models:
                low = models & -models
                bad &= v[low.bit_length()-1]
                models ^= low
            return bad

        empty = blocked(base)
        active &= ~empty
        gains = {}
        for t, m in self.lit.items():
            if -t in pins:
                continue
            bad = blocked(base & m)
            while bad:
                low = bad & -bad
                gains.setdefault(low.bit_length()-1, set()).add(-t)
                bad ^= low
        self.stats["transposed"] += len(extras)
        return {(j,): "empty" if empty >> j & 1 else frozenset(gains.get(j, ())) for j in extras}

    def queries(self, pins, budget=None):
        base, extras, groups = self.restrict(pins)
        k = min(self.b, len(extras))
        count = comb(len(extras), k) + len(groups)
        if count > 500000:
            raise ValueError("too many maximal queries")
        if budget is not None:
            budget.take(count)
        self.stats["queries"] += count
        if extras and self.engine == "transpose":
            return self.singletons(base, extras, pins)

        answers = {}
        cover = self.engine == "cover" and bool(base)
        witnesses = self.support(base) if cover and extras else 0
        for key in combinations(extras, k):
            killed = 0
            for j in key:
                killed |= self.forbid[j]
            if cover and not killed & witnesses:
                self.stats["covered"] += 1
                models = base
            else:
                models = base & ~killed
            answers[key] = self.forced(models) - pins if models else "empty"
        # 58N exports the binary backbone everywhere, each table only locally.
        for axes, rows in groups.items():
            models = base
            for j in rows:
                models &= ~self.forbid[j]
            answers[tuple(rows)] = (frozenset(t for t in self.forced(models)
                                               if self.axes[abs(t)] & axes)
                                    if models else "empty")
        return answers

    def trace(self, seed=(), once=False, budget=None):
        pins = frozenset(seed)
        history = []
        while True:
            answers = self.queries(pins, budget)
            gains = frozenset().union(*(g for g in answers.values() if g != "empty"))
            reason = ("unsat" if "empty" in answers.values() else
                      "clash" if any(-t in gains for t in gains) else
                      "again" if gains else "stable")
            history.append((answers, gains, reason))
            if once or reason != "again":
                return history
            if gains & pins or any(-t in pins for t in gains):
                raise ArithmeticError("non-fresh trial import")
            pins |= gains
