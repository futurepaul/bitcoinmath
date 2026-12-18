"""Exact small cases, independent oracles and negative controls for Seam 56X."""

from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
from math import comb, prod

digest = sha256()
counts = Counter()
mutations = set()


def compare(name, actual, wanted):
    if actual != wanted:
        raise RuntimeError((name, actual, wanted))


def check(name, actual, wanted, **faults):
    compare(name, actual, wanted)
    counts[name] += 1
    digest.update(repr((name, actual)).encode("ascii") + b"\n")
    for label, bad in faults.items():
        if label in mutations:
            raise RuntimeError(("duplicate mutation", label))
        try:
            compare(name, bad, wanted)
        except RuntimeError:
            mutations.add(label)
            digest.update(repr((label, bad)).encode("ascii") + b"\n")
        else:
            raise RuntimeError(("surviving mutation", label))


def bit(x, j):
    return (x >> j) & 1


def par(x):
    return x.bit_count() & 1


def sg(x):
    return 1 - 2 * par(x)


def bits(x, n):
    return tuple(bit(x, i) for i in range(n))


def word(xs):
    return sum(v << j for j, v in enumerate(xs))


def dot(a, x, p):
    return sum(i * j for i, j in zip(a, x)) % p


def full_cube():
    # Even inconsistent descriptions are tested, one truth value per clause.
    for left, right in product(range(32), repeat=2):
        for tag, pin in product(range(2), repeat=2):
            actual = (pin,)+tuple(int(tag != c or pin != bit(w, i))
                                 for c, w in enumerate((left, right)) for i in range(5))
            selected = (left, right)[tag]
            need = (31 if pin else 0) ^ selected
            ref = (pin,)+(bits(need, 5) if not tag else (1,)*5)
            ref += bits(need, 5) if tag else (1,)*5
            check("clauses", actual, ref)
            check("accept", int(all(actual)), int(pin and selected == 0))
    # Quadratic factors have different support, so exchanging them between
    # blocks is visible even before averaging. Test both puncture orientations.
    for p in (2, 3, 5):
        def polynomial(x, y):
            a, b, c, d, e = bits(x, 5)
            f, g, h, i, j = bits(y, 5)
            return ((a*b+c*g+e*j)*(h*i+d*f+a*e)+b*c*j+a+2*g) % p

        def expanded(x, y, erase=False):
            z = x+32*y
            u = ((0, 1), (2, 6), (4, 9))
            v = ((7, 8), (3, 5)) + (() if erase else ((0, 4),))
            terms = [a+b for a in u for b in v]+[(1, 2, 9), (0,), (6,), (6,)]
            return sum(prod(bit(z, i) for i in ids) for ids in terms) % p

        for x, y in product(range(32), repeat=2):
            check("quartic", expanded(x, y), polynomial(x, y))
        def gaps(fn):
            acc = [[0]*p for _ in range(2)]
            for x, y in product(range(1, 32), repeat=2):
                for j, z in enumerate((fn(0, y), fn(x, 0))):
                    acc[j][z] += 1
                    acc[j][fn(x, y)] -= 1
            return acc

        hist = [[0]*p for _ in range(2)]
        for x, y in product(range(32), repeat=2):
            h = polynomial(x, y)
            hist[0][h] += (31 if not x else -1)*int(y != 0)
            hist[1][h] += (31 if not y else -1)*int(x != 0)
        check("asym-gap", gaps(expanded), hist, **{
            "erase_square%d" % p: gaps(lambda x, y: expanded(x, y, True)),
            "swap_gap%d" % p: hist[::-1], "reverse_gap%d" % p: [[-h for h in row] for row in hist]})
        for x in range(32):
            check("puncture", prod(1-b for b in bits(x, 5)) % p, int(x == 0))
    for subset in range(256):
        single = subset.bit_count() == 1
        half = Q(int(subset & 15 != 0)+int(subset >> 4 != 0), 2)
        check("child", 2*(int(subset != 0)-half) >= single, True)
    for j in range(7):
        check("pattern", sum(Q(1+int(k == 6), 8*2**(k-j)) for k in range(j, 7)), Q(1, 4))


def punctures():
    # Integer pair measures scaled by 2^b - 1. Build the RHS by pushforward.
    for b in range(2, 6):
        n = (1 << b) - 1
        good, err = Counter(), Counter()
        for u in range(1 << (b - 1)):
            for h in range(2):
                x, y = 2*u + h, 2*u + 1
                good[x, y] += sg(x) * n
                for v in range(1, n+1):
                    err[x, v] += sg(x)
                err[x, y] -= n * sg(x)
        for x, y in product(range(n+1), repeat=2):
            check("pair", (good[x, y]+err[x, y], good[y, x]+err[y, x]),
                  (sg(x)*(y != 0), sg(y)*(x != 0)))
        check("diagonal", good[1, 1], -n, **{"omit_diagonal%d" % b: 0, "diagonal_sign%d" % b: n})
    # Distinguish both orientations and all zeros in the quadratic slices.
    for p in (2, 3, 5):
        def quad(x, y):
            a, b, c = bits(x, 3)
            d, e, f = bits(y, 3)
            return (1+a+2*c+e+a*b+b*f+2*a*e+c*d+d*f+a*f) % p

        def row(x, y):
            a, b, c = bits(x, 3)
            return (1+a+2*c+a*b+dot((c, 1+2*a, a+b), bits(y, 3), p)
                    + bit(y, 0)*bit(y, 2)) % p

        inputs = tuple(product(range(8), repeat=2))
        table = tuple(quad(x, y) for x, y in inputs)
        check("asymmetric", tuple(row(x, y) for x, y in inputs), table, **{
            "transpose%d" % p: tuple(row(y, x) for x, y in inputs),
            "no_offset%d" % p: tuple((z-1) % p for z in table),
            "missing_mixed%d" % p: tuple((z-bit(x, 0)*bit(y, 2)) % p
                                         for (x, y), z in zip(inputs, table))})
        for x, y in inputs:
            check("quadratic", row(x, y), quad(x, y))
        for flags in product(range(2), repeat=4):
            def diff(z):
                x, y = z % 4, z // 4
                a, b, c, d = flags
                return (row(2*x+a, 2*y+b)-quad(2*x+c, 2*y+d)) % p

            for z in range(16):
                lin = diff(0)+sum(bit(z, i)*(diff(1 << i)-diff(0)) for i in range(4))
                check("descent", diff(z), lin % p)
        # Exact two-copy contraction in residue bins including joint errors.
        terms = [[0]*p for _ in range(5)]
        for x, y in inputs:
            for u, v in inputs:
                a, b = sg(x)*(u != 0), sg(v)*(y != 0)
                g = 7*sg(x)*(u == (x | 1))
                h = 7*sg(v)*(y == (v | 1))
                parts = a*b, g*h, (a-g)*b, a*(b-h), (a-g)*(b-h)
                for arr, z in zip(terms, parts):
                    arr[(quad(x, y)-row(u, v)) % p] += z
        full, gg, eg, ge, ee = terms
        check("cross", [x+y+z-w for x, y, z, w in zip(gg, eg, ge, ee)], full)
        if p == 3:
            check("cross-sign", [x+y+z-w for x, y, z, w in zip(gg, eg, ge, ee)],
                  full, joint_sign=[x+y+z+w for x, y, z, w in zip(gg, eg, ge, ee)])
        for vals in product(range(p), repeat=3):
            dots = [dot(vals, lam, p) for lam in product(range(p), repeat=3)]
            check("hash", Q(p*sum(v != 0 for v in dots), (p-1)*len(dots)),
                  int(any(vals)))
            check("variety", Q(dots.count(0)**2, len(dots)**2),
                  Q(1, p*p) if any(vals) else 1)
    for x, y in product(range(4), repeat=2):
        terms = [int(x == i and y == j) for i, j in product(range(1, 4), repeat=2)]
        check("direction", sum(terms), int(x*y != 0))


def linear_coeff(rows, basis, v, p):
    matches = [z for z in product(range(p), repeat=len(rows))
               if all(sum(c*r[i] for c, r in zip(z, rows)) % p == v[i] for i in basis)]
    check("basis", len(matches), 1)
    return matches[0]


def try_extend(state, row, p):
    rows, bases = state
    used = set().union(*bases)
    options = []
    for basis in bases:
        c = linear_coeff(rows, basis, row, p)
        diff = tuple((a-sum(z*r[i] for z, r in zip(c, rows))) % p
                     for i, a in enumerate(row))
        outside = [i for i, a in enumerate(diff) if a and i not in used]
        if len(outside) < len(bases):
            return None, (c, diff)
        options.append(outside)
    nxt = []
    for basis, opt in zip(bases, options):
        j = next(i for i in opt if i not in used)
        used.add(j)
        nxt.append(basis+(j,))
        linear_coeff(rows+(row,), nxt[-1], row, p)
    return (rows+(row,), tuple(nxt)), None


def affine():
    # Small translations, constants and rank-deficient projections.
    for p in (2, 3, 5):
        domain = tuple(product(range(2), repeat=3))
        for a in product(range(p), repeat=3):
            for h in range(p):
                expected = tuple((h+a[0]*x+a[1]*y+a[2]*z) % p for x, y, z in domain)
                actual = tuple((h+dot(a, x, p)) % p for x in domain)
                check("affine", actual, expected)
        a = (1, 0, p-1)
        wanted = tuple((1+x-z) % p for x, y, z in domain)
        check("translation", tuple((1+dot(a, x, p)) % p for x in domain), wanted, **{
            "linear_only%d" % p: tuple(dot(a, x, p) for x in domain),
            "constant%d" % p: (1,)*8,
            "wrong_column%d" % p: tuple((1+x-y) % p for x, y, z in domain)})
    for p, base_count in ((2, 1), (3, 3)):
        n = 8
        # Each test forbids a residue. The truth oracle below uses scalar formulas.
        r = (1, 1, 1, 0, 0, 0, 0, 0)
        s = (0, 0, 0, 1, 1, 1, 0, 0)
        w = (1, 1, 1, 1, 1, 1, 1, 0)
        e = (0, 0, 0, 0, 0, 0, 1, 1)
        systems = (((r, 1), (s, 0)), ((r, 0),), ((w, 1), (e, 0)), ((s, 1),))
        empty = ((), ((),)*base_count)
        for batch in (1, 2):
            for limit in (1, 2, 5):
                dropped, leaves = [], []

                def walk(i, state, chosen, killed, small):
                    if len(chosen) >= limit:
                        dropped.append(chosen)
                        return
                    if i == len(systems):
                        leaves.append((chosen, killed, small))
                        return
                    temp = state
                    while len(temp[0])-len(state[0]) < batch:
                        for row, _ in systems[i]:
                            nxt, _ = try_extend(temp, row, p)
                            if nxt is not None:
                                temp = nxt
                                break
                        else:
                            factors = []
                            for row, shift in systems[i]:
                                _, info = try_extend(temp, row, p)
                                c, diff = info
                                factors.append((temp[0], c, diff, shift))
                            walk(i+1, state, chosen, killed, small+((i, factors),))
                            return
                    walk(i+1, state, chosen, killed+(i,), small)
                    walk(i+1, temp, chosen+(i,), killed, small)

                walk(0, empty, (), (), ())
                lost = bad = 0
                values, targets, unsigned, no_low, no_product = [], [], [], [], []
                for x in product(range(2), repeat=n):
                    u, v = sum(x[:3]), sum(x[3:6])
                    truth = (int((1+u) % p != 0 and v % p != 0), int(u % p != 0),
                             int((1+u+v+x[6]) % p != 0 and (x[6]+x[7]) % p != 0),
                             int((1+v) % p != 0))

                    def outer(z):
                        a, b, c, d = z
                        return (a or b) ^ (c and (1-d)) ^ d

                    gated = tuple(prod(pow(dot(row, x, p)+h, p-1, p)
                                       for row, h in sys) for sys in systems)
                    check("membership", gated, truth)
                    value = total = positive = free = 0
                    for chosen, killed, small in leaves:
                        prefix = prod(gated[i] for i in chosen)
                        check("partition", sorted(chosen+killed+tuple(i for i, _ in small)),
                              list(range(len(systems))))
                        z = [0]*len(systems)
                        for i, factors in small:
                            a = 1
                            for rows, coeff, residual, shift in factors:
                                pins = tuple(dot(r0, x, p) for r0 in rows)
                                a *= int((shift+dot(pins, coeff, p)+dot(residual, x, p)) % p != 0)
                            z[i] = a
                            check("residual", a, truth[i])
                        for flags in product(range(2), repeat=len(chosen)):
                            for i, flag in zip(chosen, flags):
                                z[i] = flag
                            answer = outer(z)
                            signed = (-1)**flags.count(0)*answer
                            value += prefix*signed
                            total += prefix*answer
                            positive += prefix*answer*all(flags)
                            free += signed
                    values.append(value % p)
                    targets.append(outer(truth))
                    unsigned.append(total % p)
                    no_low.append(positive % p)
                    no_product.append(free % p)
                    danger = any(all(truth[i] for i in branch) for branch in dropped)
                    lost += int(danger)
                    bad += int(value % p != outer(truth))
                    if not danger:
                        check("expansion", value % p, outer(truth))
                check("cutoff", bad <= lost, True)
                if not dropped:
                    check("complete", bad, 0)
                if p == 3 and limit == 5 and batch == 1:
                    check("difference", values, targets, plus_sign=unsigned,
                          missing_low=no_low, drop_prefix=no_product)
                if p == 3 and limit == 1 and batch == 1:
                    check("rare-needed", bad > 0 and lost >= bad, True)
        # Exact support-factor bound for two independent triples of columns.
        for shifts in product(range(p), repeat=2):
            hit = sum((sum(x[:3])+shifts[0]) % p != 0 and
                      (sum(x[3:])+shifts[1]) % p != 0 for x in product(range(2), repeat=6))
            theta = Q(0) if p == 2 else Q(1, 2)
            eta = Q(p-1, p)*(1+(p-1)*theta**base_count)
            check("basis-bound", Q(hit, 64) <= eta**2 < 1, True)


def first_term(dnf, env):
    for term in dnf:
        if all(env[i] in (-1, v) for i, v in term):
            return term
    return ()


def switching():
    dnfs = ((((0, 1), (1, 0)), ((2, 1), (3, 0), (4, 1)), ((5, 0),)),
            (((3, 1), (0, 0)), ((2, 0), (4, 0)), ((5, 1),)),
            (((1, 1),), ((4, 1), (5, 0)), ((0, 0), (2, 0))))
    N = 6

    def lists(dnf, env, prefix=()):
        term = first_term(dnf, env)
        live = tuple(k for k, (i, v) in enumerate(term) if env[i] < 0)
        if not live:
            return
        for ans in product(range(2), repeat=len(live)):
            cur = env.copy()
            for k, val in zip(live, ans):
                cur[term[k][0]] = val
            seq = prefix+((term, live, ans),)
            if sum(len(b[1]) for b in seq) >= 2:
                yield seq
            else:
                yield from lists(dnf, cur, seq)

    def traces(env, history=(), q=0):
        for j, dnf in enumerate(dnfs):
            seq = next(lists(dnf, env), None)
            if seq is None:
                continue
            ids = [term[k][0] for term, loc, _ in seq for k in loc]
            for actual in product(range(2), repeat=len(ids)):
                cur = env.copy()
                for i, v in zip(ids, actual):
                    cur[i] = v
                h = history+((j, seq, actual),)
                if q+len(ids) >= 3:
                    yield h
                else:
                    yield from traces(cur, h, q+len(ids))
            return

    def decode(encoded, records, mode):
        cur = list(encoded)
        restore = []
        for j, seq, actual in records:
            ids = []
            for loc, ans in seq:
                term = first_term(dnfs[j], cur)
                if max(loc) >= len(term):
                    return None
                for k, v in zip(loc, ans):
                    i = term[k][0]
                    ids.append(i)
                    cur[i] = 1-v if mode == "flip" else v
            if mode != "canonical":
                for i, v in zip(ids, actual):
                    cur[i] = v
            restore.extend(ids)
        for i in restore:
            cur[i] = -1
        return tuple(cur)

    multi = different = overshoot = 0
    failures = Counter()
    for env in product((-1, 0, 1), repeat=N):
        for history in traces(list(env)):
            enc, rec = list(env), []
            for j, seq, actual in history:
                for term, loc, ans in seq:
                    for k in loc:
                        i, v = term[k]
                        enc[i] = v
                rec.append((j, tuple((loc, ans) for _, loc, ans in seq), actual))
                different += int(tuple(a for _, _, ans in seq for a in ans) != actual)
            multi += int(len(rec) > 1)
            overshoot += int(sum(len(ans) for _, _, ans in rec) > 3)
            check("decode", decode(enc, rec, "normal"), env)
            failures["truncated"] += int(decode(enc, rec[:1], "normal") != env)
            failures["canonical"] += int(decode(enc, rec, "canonical") != env)
            failures["flip"] += int(decode(enc, rec, "flip") != env)
    check("switch-coverage", (multi > 0, different > 0, overshoot > 0), (True,)*3)
    check("decode-faults", 0, 0, no_second_list=failures["truncated"],
          lost_actual=failures["canonical"], flip_path=failures["flip"])


# Systematic RM(1,3), all odd message masks.
E = (1, 2, 4, 8, 7, 11, 13, 14)
ET = tuple(word(bit(a, i) for a in E) for i in range(4))
ENC = tuple(word(par(x & a) for a in E) for x in range(16))


def accumulator(x, row, length, record):
    z = 0
    partial = []
    for i in range(length):
        z ^= bit(row, i) & bit(x, i)
        partial.append(z)
    if record:
        # Independent prefix oracle, including positions where the coefficient is 0.
        expected = tuple((x & row & ((2 << i)-1)).bit_count() % 2 for i in range(length))
        check("accumulator", tuple(partial), expected)
    return z, tuple(partial)


def trace(x, z, record=False):
    states = []
    for row in E:
        val, partial = accumulator(x, row, 4, record)
        states.append(partial)
    X = word(row[-1] for row in states)
    prods = tuple(bit(z, 2*j+c) & (bit(X, j) == c) for j in range(8) for c in range(2))
    V = word(prods[i] ^ prods[i+1] for i in range(0, 16, 2))
    outs = tuple(accumulator(V, row, 8, record) for row in ET)
    if record:
        check("selectors", (X, prods), (ENC[x], tuple(int(par(x & a) == c) *
              bit(z, 2*j+c) for j, a in enumerate(E) for c in (0, 1))))
        check("products", V, word(bit(z, 2*j+par(x & a)) for j, a in enumerate(E)))
    return word(y for y, _ in outs), (x, tuple(states), X ^ 255, prods, V, outs)


def mask_image(z):
    # Independent column representation for (9), x0 followed by four tag columns.
    cols = [0]*5
    for j, a in enumerate(E):
        for c in range(2):
            if bit(z, 2*j+c):
                for i, present in enumerate((1-c,)+bits(a, 4)):
                    if present:
                        cols[i] ^= a
    return tuple(cols)


def privacy():
    kernel = tuple(z for z in range(65536) if not any(mask_image(z)))
    check("kernel", len(kernel), 32, injective=1)
    dual = tuple(u for u in range(256) if all(par(a & b & u) == 0 for a in ET for b in ET))
    check("square", dual, (0, 255), visible_code=tuple(sorted(ENC)))
    vs = tuple(v for v in range(256) if all(par(v & row) == 0 for row in ET))
    expected = sorted(product(vs, dual))
    for face in product((-1, 0, 1), repeat=4):
        insert = sum(1 << (2*i+1-c) for i, c in enumerate(face) if c >= 0)
        for x in range(16):
            legal = all(c < 0 or bit(x, i) == c for i, c in enumerate(face))
            h0 = word(int(c >= 0) for c in face)
            if not legal:
                check("illegal", trace(x, insert)[0],
                      word(int(c >= 0 and bit(x, i) != c) for i, c in enumerate(face)))
                continue
            views = []
            for k0 in kernel:
                z = k0 ^ insert
                out, path = trace(x, z, True)
                check("pins", out, 0)
                v = path[4]
                h = word(bit(z, 2*j+1-par(x & a)) for j, a in enumerate(E))
                views.append((v, v ^ h ^ h0))
                for i, c in enumerate(face):
                    if c >= 0:
                        check("upgrade", trace(x, z ^ (1 << (2*i+1-c))), (out, path))
            check("coset", sorted(views), expected)
    check("upgrade-mutation", trace(5, 2 << 2), trace(5, 0),
          flip_visible=trace(5, 1 << 2), wrong_position=trace(5, 2))
    _, part = accumulator(13, 11, 4, True)
    check("carry", part, (1, 1, 1, 0), no_copy=(1, 0, 0, 1), reverse=part[::-1])
    # Fix v=0. Split each of 8 hidden groups into two uniform additive shares.
    # Two shares per selector. Every intermediate sum must already be zero
    # for an unchosen selector, even when both underlying shares equal one.
    for selector, a, b in product(range(2), repeat=3):
        partial = tuple(accumulator(y, 3, 2, True)[1] for y in
                        (word((selector*a, selector*b)), word((0, 0))))
        check("split-trace", partial[0], (selector & a, selector & (a ^ b)))
        if not selector and a == b == 1:
            check("early", partial[0], partial[1], sum_first=(a, a ^ b))

    def split_law(flag):
        return tuple(word(y for i in range(8) for y in
                          (bit(a, i), bit(a ^ u ^ flag, i)))
                     for a in range(256) for u in dual)

    laws = split_law(0), split_law(1)
    for size in range(1, 4):
        for subset in combinations(range(16), size):
            mask = sum(1 << j for j in subset)
            c0, c1 = (Counter(z & mask for z in law) for law in laws)
            check("split", sorted(c0.items()), sorted(c1.items()))
            check("split-uniform", tuple(sorted(c0.values())), (512 >> size,)*(1 << size))

    def adaptive(z):
        a = bit(z, 0)
        b = bit(z, 1+2*a)
        c = bit(z, 4+2*b+a)
        return 4*a+2*b+c

    transcripts = [tuple(Counter(map(adaptive, law))[i] for i in range(8)) for law in laws]
    check("adaptive", transcripts[0], (64,)*8, constant_last=(128, 0)*4)
    check("adaptive", transcripts[1], transcripts[0])
    leak = tuple(sum(par(z & 15) for z in law) for law in laws)
    check("threshold", leak, (0, 512), overclaim=(0, 0))
    # Probe all entries of a tensor generator and its transpose.
    tensor = tuple(word(bit(a, i)*bit(b, j) for i in range(4) for j in range(4))
                   for a in E for b in E)
    for x in (0, 1, 5, 0x86d3, 0xbade, 0xffff):
        along = [ENC[(x >> (4*i)) & 15] for i in range(4)]
        y = word(bit(ENC[word(bit(z, j) for z in along)], i)
                 for i in range(8) for j in range(8))
        check("tensor", y, word(par(x & row) for row in tensor))
        for z in (1, 0x85327, 0xabcdef729c4311):
            columns = [word(bit(z, i*8+j) for i in range(8)) for j in range(8)]
            first = [word(par(col & r) for r in ET) for col in columns]
            actual = word(par(word(bit(c, i) for c in first) & r)
                          for i in range(4) for r in ET)
            target = 0
            for i, row in enumerate(tensor):
                if bit(z, i):
                    target ^= row
            check("transpose", actual, target)
            check("adjoint", par(x & actual), par(y & z))


def gate(op, a, b):
    return a & b if op == "&" else a | b


def evaluate(f, x):
    if type(f) is bool:
        return int(f)
    if type(f) is int:
        return bit(x, abs(f)-1) ^ (f < 0)
    op, a, b = f
    return gate(op, evaluate(a, x), evaluate(b, x))


def restrict(f, i, v):
    if type(f) is bool:
        return f
    if type(f) is int:
        return bool(v ^ (f < 0)) if abs(f) == i+1 else f
    op, left, right = f
    a, b = restrict(left, i, v), restrict(right, i, v)
    if type(a) is bool:
        return b if a == (op == "&") else a
    if type(b) is bool:
        return a if b == (op == "&") else b
    return (op, a, b)


def leaves(f):
    if type(f) is bool:
        return Counter()
    if type(f) is int:
        return Counter({abs(f)-1: 1})
    return leaves(f[1])+leaves(f[2])


def sensitive(f, x, live):
    return frozenset(i for i in live if evaluate(f, x) != evaluate(f, x ^ (1 << i)))


def formulas():
    fs = (
        ("|", ("&", 1, ("|", -2, 3)), ("&", 4, -5)),
        ("&", ("|", ("&", 1, 2), ("&", -1, -3)), ("|", 1, ("&", -4, 5))),
        ("|", ("&", 1, ("|", 2, -3)), ("&", -1, ("|", -2, 4))),
        ("&", ("|", 1, -1), ("|", ("&", 1, -2), ("&", -1, 2))),
    )
    domain = frozenset(range(5))
    for f in fs:
        table = [evaluate(f, x) for x in range(32)]
        for x in range(32):
            base = sensitive(f, x, domain)

            def descend(cur, live, batch, mass, drift, heavy_total, step):
                s0 = sensitive(cur, x, live)
                check("survivors", s0 == base & live, True)
                check("semantics", evaluate(cur, x), table[x])
                l = len(live)
                if l == 1:
                    check("trajectory", drift+heavy_total, Q(len(s0), l)-Q(len(base), 5))
                    return mass
                freq = leaves(cur)
                i = min(live, key=lambda j: (-freq[j], j))
                # Exercise the heavy rule at small scale, A = 3/2.
                heavy = not batch and 2*freq[i]*l > 3*sum(freq.values())
                opts = (i,) if heavy else sorted(live)
                to_remove = 1 if heavy else (batch or min(l-1, step))
                total = mean = Q(0)
                for j in opts:
                    after = live-{j}
                    nxt = restrict(cur, j, bit(x, j))
                    z = len(sensitive(nxt, x, after))
                    change = Q(z, l-1)-Q(len(s0), l)
                    delta = Q(len(s0)-l*int(j in s0), l*(l-1))
                    check("increment", change, delta)
                    if heavy:
                        check("heavy", (change >= Q(-1, l-1),
                                        sum(leaves(nxt).values()) <= sum(freq.values())-freq[j]),
                              (True, True))
                    mean += change / len(opts)
                    total += descend(nxt, after, to_remove-1, mass/len(opts),
                                     drift+(0 if heavy else change),
                                     heavy_total+(change if heavy else 0), step)
                if not heavy:
                    check("martingale", mean, 0)
                return total

            for step in (1, 2):
                check("path-mass", descend(f, domain, 0, Q(1), Q(0), Q(0), step), 1)
            for k in range(1, 5):
                inc = []
                for subset in combinations(range(5), k):
                    v = len(base.intersection(subset))
                    d = Q(len(base)-v, 5-k)-Q(len(base), 5)
                    check("batch", d, Q(k*len(base)-5*v, 5*(5-k)))
                    inc.append(d)
                check("batch-mean", sum(inc), 0)

        # Uniform independent live bits of density 1/2, fair fixed bits.
        # Fourier weights by direct summation. Also count exact integer degree.
        def walsh(values):
            return [Q(sum((1-2*y)*sg(i & j) for i, y in enumerate(values)), len(values))
                    for j in range(len(values))]

        original = walsh(table)
        expected = [Q(0)]*6
        for j, a in enumerate(original):
            d = j.bit_count()
            for r in range(d+1):
                expected[r] += a*a*Q(comb(d, r), 2**d)
        observed = [Q(0)]*6
        for env in product((-1, 0, 1), repeat=5):
            live = [i for i, a in enumerate(env) if a == -1]
            pinned = word(int(v == 1) for v in env)
            values = [table[pinned+sum(bit(y, j) << i for j, i in enumerate(live))]
                      for y in range(1 << len(live))]
            coeffs = walsh(values)
            for j, a in enumerate(coeffs):
                observed[j.bit_count()] += a*a*Q(1, 2**(10-len(live)))
            deg = max(j.bit_count() for j, a in enumerate(coeffs) if a)
            mob = [sum(sg(j ^ i)*v for i, v in enumerate(values) if i & j == i)
                   for j in range(len(values))]
            check("moebius", max([0]+[i.bit_count() for i, v in enumerate(mob) if v]), deg)
            for p in (2, 3, 5):
                check("field", tuple(sum(a for j, a in enumerate(mob) if j & y == j) % p
                                     for y in range(len(values))), tuple(values))
            if deg:
                check("granularity", all((a*2**(deg-1)).denominator == 1 for j, a in
                                        enumerate(coeffs) if j.bit_count() == deg), True)
        check("spectral", observed, expected)
    check("total-delta", Q(1, 2)-Q(3, 5), Q(-1, 10),
          reversed_drift=Q(1, 10), old_denominator=Q(-2, 25), drop_numerator=Q(-1, 5))
    for a, b, y in ((0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0)):
        check("port", a | (y & b), (a, b)[y])
    family = [int(any(evaluate(f, x) for f in fs[:2])) for x in range(32)]
    changing = [sum(family[x] != family[x ^ (1 << i)] for i in range(5)) for x in range(32)]
    check("edge", sum(changing), 2*sum(n*y for n, y in zip(changing, family)),
          forget_reversal=sum(n*y for n, y in zip(changing, family)))
    gap = Q(sum(y*sg(i) for i, y in enumerate(family)), 16)
    check("parity", abs(gap) <= Q(sum(changing), 160), True)
    for i, y in enumerate(family):
        if y:
            for f in fs[:2]:
                if evaluate(f, i):
                    check("positive", len(sensitive(f, i, domain)) >= changing[i], True)


def main():
    for fn in (full_cube, punctures, affine, switching, privacy, formulas):
        before = sum(counts.values())
        fn()
        print(fn.__name__, sum(counts.values())-before)
    print("clauses", counts["clauses"], "quartic", counts["quartic"])
    print("pairs", counts["pair"], "quadratic", counts["quadratic"], "drops", counts["descent"])
    print("decoded", counts["decode"], "residuals", counts["residual"], "expansions", counts["expansion"])
    print("views", counts["coset"], "upgrades", counts["upgrade"], "accumulators", counts["accumulator"])
    print("split projections", counts["split"], "trajectories", counts["trajectory"],
          "increments", counts["increment"], "heavy", counts["heavy"])
    print("checks", sum(counts.values()), "mutants rejected", len(mutations))
    print("ordered digest", digest.hexdigest())


if __name__ == "__main__":
    main()
