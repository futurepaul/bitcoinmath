"""Exact small checks for 59N. Pure Python 3, including optimized mode."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def eq(value, expected, label):
    if value != expected:
        raise ArithmeticError((label, value, expected))


def require(predicate, label):
    if not predicate:
        raise ArithmeticError(label)


def neg(word):
    return tuple(-x for x in word)


def signed(names, cap):
    for j in range(cap+1):
        for t in combinations(names, j):
            yield from product(*[(a, -a) for a in t])


def patterns(n):
    return tuple(product((0, 1), repeat=n))


def shatters(columns):
    rows = range(len(columns[0]))
    out = set()
    for j in range(len(rows)+1):
        for sub in combinations(rows, j):
            realized = {tuple(y[i] for i in sub) for y in columns
                        if all(y[i] != '*' for i in sub)}
            if realized == set(product("01", repeat=j)):
                out.add(sub)
    return out


def trace_checks():
    eq(shatters(("00*", "10*", "11*")), {(), (0,), (1,)}, 'unused star')
    eq(shatters(("0*", "01", "1*")), {(), (0,)}, 'star cannot realize zero')
    eq(shatters(("1*", "00", "0*")), {(), (0,)}, 'star cannot realize one')
    cols = tuple(map(''.join, product("01*", repeat=2)))
    counts = Counter()
    for i in range(1, 512):
        c = [v for j, v in enumerate(cols) if (i >> j) & 1]
        expected = {()}
        for j in (0, 1):
            if all(any(v[j] == a for v in c) for a in "01"):
                expected.add((j,))
        if {"00", "01", "10", "11"} <= set(c):
            expected.add((0, 1))
        eq(shatters(c), expected, 'all partial tables')
        counts[len(expected)] += 1
    return sorted(counts.items())


def ceil_log(n):
    return (n-1).bit_length()


def augment(old, extra):
    return old | extra


def ledger():
    tested = 0
    for e, a, scale in product((12, 15, 32), (16, 19), (1, 3)):
        q = 1 << e
        k, H, m = q+1, e+1, q**a
        A = a*k*H
        D = scale*A
        tau = F(1, 16*H)
        b = 1/tau
        # D levels of rounded decisions, one restriction on each path level.
        B = D*ceil_log(2*int(b)+1)
        r = (1 << 30)*q*H*(A+B)
        R = r//(64*H)
        p = R//(2048*q)
        N = k*m
        width = ceil_log(N)
        eq((N, width), ((2**e+1)*2**(a*e), (a+1)*e+1), 'cell alphabet')
        eq((A, D, tau, b, B), (a*(2**e+1)*(e+1), scale*a*(2**e+1)*(e+1),
                               F(1,16*(1+e)), 16*(1+e), D*(32*H).bit_length()),
           'rounding ledger')
        eq((p,R,r), (8192*(A+B), (1<<24)*q*(A+B), (1<<30)*q*H*(A+B)),
           'density constants')
        require((4*p+H)*256*q <= R and r < m, 'spread conditions')
        c = 1+F(1, 8*H)
        require(1-tau-1/c > F(1,64*H), 'pool coverage')
        # Absolute bits lost before the final local sweep, and its menu.
        debit = B+3*D+k*(1+width)
        eq(debit, D*((32*(1+e)).bit_length()+3)+(q+1)*(2+(a+1)*e), 'mass debit')
        require(debit+40*A < p//2, 'room for sweep')
        tested += 1
    # A pin update with two nonempty parts. Cells are ordered pairs.
    old = frozenset({(0, 1)})
    rows = [frozenset(enumerate((1, i, j))) for i, j in product(range(6), repeat=2)
            if i == 0 or j == 0]
    left = set(rows)
    emitted = []
    while len(left) > 2**(3-len(old)):
        choices = {frozenset(t) for x in left for j in range(3) for t in combinations(x-old, j)}
        key = lambda t: (sum(t <= x for x in left)*2**len(t), sorted(t))
        extra = max(choices, key=key)
        pins = augment(old, extra)
        eq(augment(old,pins), pins, "old pins may be reissued")
        piece = {x for x in left if extra <= x}
        require(pins == frozenset.intersection(*piece), 'pin union')
        emitted.append((sorted(pins), len(piece)))
        left -= piece
    eq(emitted, [([(0,1),(2,0)],6), ([(0,1),(1,0)],5)], 'both whole slices')
    eq(left, set(), 'no double charge')
    bands = 0
    for n,b in product(range(1,40),(1,2,5,10,16)):
        step = max(1,n//b)
        for cut in range(n+1):
            lo = (cut//step)*step
            stop = min(n,lo+step-1)
            eq((lo,stop), (cut-cut%step,min(n,cut+(step-1-cut%step))), 'common band')
            require((stop-lo)*b<=n and n//step+1<=2*b+1, 'bin counts')
            for j in range(n):
                if j<lo or j>=stop:
                    eq(j<cut,j<lo,'exact off band')
            bands += 1
    eq(bands,4095,'all rounded cuts')
    return tested


def closed_control():
    # Two tags, three repetitions, all raw rank bits and both modes.
    n, M, step = 2, 32, 16
    W = n*M
    order = list(range(1, 3*n+1))
    head = 3*n+1
    zeros = [head+i+1 for i in range(n)]
    tags = [head+n+i+1 for i in range(n)]
    tree, start = tags[-1]+1, tags[-1]+2
    nodes = tuple(range(1, start+1))
    edges = {t: ([t-1] if t > 1 else []) for t in order+[head]}
    for i, v in enumerate(zeros):
        edges[v] = [head]
        edges[tags[i]] = [2*n+i+1, v]
    edges[tree] = tags
    edges[start] = [tree]
    eq((nodes, start), (tuple(range(1,14)), 13), 'state count')
    cuts = [set(a) for a in combinations(nodes, start//2)
            if all(set(edges[v]) <= set(a) for v in a)]
    eq(cuts, [set(range(1,7))], 'unique balanced down-set')
    early = cuts[0]
    hits, all_routes, price = Counter(), set(), {}
    witnesses, private = set(), set(nodes)-{start}
    trace = {}
    replay = Counter()
    for h, u, bits in product(range(2), range(4), patterns(n)):
        length = M+(1-M)*h
        for rank in range(W):
            x = rank-step*u
            truth, exits = {}, {}
            truth[start] = x >= 0
            truth[tree] = 0 <= x < n*length
            exits[start] = x >= n*length
            # Variant with a full start and a mode exit. Prefer the tree.
            require(truth[tree] or h+u > 0, 'full-start cover')
            replay[h,truth[tree]] += 1
            outside = x < 0 or exits[start]
            eq(outside, not truth[tree], 'both exterior rays')
            if outside:
                require(h+u > 0, 'exterior fault')
            for i in range(n):
                truth[tags[i]] = i*length <= x < (i+1)*length
                truth[zeros[i]] = (i*length+W*bits[i] <= x < (i+1)*length-W*bits[i])
                exits[zeros[i]] = (rank//M == i and not bits[i] or h+u > 0) and not h
            truth[head] = 0 <= x < h*n
            exits[head] = h and not bits[-1]
            for t in order:
                i = (t-1) % n
                a = i*M*(1-h)
                b = (i+1)*M*(1-h)+(4*n-t)*h
                fee = W*(1-bits[i])
                truth[t] = a+fee <= x < b-fee
                local = rank-16*u
                inside = local in range(8-t) if h else local//32 == i
                eq(truth[t], bool(bits[i] and inside), 'individual copies')
                exits[t] = ((rank//M == i and bits[i] or h+u > 0)
                            and (not h or t == 1 or not bits[(i-1) % n]))
            for v in nodes:
                if not truth[v]:
                    continue
                choices = [w for w in edges[v] if truth[w]]
                if exits.get(v):
                    if not h+u:
                        i = zeros.index(v) if v in zeros else (v-1) % n
                        eq((rank//M, bits[i]), (i, int(v in early)), 'actual hard fault')
                    choices.append(0)
                eq(len(choices), 1, 'unique full-slice routing')
                all_routes.add((v, choices[0]))
            v = start if truth[start] else 0
            path = set()
            while v:
                path.add(v)
                if h and (not any(bits) or all(bits)):
                    price.setdefault((v, u), (rank, bits))
                v = next((w for w in edges[v] if truth[w]), 0)
            if h+u == 0:
                entrance = {w for j in set(nodes)-early for w in edges[j] if w in early}
                left = any(truth[w] for w in entrance)
                right = not any(truth[j] and truth[w] for j in set(nodes)-early
                                for w in edges[j] if w in early)
                eq((left, right), ((rank//M, bits[rank//M]) in {(0,1),(1,1)},
                                   bits[rank//M] == 0), 'forced split')
                eq(bool(path & early), left, 'reached entry')
                hits[left, right] += 1
                trace[bits, rank] = int(left)
            if h:
                for v in private & path:
                    require(0 <= rank-16*u < 8, 'thin bands')
                    witnesses.add((v, u))
    eq(replay, {(0,True):640,(0,False):384,(1,True):32,(1,False):992}, 'full-start split')
    eq(witnesses, set(product(private, range(4))), 'all price witnesses')
    for v in private:
        for u, j in product(range(4), repeat=2):
            rank = price[v, u][0]
            eq(0 <= rank-step*j < 4*n, j == u, 'both crossed bands')
    eq(all_routes, {(j, v) for j in nodes for v in edges[j]} |
       {(j, 0) for j in order+[head]+zeros+[start]}, 'every citation used')
    eq(hits, {(True,False):128, (False,True):128}, 'hard rows')
    for rows in ((0,1), (31,32), (32,63), (0,17,33)):
        hist = Counter(tuple(trace[b,j] for j in rows) for b in patterns(n))
        eq(set(hist.values()), {2**(2-len({j//32 for j in rows}))}, 'conditioned fibers')
    return len(all_routes), len(witnesses), sum(hits.values())


def pair_gap(left,right):
    return -1 < left < 0 and -1 < right < 0


def dual_checks():
    for l,r in product((-2,-1,F(-1,2),0,1),repeat=2):
        eq(pair_gap(l,r),(l,r)==(F(-1,2),F(-1,2)),'gap boundary')
    # Parent store a-1, b+c-1. Pivot t-1 vs -t.
    failures = set()
    for a,b,c,t in product(map(F, (0, F(1,2), 1)), repeat=4):
        s = a-1+2*(t-1), b+c-1-2*t
        inputs = (1-a+1-t-1 + 1-t, (1-b+t-1)+(1-c+t-1))
        eq(tuple(x+y for x,y in zip(s, inputs, strict=True)), (-1,-1), 'actual dual')
        eq(sum(s)/2+1, (a+b+c-2)/2, 'cancellation')
        if all(x.denominator == 1 for x in (a,b,c,t)) and sum(s) >= -2 and max(s) < 0:
            failures.add(tuple(map(int,(a,b,c,t))))
    eq(failures, {(0,1,1,1)}, 'half gap')
    # One integral side suffices. Test only Boolean split slacks.
    hist = Counter()
    for d,e in product(range(1,5), repeat=2):
        for i,j,t in product(range(-6,7),range(-6,7),range(-3,3)):
            a,b = F(i,d),F(j,e)
            left,right = a+t,b-1-t
            if min(left,right) < 0 and max(left,right) < 0 and a+b >= 0:
                require(pair_gap(left,right), 'both strictly fractional')
                require(a.denominator != 1 and b.denominator != 1, 'integral side')
                hist[a+b == 0] += 1
    # Literal tree uses coefficient two for each answer before normalization.
    # On the half grid every omitted answer also has a feasible LP witness.
    for leaf in patterns(3):
        def slack(value, bit):
            return value-1 if bit else -value
        for point in product((F(0), F(1,2), F(1)), repeat=3):
            mismatch = sum((1-x if b else x) for x,b in zip(point,leaf,strict=True))
            s = sum(slack(x,b) for x,b in zip(point,leaf,strict=True))
            for private in (F(0),F(1,2),F(1)):
                first = mismatch+private-1
                second = mismatch+(1-private)-1
                eq(first+second+2*s, -1, 'address leaf real slacks')
        for drop in range(3):
            vals = [F(1,2)]*4
            addr = 2*leaf[0]+leaf[1]
            eq(addr, patterns(2).index(leaf[:2]), 'retained address')
            if drop != 2:
                vals[addr] = leaf[2]
            r = [F(1,2) if i==drop else leaf[i] for i in range(2)]
            actual = tuple(r)+(vals[patterns(2).index(leaf[:2])],)
            eq(actual,tuple(F(1,2) if j==drop else bit for j,bit in enumerate(leaf)),
               'actual proper substore')
            for i,v in enumerate(vals):
                off = abs(r[0]-i//2)+abs(r[1]-i%2)
                require(off+min(v,1-v) >= F(1,2), 'proper substore feasible')
    # Verify the exact decision table of the stored leaf interval.
    forced = set()
    for y in patterns(4):
        outcomes = []
        for x in patterns(2):
            i = 2*x[0]+x[1]
            active = [(a,b) for a,b in product(range(4),range(2))
                      if a//2 == x[0] and a%2 == x[1] and y[a] == b]
            eq(active, [(i,y[i])], 'matching stored leaf')
            (_, answer), = active
            outcomes.append(str(answer))
        forced.add(''.join(outcomes))
    eq(len(shatters(sorted(forced))), 16, 'integer certificate shatter')
    return sorted(hist.items())


def literal_masks(names):
    names = tuple(names)
    full = (1 << (1 << len(names)))-1
    masks = {}
    for i,a in enumerate(names):
        step = 1 << i
        zero = full // ((1 << step)+1)
        masks[-a], masks[a] = zero, full ^ zero
    return full, masks


def meet(full, masks, word):
    ans = full
    for t in word:
        ans &= masks[t]
    return ans


def instance(n):
    if n == 11:
        roots = [(1,2,4),(1,-2,7),(-1,-2,-4),(-1,2,-7)]
        groups = [(3,4,5),(-3,6,7),(-4,-6,8),(-5,-7,-8)]
    else:
        eq(n, 21, 'second instance')
        roots = [(1,2,3),(-1,-2,-3),(4,5,6),(-4,-5,-6)]
        groups = [(7,8,9),(10,11,12),(13,14,15),(16,17,18)]
    payload = list(product(*[(i,-i) for i in range(n-2,n+1)]))
    steps = list(zip(roots,groups,strict=True))
    for z in payload:
        i = 2*int(z[0]*z[1]<0)+int(z[0]*z[2]<0)
        steps.append((groups[i],neg(z)))
    eq([s for s,d in steps[4:]], [groups[i] for i in (0,1,2,3,3,2,1,0)], 'antipodes')
    words = [neg(g) for g in roots]+[(u,)+neg(d) for g,d in steps for u in g if u not in d]
    eq((len(words),len(set(words))), (36,36) if n==11 else (40,40), 'word counts')
    return roots, steps, payload, words


def legal_input(row):
    return 1 <= len(row) <= 4 and len(row)==len(set(map(abs,row)))


def legal_line(c,prev):
    return len(c) <= 3 and len(prev) <= 2


def check_proof():
    eq([(j,k) for j,k in product(range(5),range(4)) if legal_line(range(j),range(k))],
       list(product(range(4),range(3))),'width and fan-in controls')
    examples = ((),(1,),(-1,2,3,4),(1,2,3,4,5),(3,3),(2,-2))
    eq([legal_input(row) for row in examples],[False,True,True,False,False,False],
       'actual arity and duplicate controls')
    n = 11
    roots, steps, payload, words = instance(n)
    full, masks = literal_masks(range(1,16))
    def clause(c):
        return full ^ meet(full, masks, neg(c))
    used = {masks[i] for i in range(-11,12) if i}
    eq(len(used),22,'signed live names')
    lines, paid, inputs, org, resources = [], set(), [], set(), []
    def atom(value):
        name = 12+len(paid)
        paid.add(name)
        if value is not None:
            require(value not in used and value not in (full,0), 'distinct paid sign')
            masks[name], masks[-name] = value, full ^ value
            used.update((value, full ^ value))
        return name
    # Raw switches use numbers 12..15. Give their masks a separate namespace
    # before installing any paid line atoms.
    switches = {a:masks.pop(a) for i in range(12,16) for a in (i,-i)}
    masks.update({(a+1000 if a>0 else a-1000):v for a,v in switches.items()})
    def line(c, prev=(), base=False):
        require(legal_line(c,prev), 'width bounds')
        require(all(0 <= j < len(lines) for j in prev), 'strict order')
        if not base:
            error = meet(full, masks, neg(c))
            for j in prev:
                error &= clause(lines[j][0])
            eq(error, 0, 'semantic inference')
        for w in product(*(lines[j][0] for j in prev)):
            ban = frozenset(neg(c)+w)
            if not ban.intersection(neg(ban)):
                org.add(ban)
        lines.append((c,prev))
        return len(lines)-1
    def flag(c):
        v = 16+len(inputs)//2
        actual = (c[:2]+(v,), c[2:]+(-v,))
        eq(actual, (tuple(list(c)[:min(2,len(c))]+[v]), tuple(list(c)[2:]+[-v])),
           'canonical raw clauses')
        require(set(map(abs,c)).issubset({1,2,3,4,5,6,7,8,9,10,11,1012,1013,1014,1015}),
                'raw namespace')
        cof = []
        ids = []
        for row in actual:
            require(legal_input(row), 'actual input arity')
            require(sum(abs(t)==v for t in row) == 1, 'one private literal')
            pair = []
            for bit in (0,1):
                mask = 0
                for t in row:
                    if abs(t)==v:
                        if (t>0)==bool(bit):
                            mask = full
                    else:
                        mask |= masks[t]
                pair.append(mask)
            cof.append(tuple(pair))
            ids.append(line((atom(None),),base=True))
            inputs.append(row)
        a,b = clause(c[:2]),clause(c[2:])
        eq(cof, [(a,full),(full,b)], 'four exact cofactors')
        require(a!=full and b!=full and a!=(full^b), 'fresh and noncomplementary inputs')
        # Evaluate the raw private clauses independently of the cofactor masks.
        for x in signed_exact(c):
            for letter in (v,-v):
                value = x+(letter,)
                hit = tuple(any(t in value for t in row) for row in actual)
                eq(hit, (letter==v or any(t in x for t in c[:2]),
                         letter==-v or any(t in x for t in c[2:])), 'direct input values')
        value = (cof[0][0]&cof[1][0]) | (cof[0][1]&cof[1][1])
        eq(value,clause(c),'existential input projection')
        return line((atom(value),),tuple(ids),base=True)
    proved = {}
    for i,g in enumerate(roots):
        h = 1012+i
        ids = flag((-h,)), flag((h,)+g)
        proved[g] = line(g,ids)
    for g,d in steps:
        src = tuple(u for u in g if u not in d)
        ids = [flag((-u,)+d) for u in src]
        j = ids[0]
        for length in range(2,len(src)+1):
            part = src[:length]
            require(len(set(map(abs,part+d))) == length+3, 'independent guard')
            for point in signed_exact(part+d):
                z = sum(t in point for t in d)
                guard = sum(t in point for t in part)
                eq(length*z >= guard, all(t not in point or z>=1 for t in part),
                   'affine joint')
            value = clause(d) | meet(full,masks,neg(part))
            eq(value, masks[lines[j][0][0]] & masks[lines[ids[length-1]][0][0]], 'exact joint')
            j = line((atom(value),),(j,ids[length-1]))
        resources.append(value)
        proved[d] = line(d,(proved[g],j))
    ids = [proved[neg(z)] for z in payload]
    while len(ids)>1:
        nxt = []
        for i,j in zip(ids[::2],ids[1::2],strict=True):
            c,d = lines[i][0],lines[j][0]
            eq(d,c[:-1]+(-c[-1],),'adjacent pivot')
            nxt.append(line(c[:-1],(i,j)))
        ids = nxt
    eq(lines[-1][0],(), 'empty conclusion')
    reach = {len(lines)-1}
    for i in reversed(range(len(lines))):
        if i in reach:
            reach.update(lines[i][1])
    eq(reach,set(range(163)),'all lines used')
    eq(len(lines),163,'actual size')
    eq((paid,len(used),len(inputs),len(set(inputs))), (set(range(12,152)),142,80,80),
       'all paid signs')
    eq(Counter(abs(t) for row in inputs for t in row if 16<=abs(t)<1012),
       {i:2 for i in range(16,56)}, 'private bits')
    fixed = set()
    while True:
        remain = {w-fixed for w in org if not fixed.intersection(neg(w))}
        gain = {-next(iter(w)) for w in remain if len(w)==1}
        if not gain:
            break
        fixed.update(gain)
    eq(fixed,paid,'exact unit closure')
    eq(remain,set(map(frozenset,words)),'all extracted restrictions')
    # Eliminate switches: a lone flag is free, a pair costs two.
    live, bits = literal_masks(range(1,12))
    items = [(2, live ^ meet(live,bits,neg(g))) for g in roots]
    for value,(g,d) in zip(resources,steps,strict=True):
        reduced = value & live
        eq(value, reduced*(full//live), 'switch independent')
        eq(reduced,(live^meet(live,bits,neg(d))) | meet(live,bits,neg(g)), 'resource on live cube')
        items.append((1,reduced))
    layers = [[live]]+[[] for _ in range(5)]
    for cost,mask in items:
        for i in reversed(range(cost,6)):
            layers[i].extend(r & mask for r in layers[i-cost])
    eq(list(map(len,layers)), [sum(comb(4,j)*comb(12,s-2*j) for j in range(s//2+1))
                              for s in range(6)], 'weighted resources')
    seen,empty = Counter(),Counter()
    found = set()
    for w in signed(range(1,12),5):
        mask = meet(live,bits,w)
        for i in range(6-len(w)):
            count = sum(not (a & mask) for a in layers[i])
            seen[len(w)] += len(layers[i])
            if count:
                found.add(frozenset(w))
                empty[len(w)] += count
    minimal = {w for w in found if not any(t<w for t in found)}
    eq(minimal,remain,'saturated antichain')
    return len(org),sum(seen.values()),tuple(empty[i] for i in range(6))


def signed_exact(word):
    return product(*[(a,-a) for a in word])


def restrict(words, x):
    seen, hidden = [], []
    for w in words:
        if any(-a in x for a in w):
            continue
        (seen if sum(a not in x for a in w)<=3 else hidden).append(w)
    return seen, hidden


def iterate(imp, seed):
    fixed = set(seed)
    steps = []
    while True:
        answer = imp(fixed)
        if answer is None or answer.intersection(neg(answer)):
            return None
        new = answer-fixed
        steps.append(frozenset(new))
        if not new:
            return tuple(steps)
        fixed.update(new)


def independent(words, k):
    # Full truth table for the eleven-name instance, using negative literals
    # as the bit-zero tests, without any decomposition into guard blocks.
    full, lit = literal_masks(range(1,12))
    forbidden = {w:meet(full,lit,w) for w in words}
    union = 0
    for m in forbidden.values():
        union |= m
    eq(union, full, 'no formal model')
    def run(x):
        m = meet(full, lit, x)
        spare = []
        for w,block in forbidden.items():
            if block & m:
                if len(set(w)-x)==4:
                    spare.append(block)
                else:
                    m &= ~block
        gain = set()
        for extra in (spare if k and spare else [0]):
            test = m & ~extra
            if not test:
                return None
            gain.update(-a for a,z in lit.items() if not (test & z))
        return gain
    return run


def factored(n, words, k):
    # For a fixed payload all visible/added bans factor into 1 or 2 blocks.
    blocks = (tuple(range(1,9)),) if n==11 else (
        (1,2,3,7,8,9,10,11,12), (4,5,6,13,14,15,16,17,18))
    corners = list(signed_exact(range(n-2,n+1)))
    factors = {}
    for i,g in enumerate(blocks):
        full, lit = literal_masks(g)
        for t,m in lit.items():
            factors[t] = i,m
    tab = {}
    for w in words:
        group = {factors[t][0] for t in w if t in factors}
        eq(len(group),1,'no mixed block')
        mask = full
        for t in w:
            if t in factors:
                mask &= factors[t][1]
        js = tuple(j for j,z in enumerate(corners) if all(t in factors or t in z for t in w))
        eq(len(js),1 if abs(w[-1])==n else 8,'corner coverage')
        tab[w] = group.pop(),mask,js
    def erase(table,w):
        i,m,indices = tab[w]
        for j in indices:
            table[j][i] &= ~m
    def run(x):
        v,h = restrict(words,x)
        base = [[full]*len(blocks) for z in corners]
        for a in x:
            if a in factors:
                i,p = factors[a]
                for row in base:
                    row[i] &= p
            else:
                for z,row in zip(corners,base,strict=True):
                    if a not in z:
                        row[0] = 0
        for w in v:
            erase(base,w)
        result = set()
        for extra in combinations(h,min(k,len(h))):
            table = [m.copy() for m in base]
            for w in extra:
                erase(table,w)
            union = [0]*len(blocks)
            options = set()
            for z,row in zip(corners,table,strict=True):
                if all(row):
                    options.update(z)
                    for i,m in enumerate(row):
                        union[i] |= m
            if not options:
                return None
            result.update(t for t in options if -t not in options)
            result.update(-a for a,(i,m) in factors.items() if not (union[i] & m))
        return result
    return run


def orbits(n, words):
    seeds = set(signed(range(1,n+1),2))
    eq(len(seeds),243 if n==11 else 883,'all seeds')
    swaps = []
    if n==21:
        for a in (1,4,7,10,13,16):
            for t in (a,a+1):
                swap = {j:j for j in range(-n,n+1)}
                for s in (1,-1):
                    swap[s*t],swap[s*(t+1)] = s*(t+1),s*t
                eq({frozenset(swap[j] for j in w) for w in words}, set(map(frozenset,words)),
                   'renaming is an automorphism')
                swaps.append(swap)
    while seeds:
        start = min(seeds)
        orbit = {start}
        stack = [start]
        while stack:
            w = stack.pop()
            for p in swaps:
                v = tuple(sorted((p[j] for j in w),key=abs))
                if v not in orbit:
                    orbit.add(v)
                    stack.append(v)
        require(orbit <= seeds, 'disjoint orbits')
        seeds.difference_update(orbit)
        yield start,orbit


def windows(n,k):
    roots,steps,payload,words = instance(n)
    run = factored(n,words,k)
    other = independent(words,k) if n==11 else None
    hist, failed, reps = Counter(), set(), 0
    for seed,orbit in orbits(n,words):
        reps += 1
        trace = iterate(run,seed)
        if other:
            eq(trace,iterate(other,seed),('full mask comparison',seed,k))
        if trace is None:
            failed.update(orbit)
        else:
            hist[len(seed),len(trace)] += len(orbit)
    expect = set()
    if (n,k)==(11,1):
        expect = {s for s in signed(range(1,12),2) if len(s)==2 and
                  (abs(s[0])<=8<abs(s[1]) or (abs(s[0]),abs(s[1])) in ((9,10),(10,11)))}
    eq(failed,expect,'all failures')
    counts = {(11,0):(128,92),(11,1):(88,28),(21,0):(816,24),(21,1):(816,24),(21,2):(768,72)}
    single,double = counts[n,k]
    eq(hist,{(0,1):1,(1,1):2*n,(2,1):single,(2,2):double},'all surviving passes')
    eq(reps, 243 if n==11 else 181, "representatives")
    return reps,single,double,len(failed)


def excludes(witness, t):
    return witness is not None and -t in witness


def repairs():
    tally = []
    for n in (11,21):
        roots,steps,payload,words = instance(n)
        # A single permanently promoted intermediate clause, via unit propagation.
        for g,d in steps[:4]:
            seed = set(neg(d))
            short = {frozenset(w)-seed for w in words if not set(neg(w)) & seed}
            forced = {-next(iter(w)) for w in short if len(w)==1}
            require(set(neg(g)) <= augment(forced,seed), 'discharge by units')
            test = factored(n,words+[neg(d)],0)
            failed = {s for s in signed(range(n-2,n+1),2)
                      if len(s)==2 and iterate(test,s) is None}
            eq(len(failed),6,'exact antipodal projections')
            eq({z for z in payload if any(set(s)<=set(z) for s in failed)},set(payload),
               'the six pairs contradict')
        # Two individually selected windows force opposite third payload signs.
        if n==21:
            for seed in signed(range(19,22),2):
                if len(seed)!=2:
                    continue
                # Restrict to the two witnessing windows. Every other hidden
                # transition can be ignored in this positive test.
                v,h = restrict(words,set(seed))
                gains = []
                for z in payload:
                    if set(seed) <= set(z):
                        g = next(a for a,d in steps[4:] if d==neg(z))
                        extra = [w for w in h if w[1:]==neg(g)]
                        eq(len(extra),3,'whole transition')
                        witness = factored(n,v+extra,3)(set(seed))
                        t, = set(z)-set(seed)
                        require(excludes(witness, t), 'forbid this corner')
                        weak = factored(n,v+extra[:2],2)(set(seed))
                        eq(excludes(weak,t), False, 'two guards leave this corner possible')
                        gains.append(-t)
                eq(gains[0],-gains[1],'opposite imports')
                tally.append(len(gains))
    return len(tally)


def main():
    checks = (trace_checks(),ledger(),closed_control(),dual_checks(),check_proof())
    eq(checks, ([(1,49),(2,140),(3,290),(4,32)],12,(25,48,256),
                [(False,46),(True,32)],(176,297616,(0,0,0,4,32,0))), 'finite certificates')
    print('trace ledger control dual saturation',checks)
    for n,k in ((11,0),(11,1),(21,0),(21,1),(21,2)):
        row = windows(n,k)
        print('signs, extra, (representatives, immediate pairs, import pairs, failed)',n,k,row)
    eq(repairs(),12,'all three-window repairs')
    print('single promotions 8/8, opposed imports 12/12')


if __name__=='__main__':
    main()
