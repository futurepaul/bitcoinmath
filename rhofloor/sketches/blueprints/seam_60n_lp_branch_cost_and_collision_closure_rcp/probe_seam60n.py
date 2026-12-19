"""Finite certificates for Seam 60N. Python standard library, no solver."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb


def eq(observed, expected, why):
    if observed != expected:
        raise ArithmeticError((why, observed, expected))


def require(test, why):
    if not test:
        raise ArithmeticError(why)


def neg(word):
    return tuple(-x for x in word)


def polarities(xs):
    return product(*[(x, -x) for x in xs])


LIVE = tuple(range(1, 11))
ROOT = (-7, 4, 3)
BLOCKS = ((1, 2, 3), (-1, 4, 5), (-2, -4, 6), (-3, -5, -6))
CORNERS = tuple(polarities((8, 9, 10)))


def signed(cap):
    for i in range(cap+1):
        for names in combinations(LIVE, i):
            yield from polarities(names)


def instance():
    first = ((1, -7, 3), (-1, 4, -2), (3, 5, -7), (1, -2, -7))
    mid = BLOCKS[:2]+((-2, 5, 6), (4, -7, -6))
    steps = [(ROOT, d) for d in first]+list(zip(first, mid, strict=True))
    steps.extend(zip(mid[2:], BLOCKS[2:], strict=True))
    ids = [2*int(a*b < 0)+int(a*c < 0) for a,b,c in CORNERS]
    eq(ids, [0, 1, 2, 3, 3, 2, 1, 0], 'antipodal classes')
    steps.extend((BLOCKS[i], neg(z)) for i,z in zip(ids, CORNERS, strict=True))
    eq([len(set(g)-set(d)) for g,d in steps], [1,2,1,2,1,1,2,2,1,2]+[3]*8,
       'new guard counts')
    words = [neg(ROOT)]+[(u,)+neg(d) for g,d in steps for u in g if u not in d]
    eq((len(words), len(set(map(frozenset, words)))), (40,40), 'distinct bans')
    return steps, words


def literal_masks(names):
    full = (1 << (1 << len(names)))-1
    masks = {}
    for i,a in enumerate(names):
        zero = full // ((1 << (1 << i))+1)
        masks[-a], masks[a] = zero, full ^ zero
    return full, masks


def meet(full, masks, word):
    ans = full
    for t in word:
        ans &= masks[t]
    return ans


def legal_input(c):
    return 1 <= len(c) <= 3 and len(c) == len(set(map(abs, c))) and 0 not in c


def legal_line(c, prev):
    return len(c) <= 3 and len(prev) <= 2


def check_proof(steps, words):
    eq([(j,k) for j,k in product(range(5),range(4)) if legal_line(range(j),range(k))],
       list(product(range(4),range(3))), 'width and fan-in')
    examples = ((),(1,),(-1,2),(-1,2,3),(-1,2,3,4),(1,2,3,4,5),(3,3),(2,-2),(0,))
    eq([legal_input(c) for c in examples], [False,True,True,True,False,False,False,False,False],
       'input arity including boundary four')
    full, masks = literal_masks(LIVE+(11,))

    def clause(c):
        return full ^ meet(full, masks, neg(c))

    used = {masks[i] for i in range(-10,11) if i}
    eq(len(used),20,'signed live names')
    lines, paid, inputs, org, resources = [], set(), [], set(), []

    def atom(value):
        name = 101+len(paid)
        paid.add(name)
        if value is not None:
            require(value not in used and value not in (full,0), 'distinct paid sign')
            masks[name], masks[-name] = value, full ^ value
            used.update((value, full ^ value))
        return name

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
        v = 12+len(inputs)//2
        actual = (c[:2]+(v,), c[2:]+(-v,))
        eq(actual, (tuple(list(c)[:min(2,len(c))]+[v]), tuple(list(c)[2:]+[-v])),
           'canonical raw clauses')
        require(set(map(abs,c)).issubset({1,2,3,4,5,6,7,8,9,10,11}),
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
        for x in polarities(c):
            for letter in (v,-v):
                value = x+(letter,)
                hit = tuple(any(t in value for t in row) for row in actual)
                eq(hit, (letter==v or any(t in x for t in c[:2]),
                         letter==-v or any(t in x for t in c[2:])), 'direct input values')
        value = (cof[0][0]&cof[1][0]) | (cof[0][1]&cof[1][1])
        eq(value,clause(c),'existential input projection')
        return line((atom(value),),tuple(ids),base=True)
    proved = {}
    proved[ROOT] = line(ROOT, (flag((-11,)), flag((11,)+ROOT)))
    for g,d in steps:
        src = tuple(u for u in g if u not in d)
        require(len(set(map(abs,src+d))) == len(src)+3, 'independent guard')
        ids = [flag((-u,)+d) for u in src]
        j = ids[0]
        for length in range(2,len(src)+1):
            part = src[:length]
            for point in polarities(part+d):
                z = sum(t in point for t in d)
                guard = sum(t in point for t in part)
                eq(length*z >= guard, all(t not in point or z>=1 for t in part),
                   'affine joint')
            value = clause(d) | meet(full,masks,neg(part))
            eq(value, masks[lines[j][0][0]] & masks[lines[ids[length-1]][0][0]], 'exact joint')
            j = line((atom(value),),(j,ids[length-1]))
        resources.append(masks[lines[j][0][0]])
        proved[d] = line(d,(proved[g],j))
    ids = [proved[neg(z)] for z in CORNERS]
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
    eq(reach,set(range(170)),'all lines used')
    eq(len(lines),170,'actual size')
    eq((paid,len(used),len(inputs),len(set(inputs))), (set(range(101,245)),144,82,82),
       'all paid signs')
    eq(Counter(abs(t) for row in inputs for t in row if abs(t) >= 12),
       {i:2 for i in range(12,53)}, 'private bits')
    fixed = set()
    while True:
        remain = {w-fixed for w in org if not fixed.intersection(neg(w))}
        gain = {-next(iter(w)) for w in remain if len(w)==1}
        if not gain:
            break
        require(gain-fixed, 'new unit')
        fixed.update(gain)
    eq(fixed,paid,'exact unit closure')
    eq(remain,set(map(frozenset,words)),'all extracted restrictions')
    live, bits = literal_masks(LIVE)
    items = [(2, live ^ meet(live,bits,neg(ROOT)))]
    for value,(g,d) in zip(resources,steps,strict=True):
        reduced = value & live
        eq(value, reduced*(full//live), 'switch independent')
        eq(reduced,(live^meet(live,bits,neg(d))) | meet(live,bits,neg(g)), 'live joint')
        items.append((1,reduced))
    layers = [[live]]+[[] for _ in range(5)]
    for cost,mask in items:
        for i in reversed(range(cost,6)):
            layers[i].extend(r & mask for r in layers[i-cost])
    eq(list(map(len,layers)), [comb(18,s)+(comb(18,s-2) if s>=2 else 0)
                              for s in range(6)], 'weighted resources')
    seen,empty = Counter(),Counter()
    found = set()
    for w in signed(5):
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


def trace(words, seed, b):
    """Every pass retains ALL queries, including the last failed pass."""
    full, lit = literal_masks(LIVE)
    forbid = [meet(full, lit, w) for w in words]
    fixed, history = set(seed), []
    while True:
        base = meet(full, lit, fixed)
        extra = []
        for i,w in enumerate(words):
            if any(-a in fixed for a in w):
                continue
            if len(set(w)-fixed) <= 3:
                base &= ~forbid[i]
            else:
                extra.append(i)
        answers, imports, impossible = {}, set(), False
        for query in combinations(extra, min(b,len(extra))):
            models = base
            for j in query:
                models &= ~forbid[j]
            if models:
                gain = frozenset(-t for t in lit if not (models & lit[t]))-fixed
                answers[query] = gain
                imports.update(gain)
            else:
                answers[query] = 'empty'
                impossible = True
        clash = imports.intersection(neg(imports))
        reason = 'unsat' if impossible else 'clash' if clash else 'again' if imports else 'stable'
        history.append((answers, frozenset(imports), reason))
        if reason != 'again':
            return history
        require(imports-fixed, 'new trial import')
        fixed.update(imports)


def enumerator(words):
    # Opposite bit order, explicit assignments, store the indices of all
    # violated words. For b<=1 only singleton extra tests can be requested.
    cube = [set(x) for x in polarities(LIVE)]
    violates = [{i for i,w in enumerate(words) if set(w) <= p} for p in cube]
    require(all(violates), 'formal contradiction')
    records = list(zip(cube, violates, strict=True))

    def run(seed, b):
        records_left = records
        pins = set(seed)
        passes = []
        while True:
            visible, additional = set(), []
            for i,w in enumerate(words):
                restricted = [a for a in w if a not in pins]
                if any(-t in pins for t in restricted):
                    continue
                if len(restricted) == 4:
                    additional.append(i)
                else:
                    visible.add(i)
            records_left = [(p,u) for p,u in records_left if pins <= p and visible.isdisjoint(u)]
            keys = [(j,) for j in additional] if b and additional else [()]
            solutions = {}
            for key in keys:
                points = [p for p,u in records_left if u.isdisjoint(key)]
                solutions[key] = frozenset(set.intersection(*points)-pins) if points else 'empty'
            all_new = frozenset().union(*(t for t in solutions.values() if t != 'empty'))
            stop = 'stable'
            if all_new:
                stop = 'again'
            if any((-x in all_new) for x in all_new):
                stop = 'clash'
            if 'empty' in solutions.values():
                stop = 'unsat'
            passes.append((solutions, all_new, stop))
            if stop in ('unsat', 'clash', 'stable'):
                return passes
            require(all_new-pins, 'new enumerated import')
            pins |= all_new

    return run


def check_trials(words):
    direct = enumerator(words)
    rows = []
    for b in (0,1):
        table = Counter()
        failed = set()
        for seed in signed(2):
            run = trace(words,seed,b)
            eq(run, direct(seed,b), ('all imports and reasons',seed,b))
            reason = run[-1][2]
            table[len(seed), len(run), reason] += 1
            if reason != 'stable':
                failed.add(frozenset(seed))
        survivors = sum(not any(u<=set(p) for u in failed) for p in polarities(LIVE))
        eq(survivors, 0 if b else 1024, 'learned binary inconsistency')
        eq((table.pop((0,1,'stable')),table.pop((1,1,'stable'))), (1,20), 'unseeded and singles')
        rows.append(sorted(table.items()))
    eq(rows, [[((2,1,'stable'),118), ((2,2,'stable'),61), ((2,3,'stable'),1)],
              [((2,1,'clash'),6), ((2,1,'stable'),64), ((2,2,'clash'),8),
               ((2,2,'stable'),27), ((2,2,'unsat'),69), ((2,3,'unsat'),6)]], 'all pair trials')
    eq([t[1:] for t in trace(words,(3,9),1)],
       [({5,-10,-8,-4,-2},'again'),(set(),'unsat')], 'delayed failure')
    eq([t[1:] for t in trace(words,(1,2),0)],
       [({4},'again'),({6},'again'),(set(),'stable')], 'two distinct imports')
    for g in BLOCKS:
        eq(trace(words,neg(g),0)[-1][2], 'unsat', 'failed triple')
        plus = words+[neg(g)]
        failures = {frozenset(s) for z in CORNERS for s in combinations(z,2)
                    if trace(plus,s,0)[-1][2] == 'unsat'}
        eq(failures, {frozenset(s) for z in CORNERS if (g,neg(z)) in instance()[0]
                      for s in combinations(z,2)}, 'exact projections')
        require(all(any(t <= set(z) for t in failures) for z in CORNERS), 'six pairs cover')
    return rows


def gap(left, right):
    return left < 0 and right < 0 and left+right >= -1


def dual():
    grid = sorted({Q(i,d) for d in range(1,6) for i in range(-2*d,2*d+1)})
    counts = Counter()
    for x,y in product(grid, repeat=2):
        hit = gap(x,y)
        eq(hit, max(x,y) < 0 <= 1+x+y, 'exact closed lower boundary')
        if hit:
            require(-1 < min(x,y) and x%1+y%1 >= 1, 'two fractional residues with carry')
            counts[x+y == -1] += 1
    # Two tight leaves. The positive and negative pivot answers keep
    # DIFFERENT old slacks, s and -s. Verify the real identities off-store.
    half = (Q(0), Q(1,2), Q(1))
    for a,b,t,u,left,right in product(half, repeat=6):
        s, g = a+b-1, 1-left+right
        eq((s, -g), (a-(1-b), left-1-right), 'two actual guard slacks')
        for z,pivot,raw in ((s,t-1,1-2*t-s+2*g),(-s,-t,2*t-1+s+2*g)):
            stored = z+2*pivot-2*g
            # At s=0 the two symbolic directions are still distinct.
            eq(stored + raw, -1, 'terminal dual identity')
        for z in (s,-s):
            for ans,extra in ((u-1,1-u),(-u,u)):
                stored = -1-z+2*ans-g
                eq(stored + (z+2*extra+g), -1, 'repair dual identity')
                padded = 2*(-1-z-g)+2*ans
                boxes = 1+z+g
                require(boxes >= 0, 'nonnegative padding')
                eq(padded + (z+2*extra+g) + boxes, -1, 'padded repair')
    obstructions = set()
    for a,b,t,u,v,left,right in product((0,1), repeat=7):
        s, g = a+b-1, 1-left+right
        eq((s, -g), (a-(1-b), left-1-right), 'two actual guard slacks')
        e = Q(s,2)-g+t-1, -Q(s,2)-g-t
        eq(1+sum(e), -2*g, 'top cancellation')
        eq((e[0]%1,e[1]%1), ((a+b-1)%2*Q(1,2),)*2, 'one residue')
        # A separate procedure asks the s split first, then deletes the
        # true fixed store term at leaves, before any cancellation.
        if s >= 0:
            reduced = (t-1-g, -Q(s,2)-g-t)
            eq(reduced[0], e[0]-Q(s,2), 'drop true s, keep its opposite')
            eq(gap(*reduced), False, 'main split after one proactive test')
            mid = 1+sum(reduced)
            eq(mid, -Q(s,2)-2*g, 'remaining half coefficient')
            repair_side = s-1-g
            eq(gap(2*mid,repair_side),False,'opposite sign merge')
            eq(1+2*mid+repair_side,-5*g,'both guards after proactive test')
        else:
            eq(-1-s,0,'fixed negative answer at repair')
            eq(gap(u-1-g,-u-g),False,'remaining repair split')
        if gap(*e):
            obstructions.add((s,t,left,right))
        for z,bit in ((s,u),(-s,v)):
            repair = -1-z-g
            pair = Q(repair,2)+bit-1, Q(repair,2)-bit
            eq(1+sum(pair),repair,'negative-branch cancellation')
            eq(gap(*pair),False,'repair is safe')
            padded = repair+bit-1, repair-bit
            eq(1+sum(padded),2*repair,'padded cancellation')
            eq(tuple(v%1 for v in padded),(0,0),'no extra fractional residues')
            good = z-2*g
            eq(1+good+repair,-3*g,'after fixing pivot')
            eq(gap(good,repair),False,'integral scalar step')
    eq(obstructions, {(-1,1,1,0),(1,0,1,0)}, 'both unavoidable points')
    return len(grid),sorted(counts.items())


def feasible(s, ys, ts, us, vs):
    for l,r,t,u,v in zip(ys[:-1],ys[1:],ts,us,vs,strict=True):
        g = 1-l+r
        if abs(s+2*t-1) > 2*g:
            return False
        if s+g+2*min(u,1-u) < 0 or -s+g+2*min(v,1-v) < 0:
            return False
    return True


def lp_extensions():
    # Check each indispensable coefficient by an actual feasible point
    # after dropping it. Also check BOTH witnesses against BOTH forms.
    n, count = 4,0
    half = Q(1,2)
    for s,t,u,v in product((-1,0,1), (0,half,1), (0,half,1), (0,half,1)):
        expected = {1:(0,None,half), 0:(half,None,None), -1:(1,half,None)}[s]
        on = all(a is None or a == b for a,b in zip(expected,(t,u,v),strict=True))
        eq(feasible(s,[1,0],[t],[u],[v]),on,'active LP section')
        eq(feasible(s,[0,0],[t],[u],[v]),True,'disabled LP section')
    for i in range(n):
        ys = [int(j<=i) for j in range(n+1)]
        for z in (-1,1):
            ts = [half]*n
            ts[i] = (1-z)//2
            require(feasible(z,ys,ts,[half]*n,[half]*n), 'projected off-store witness')
        for kind,bit in product(('main','s','r'),(0,1)):
            sign = (1 if bit else -1) if kind=='main' else (1 if kind=='s' else -1)

            def store(z, y, t, u, v):
                carrier = sign*z if kind=='main' else -1-sign*z
                answer = {'main':t,'s':u,'r':v}[kind][i]
                return {'left': y[i]-1,'right':-y[i+1], 'old':carrier,
                        'answer':answer-1 if bit else -answer}

            for drop in ('old','answer','left','right'):
                if (drop=='left' and i==0) or (drop=='right' and i==n-1):
                    continue
                y = ys.copy()
                if drop=='left':
                    y[i] = 0
                if drop=='right':
                    y[i+1] = 1
                if kind=='main':
                    z = -sign if drop=='old' else 0
                else:
                    z = 0 if drop=='old' else -sign
                t,u,v = [Q(1-z,2)]*n, [half]*n, [half]*n
                if drop!='answer':
                    {'main':t,'s':u,'r':v}[kind][i] = bit
                vals = store(z,y,t,u,v)
                eq({j for j,x in vals.items() if x < 0}, {drop}, 'precisely the deleted slack')
                require(feasible(z,y,t,u,v), 'LP extension after single deletion')
                count += 1
    eq(count,84,'all four gadgets and six leaves')
    # The minimum over all adaptive choices of a still unfixed pivot.
    costs = {p:1 for p in product((0,1),repeat=n)}
    for holes in range(1,n+1):
        for p in product((0,1,None),repeat=n):
            todo = [i for i,x in enumerate(p) if x is None]
            if len(todo)!=holes:
                continue
            opts = [sum(costs[p[:i]+(v,)+p[i+1:]] for v in (0,1)) for i in todo]
            eq(set(opts), {1 << holes}, 'every order, both distinct branches')
            costs[p] = min(opts)
    eq((len(costs),costs[(None,)*4]),(81,16),'full pivot cube')
    return count


def chains():
    # A separate subcube computation for each subset of links up to height 3.
    tally = Counter()
    for h in (1,2,3):
        full, lit = literal_masks(range(1,3*h+4))
        off = [meet(full,lit,(-3*i-1,-3*i-2,-3*i-3)) for i in range(h+1)]
        base = (full ^ off[0]) & off[h]
        edges = [lit[3*i+t] & off[i+1] for i in range(h) for t in (1,2,3)]
        for size in range(len(edges)+1):
            for ids in combinations(range(3*h),size):
                possible = base
                for i in ids:
                    possible &= ~edges[i]
                eq(bool(possible), size < 3*h, 'exact broken-link threshold')
                tally[h,bool(possible)] += 1
    eq(sorted(tally.values()), [1,1,1,7,63,511], 'all local windows')
    # Free a payload face, discard two arbitrary classes, or fewer when
    # pinned. The extra forbidden class reserves a requested guard value.
    index = {z:i for z,i in zip(CORNERS,(0,1,2,3,3,2,1,0),strict=True)}
    count = 0
    for i in range(3):
        for keys in combinations((8,9,10),i):
            for p in polarities(keys):
                for avoid in combinations(range(4),2-i):
                    good = [z for z in CORNERS if set(p)<=set(z) and index[z] not in avoid]
                    eq(set().union(*good), set(p)|{v for u in (8,9,10)
                                                   for v in (u,-u) if -v not in p}, 'payload projections')
                    for j in range(4):
                        require(any(index[z]!=j for z in good), 'one more reserved chain')
                    count += 1
    eq(count,42,'all maximal exclusions')
    return sum(tally.values()), count


def quantiles(cuts, t):
    samples = sorted(cuts)
    n = len(samples)
    return {samples[(j*n-1)//t] for j in range(1,t+1)}


def patch(order, other, threshold):
    pref = set(order[:threshold])
    return tuple(x for x in other if x in pref)+tuple(x for x in other if x not in pref)


def patches():
    # All cut multisets of size 5 on four rows, including endpoints and ties.
    from itertools import combinations_with_replacement
    order = (0,1,2,3)
    other = (2,0,3,1)
    count = missed = 0
    for cuts in combinations_with_replacement(range(5),5):
        for t in (1,2,3,4,5,6):
            points = quantiles(cuts,t)
            eq(points, {next(c for c in range(5) if t*sum(u<=c for u in cuts)>=5*j)
                        for j in range(1,t+1)}, 'CDF endpoints')
            for x in order:
                hits = sum(c>x and not any(x<p<=c for p in points) for c in cuts)
                require(hits*t<=5, 'rare per row, ties included')
                missed += hits
            for p in points:
                seq = patch(order,other,p)
                eq(seq,tuple(sorted(order,key=lambda x:(x>=p,other.index(x)))), 'patch order')
                for c in set(cuts):
                    for d in range(5):
                        true = set(order[:c]) & set(other[:d])
                        stop = next((j for j,x in enumerate(seq) if x not in true),4)
                        cover = set(seq[:stop])
                        require(cover<=true, 'inside ambient')
                        if p<=c:
                            require(true.intersection(order[:p]) <= cover, 'all promised rows')
            count += 1
    return count, missed


def predecessor(t, n):
    return (t-2) % n


def four_tags():
    # 59N (2), h=1. At h=0 all successive copy slices are disjoint.
    tags = (0,1,2,3)*3
    edges = set()
    total = 0
    for bits in product((0,1), repeat=4):
        for t in range(2,13):
            i = tags[t-1]
            j = predecessor(t,4)
            eq(j,tags[t-2], 'actual predecessor, including wrap')
            for x in range(16-t):
                if not bits[i]:
                    continue
                exit_here = not bits[j]
                choices = [s for s in (t-1,) if bits[tags[s-1]] and x in range(16-s)]
                eq(choices, [] if exit_here else [t-1], 'unique copy edge or exit')
                edges.add((t,0 if exit_here else t-1))
                total += 1
            eq(set(range(32*i,32*i+32)) & set(range(32*j,32*j+32)), set(), 'thick mode')
    eq(edges, {(t,u) for t in range(2,13) for u in (0,t-1)}, 'both directions tested')
    return len(edges),total


def lift():
    # Split every long clause after its first two literals. Delete helper
    # variables by adding slacks. Extend any feasible LP point greedily.
    half = (Q(0),Q(1,2),Q(1))
    cases = 0
    for size in range(1,7):
        for row in product(half, repeat=size):
            tail = row
            pieces = []
            while len(tail)>3:
                z = max(0,1-tail[0]-tail[1])
                pieces.append(tail[:2]+(z,))
                tail = (1-z,)+tail[2:]
            pieces.append(tail)
            eq([len(c) for c in pieces], [3]*max(0,size-3)+[min(size,3)], 'split arities')
            eq(sum(sum(c)-1 for c in pieces),sum(row)-1,'telescoping clauses')
            eq(all(sum(c)>=1 for c in pieces),sum(row)>=1,'real extension')
            cases += 1
    for a,t,u,l,r in product(half,repeat=5):
        g = 1-l+r
        s = 2*a-1
        eq(2*((1-a)+(1-t)+g-1),1-2*t-s+2*g,'two main clauses')
        eq(2*(a+t+g-1),2*t-1+s+2*g,'opposite main clauses')
        for v in half:
            eq((a+a+u+v+g-1)+(u-v),s+2*u+g,'repair using a copy')
            eq((a+a+1-u+1-v+g-1)+(v-u),s+2*(1-u)+g,'opposite copy')
    return cases


def main():
    steps, words = instance()
    certificates = (dual(),lp_extensions(),lift(),patches(),four_tags(),chains(),check_proof(steps,words))
    eq(certificates, ((41,[(False,36),(True,9)]),84,1092,(756,678),(22,792),(584,42),
                      (184,517248,(0,0,0,1,39,0))), 'certificate totals')
    print('dual grid, deletion witnesses, clause splits, quantiles, tags, windows, saturation')
    print(certificates)
    for b,table in enumerate(check_trials(words)):
        print('extra bans',b,'pair traces',table)


if __name__ == '__main__':
    main()
