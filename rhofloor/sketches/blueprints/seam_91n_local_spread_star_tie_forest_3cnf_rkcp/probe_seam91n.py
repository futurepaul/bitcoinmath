"""Finite checks only. All thresholds use integer cross-products."""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb, prod


def require(ok, where):
    if not ok:
        raise RuntimeError(where)


def subsets(seq):
    for j in range(len(seq)+1):
        yield from combinations(seq, j)


def specs(row):
    return subsets(tuple(enumerate(row)))


def matches(row, core):
    return all(row[i] == a for i, a in core)


def spread(rows, rate, core=(), factor=1):
    if not rows or not all(matches(x, core) for x in rows):
        return False
    free = sorted(set(range(len(rows[0]))) - dict(core).keys())
    for indices in subsets(free):
        cnt = Counter(tuple(row[i] for i in indices) for row in rows)
        if max(cnt.values()) * rate**len(indices) > factor*len(rows):
            return False
    return True


def graph():
    edges = list(combinations(range(4), 2))
    def defect(colors):
        return tuple(u for u in range(4) if
                     sum(colors[i] for i, e in enumerate(edges) if u in e) % 2 != (u == 0))
    solutions = {x: defect(x) for x in product(range(2), repeat=6)}
    require(Counter(map(len, solutions.values())) == {1:32, 3:32}, "odd charge")
    table = {}
    for cut in subsets(range(6)):
        if len(cut) > 3:
            continue
        giant = min((s for s in subsets(range(4)) if len(s) >= 3 and
                     all(i in cut or ((u in s) == (v in s))
                         for i, (u,v) in enumerate(edges))), key=len)
        for bits in product(range(2), repeat=len(cut)):
            c = tuple(zip(cut, bits, strict=True))
            toggles = {z[0] for row,z in solutions.items()
                       if len(z) == 1 and z[0] in giant and matches(row,c)}
            require(not toggles or set(giant) == toggles, "path flips")
            table[c] = bool(toggles)
            for u in range(4):
                if sum(u in edges[i] for i in cut) == 3:
                    require(table[c] == (sum(bits) % 2 == (u == 0)), "isolated")
    require(all(table[sub] for c in table if table[c] for sub in subsets(c)), "nesting")
    require(len(table) == 233 and sum(table.values()) == 217, "core census")
    return len(table)


def scan(rows, rate, tau):
    count = Counter()
    records = {}
    selected = []
    for x in rows:
        sets = list(specs(x))
        full = [z for z in sets if count[z] == rate**(len(x)-len(z))]
        if full:
            z = full[0]
            records[x] = z, tuple(w for w in selected if matches(w,z))
        else:
            selected.append(x)
            count.update(sets)
    k = len(rows[0])
    require(all(n <= rate**(k-len(z)) for z,n in count.items()), "cap overflow")
    saturated = [z for z,n in count.items() if n == rate**(k-len(z))]
    for j in range(k+1):
        require(sum(len(z) == j for z in saturated) <= comb(k,j)*rate**j,
                "saturation count")
    lost = {x for x in rows if any(len(z) >= tau and matches(x,z) for z in saturated)}
    index = {x:i for i,x in enumerate(rows)}
    for x in set(rows)-lost:
        z, law = records[x]
        require(len(z) < tau and matches(x,z) and spread(law,rate,z), "prefix law")
        require(all(index[y] < index[x] for y in law), "order")
    return lost, len(selected), len(saturated)


def sweep():
    rows = list(product(range(6),repeat=3))
    codes = []
    for key in (lambda x:x, lambda x:(sum(x)%6,x), lambda x:(x[2]-x[1],x)):
        before = len(rows)
        lost,n,u = scan(sorted(rows,key=key),2,2)
        require(n == 8 and 0 < len(lost) < before, "scan counts")
        codes.append((len(lost),u))
        rows = [x for x in rows if x not in lost]
    require(spread(rows,2,(),2), "root law")
    return codes, len(rows)


def peel():
    rows = list(product(range(8),repeat=3))
    def run(cells):
        peeled = []
        groups = []
        while 2*len(peeled) < len(rows):
            cell = max(cells,key=len)
            counts = Counter(z for x in cell for z in specs(x))
            core = max(counts, key=lambda z: counts[z]*4**len(z))
            group = [x for x in cell if matches(x,core)]
            cell[:] = [x for x in cell if not matches(x,core)]
            require(len(group)*4**len(core)*2*len(cells) >= len(rows), "group mass")
            require(spread(group,4,core), "group spread")
            groups.append((len(core),len(group)))
            peeled.extend(group)
        require(spread(peeled,4,(),2), "peeled spread")
        return groups
    wide = run([[x for x in rows if (x[0]//2 == 0) == j] for j in range(2)])
    thin = run([[x for x in rows if x[0] == j] for j in range(8)])
    require(wide == [(0,384)], "wide answer")
    require(thin == [(1,64)]*4, "thin answers")
    return wide,thin


def pack(x, base):
    return sum(z*base**i for i,z in enumerate(x))


def fibers():
    family = defaultdict(list)
    for x in product(range(8), repeat=4):
        key = (x[0]-x[1],x[2]-x[3])
        require(pack(key,16) == pack(x[::2],16)-pack(x[1::2],16), "linearity")
        family[pack(key,16)].append(x)
    require(len(family) == 225, "unique signed digits")
    masses = []
    for a,b in product(range(4),repeat=2):
        fiber = family[pack((a,b),16)]
        require(len(fiber) == (8-a)*(8-b) and spread(fiber,2), "difference caps")
        masses.append(len(fiber))
        for core in (((0,0),(2,0)), ((0,7),(1,6)), ((1,1),(2,3),(3,0))):
            hits = [r for r in fiber if matches(r,core)]
            require(len(hits)*2**len(core) <= len(fiber), "cylinder loss")
            kept = [r for r in fiber if not matches(r,core)]
            require(spread(kept,2,(),2), "conditional")
    rows = list(product(range(4), repeat=3))
    for target in product(range(4), repeat=2):
        section = [x for x in rows if x[:2] == target]
        for x in section:
            require(all(not spread(section,2,z) for z in specs(x) if len(z)<2),
                    "projection")
            require(spread(section,2,tuple(enumerate(target))), "full projection core")
    return sum(masses)


def encode(scores, slots, offsets):
    d = len(scores)
    parents = list(range(d))
    def find(i):
        while parents[i] != i:
            i = parents[i]
        return i
    winners = []
    totals = [0]*d
    increments = []
    for slot, shift in zip(slots,offsets,strict=True):
        best = min(scores[i]+shift[i] for i in slot)
        tied = tuple(i for i in slot if scores[i]+shift[i] == best)
        winners.append(tied)
        start = tied[0]
        totals[start] += 1
        extra = 0
        for i in tied[1:]:
            j,k = find(start),find(i)
            if j != k:
                parents[k] = j
                totals[i] += 1
                extra += 1
        increments.append(extra)
    require(sum(increments) < d and sum(totals) == len(slots)+sum(increments),
            "marginal counts")
    require(all(len({find(i) for i in tie}) == 1 for tie in winners), "forest")
    return (tuple(increments),tuple(totals)),tuple(winners)


def tie_cases(d,slots,offsets):
    decoded = {}
    for scores in product(range(d), repeat=d):
        code, out = encode(scores,slots,offsets)
        direct = tuple(tuple(i for i in s if all(scores[i]-scores[j] <= f[j]-f[i]
                                                 for j in s))
                       for s,f in zip(slots,offsets,strict=True))
        require(out == direct and decoded.setdefault(code,out) == out, "ties decode")
    a = len(slots)
    small = comb(a+d-1,d-1)*comb(a+2*d-2,d-1)
    large = comb(a+2*d,2*d)*comb(a+3*d,d)
    require(len(decoded) <= small <= large, "stars and bars")
    # Count weak compositions independently by extending one coordinate at a time.
    def allot(parts,total):
        ways = [1]+[0]*total
        for _ in range(parts):
            ways = [sum(ways[:i+1]) for i in range(total+1)]
        return ways[-1]
    require(small == allot(a+1,d-1)*allot(d,a+d-1), "sharp margin capacity")
    require(large == allot(a+1,2*d)*allot(a+2*d+1,d), "padded margin capacity")
    return len(decoded)


def ties():
    counts = []
    for d in range(1,5):
        allsets = [s for s in subsets(range(d)) if len(s)>1] or [(0,)]
        counts.append(tie_cases(d,allsets,[(0,)*d]*len(allsets)))
        chain = [(j,j+1) for j in range(d-1)]+[(0,)]
        require(tie_cases(d,chain,[(0,)*d]*d) == 3**(d-1), "path signs")
    require(counts == [1,3,13,75], "weak orders")
    slots = [s for s in subsets(range(3)) if s]
    offsets = [tuple((i+j)%3 for i in range(3)) for j in range(len(slots))]
    counts.append(tie_cases(3,slots,offsets))
    # Repeated slots and arbitrary mixtures of pair and triple ties.
    pool = [s for s in slots if len(s)>1]
    counts.append(sum(tie_cases(3,f,[(0,)*3]*3) for f in product(pool,repeat=3)))
    return counts


PRIMES = (3,2,5,7,11,13,17,19,23,29,31,37)


def locate(word, dictionary, repair=True):
    left,right = 0,len(word)+1
    known = ""
    while right-left > 1:
        j = (left+right)//2
        trunc = {s[:j] for s in dictionary if len(s) >= j}
        prime = next(p for p in PRIMES
                     if len({int(s,2)%p for s in trunc}) == len(trunc))
        table = {int(s,2)%prime:s for s in trunc}
        prefix = word[:j]
        candidate = table.get(int(prefix,2)%prime)
        if candidate is not None and (not repair or prefix == candidate):
            left,known = j,candidate
        else:
            right = j
    return left, tuple(s for s in dictionary if known.startswith(s))


def hash_checks():
    require(sorted(PRIMES) == [n for n in range(2,38) if all(n%i for i in range(2,n))],
            "prime dictionary")
    words = ["".join(x) for x in product("01",repeat=5)]
    pool = sorted({x[:j] for x in words for j in range(1,6)})
    tests = 0
    leaks = 0
    for size in range(3):
        for d in combinations(pool,size):
            for x in words:
                longest = max([0]+[j for j in range(1,6) if any(
                    len(s)>=j and s[:j] == x[:j] for s in d)])
                want = longest,tuple(s for s in d if x.startswith(s))
                require(locate(x,d) == want, "repaired bisection")
                leaks += locate(x,d,False) != want
                tests += 1
    require((tests,leaks) == (62528,31656), "dictionary count")
    for j in range(1,9):
        for primes in subsets((2,3,5,7)):
            collision = any(all(x%p == 0 for p in primes) for x in range(1,2**j))
            require(collision == (prod(primes) < 2**j), "product barrier")
    return tests,leaks


def pyramid():
    n = 8
    counts = Counter()
    for code in range(n+2):
        live = {0}
        for i in range(1,n):
            nxt = {min(i,code)}
            require(all(j in nxt or j+1 in nxt for j in live), "pyramid split")
            live = nxt
        for step in range(1,n):
            occupied = [j+min(j,step) for j in range(n)]
            require(len(set(occupied)) == n and max(occupied) < n+step,
                    "private sites")
            nxt = {occupied[min(code,n-1)]}
            require(all(j in nxt or j+1 in nxt for j in live), "pyramid spread")
            live = nxt
        j = min(code,n-1)
        require(live == {2*j}, "terminal alignment")
        for z in range(3):
            ports = [u for u in range(n) if (u == n-1 or code <= u)
                     and 3*(u-code) <= z-1]
            require(ports == ([j] if z or code>=n else []), "off-grid ports")
            counts[len(ports)] += 1
    require(counts == {0:8,1:22}, "port census")
    sections = {tuple(y[x//2] for x in range(n)) for y in product(range(2),repeat=4)}
    require(len(sections) == 16, "index sections")
    return len(sections)


def sampler():
    # Row-dependent prescriptions on a two-address grid. Expand the moment
    # independently by enumerating every coloring and cell labeling.
    rows = list(product(range(2),repeat=2))
    prescriptions = [[(a,b)] + ([(2+b,a)] if a != b else []) for a,b in rows]
    require(prescriptions == [[(0,0)],[(0,1),(3,0)],[(1,0),(2,1)],[(1,1)]],
            "varying prescription lengths")
    def weight(sample):
        return sum(4**len(p) for p in prescriptions if
                   all(sample[i] == 2*bit for i,bit in p))
    sums = [weight(z) for z in product(range(4),repeat=4)]
    normal = len(sums)
    require(sum(sums) == normal*len(rows), "first moment")
    terms = 0
    for a,b in product(prescriptions,repeat=2):
        if len(dict(a+b)) == len(set(a+b)):
            terms += 4**len(set(a).intersection(b))
    require(sum(x*x for x in sums) == normal*terms, "second moment")
    return terms


def budgets():
    v = 4096
    tau = v//16
    k = 16*v
    t,c = v*v//512,v*v//64
    require((t,c) == (32768,262144), "large size budgets")
    r,s = v//3,(v-1)//2
    h = v//128
    u = t+12+1
    require(u+c+k+1 < tau*(v-r), "II delete")
    require(u+k+s*h+2 <= tau*(s-r), "II patch")
    require((129*v+2)*12+k+2+4096*12*h < tau*(4096-11)*12, "I patch")
    m = v//8
    lt = m*(v-1)
    gap = 8*(lt-13) - 3*(4+lt+t+14)
    require(gap > 0, "common refinement gap")
    require(lt > u+c and 8*lt < 2**(v//2), "order budget")
    for d in range(1,65):
        ceiling = 2**(7*d)
        require(ceiling == 128**d, "answer alphabet")
        require(comb(3*d,2*d)*comb(4*d,d) <= ceiling, "linear cost")
    return tau*(s-r)-u-k-s*h,gap


def data_checks():
    slots = ((0,1),(1,2),(0,2),(0,1,2))
    shifts = ((0,0,0),)*4
    code,answer = encode((0,0,0),slots,shifts)
    good = {
        "toggle": (1,0,0,0),
        "patch": [(i,i) for i in range(4)],
        "prefix": (0,1,2,3),
        "projection": ((0,1),(1,2)),
        "increments": code[0],
        "totals": code[1],
        "co-minima": answer,
        "repair": locate("01100",("00000",)),
        "separate": (2,3,5),
        "ports": (0,1,1),
        "scheme": (4,8,2),
        "order": (0,1,2,3),
    }
    checks = {
        "odd charge": lambda z: sum(z["toggle"])%2 == 1,
        "pair cap": lambda z: spread(z["patch"],2),
        "prefix witnesses": lambda z: set(z["prefix"]) == set(range(4)),
        "projection core": lambda z: matches((1,2,0),z["projection"]) and
            spread([(1,2,j) for j in range(4)],2,z["projection"]),
        "forest edges": lambda z: z["increments"] == (1,1,0,0),
        "margins": lambda z: z["totals"] == (3,2,1),
        "all ties": lambda z: z["co-minima"] == slots,
        "branch repair": lambda z: z["repair"] == (1,()),
        "residue product": lambda z: all(any(x%p for p in z["separate"]) for x in range(1,16)),
        "exit sign": lambda z: z["ports"] == tuple(int(0<=x-1) for x in range(3)),
        "scheme count": lambda z: z["scheme"][0]**z["scheme"][1] >
            2**z["scheme"][2]*2**z["scheme"][1],
        "ordering": lambda z: all(i<j for i,j in zip(z["order"],z["order"][1:])),
    }
    replacements = [
        ("lose charge","odd charge","toggle",(0,0,0,0)),
        ("concentrate pair","pair cap","patch",[(0,0),(1,1),(2,2),(0,0)]),
        ("drop witness","prefix witnesses","prefix",(0,2,3)),
        ("miss position","projection core","projection",((0,1),)),
        ("add cycle","forest edges","increments",(1,1,1,0)),
        ("move token","margins","totals",(2,2,2)),
        ("omit tie","all ties","co-minima",slots[:-1]+((0,1),)),
        ("unrepaired","branch repair","repair",locate("01100",("00000",),False)),
        ("short product","residue product","separate",(2,3)),
        ("strict cut","exit sign","ports",(0,0,1)),
        ("too many schemes","scheme count","scheme",(4,8,8)),
        ("swap prefix","ordering","order",(1,0,2,3)),
    ]
    damage = {name:(target,{**good,key:value}) for name,target,key,value in replacements}
    return good,checks,damage


def negative_controls():
    good,checks,damage = data_checks()
    require(all(f(good) for f in checks.values()), "positive control")
    for tag,(expected,z) in damage.items():
        require([k for k,f in checks.items() if not f(z)] == [expected],tag)
    return len(damage)


def main():
    results = (graph(),sampler(),sweep(),peel(),fibers(),ties(),
               hash_checks(),pyramid(),budgets(),negative_controls())
    require(results == (233,48, ([(56,27),(8,9),(40,27)],112),
                        ([(0,384)],[(1,64)]*4),676,[1,3,13,75,11,616],
                        (62528,31656),16,(10771,10384738),12), "finite census")
    print("graph moment sweep peel fibers ties hash pyramid slack controls")
    print(results)


if __name__ == "__main__":
    main()
