#!/usr/bin/env python3
"""Deterministic finite replays and source / kernel checks for Track 112."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
from math import comb, prod
import os
from pathlib import Path
from random import Random
import re
import sys

from scan_track112 import (FILES, ROOT, SCAN, STAGE, VERIFY,
                           check, directory_check, exact_files, kernel, lean_inventory,
                           live_python, python_controls, source_controls)

FROZEN = {
    STAGE + "/SEAM_REPORT.md": "3ed9de045ba93760c76f01b66f042e9026c8a5f43a8f97c9f589f143a4845446",
    STAGE + "/probe_seam24c.py": "35966095461eb26424d6f474241faba555e4c955f8cb14ac42de45af086986b7",
}
SEALED = {
    "RhoFloor/Frontier/Track112Wires.lean": "377865e816855a9805008ad978e2d59ca91dacd166c044d732e2a7fcd7a8f187",
    "RhoFloor/Frontier/Track112Marks.lean": "6cff7cd9030228824861a1b1eaf1a18296cceeb15106747293784ccb3a972ee2",
    "RhoFloor/Frontier/Track112Diagonal.lean": "799590497372ab14c1bc42d112d4a16c5cf4b9e55af0bd27952f569a51a62b5b",
    "RhoFloor/Frontier/Track112Forcing.lean": "84a61ee472c0ffe25977adaafc39d1d87c01ad8acc859010afa512d8ec7df185",
    "RhoFloor/Frontier/Track112Prices.lean": "bd90c9d188e414306143d243d52f57d96196d2bab86d8c645c05390d1a184885",
    "RhoFloor/Frontier/Track112Interpreter.lean": "ce1c60eb792b6dbb91f19c42bf00c075e60f98d1974d5630e1440a6bdcb92b7d",
    "RhoFloor/Frontier/Track112Cuts.lean": "cd6e3d3a571f0d7ff4f044a640d10f459c0d46cc3afef227c04f80b465889ccd",
    "RhoFloor/Frontier/Track112Singleton.lean": "fe4ce8c7374dbc702700631408fcf4e2c56738c7b25e99e55e59eed404088006",
    "RhoFloor/Frontier/Track112Depth.lean": "6f07d1e0067edf3878d0fa2548baa0b69db07a7fc57e125e9d33b6aed5cadea3",
    "RhoFloor/Frontier/Track112Fibers.lean": "b9b1aa36bc92b96edadaa867f23c87217aa0267315b4b19e1c5dc518ec0881f8",
    "RhoFloor/Frontier/Track112Occupancy.lean": "67a11856bbd349aac2513ea905b86c5a53041db52ce5447c45fcbcf532255b0d",
    "RhoFloor/Frontier/Track112Folding.lean": "d9c77ad0b989f0689f286e60379a4f09aa6eee75bed82f0c44e72c2371efb32b",
    "RhoFloor/Frontier/Track112Capacity.lean": "762022677a245a2aad65b86f92e0ef808de4a1d5853c254421cc45b469007ec6",
    "RhoFloor/Frontier/Track112Counts.lean": "9c542db02dc78a24327e11fe84f15ee62a1339aef7d4a762c14f6dc3d3f9428f",
    "RhoFloor/Frontier/Track112Scale.lean": "631644ee327c5e68207dbc7fce604bfba225ee6e9484a3824452ecb08439a2f9",
    "RhoFloor/Frontier/Track112Consequences.lean": "e68fe59bd0f8c6203ac0d3d755b289e7142571df37711cfad58730843c027686",
    "RhoFloor/Frontier/Track112.lean": "678ed5f22786f57615c3421b53a875c953b24ee08fab9610bbb0e6ce7985467c",
    "sketches/frontier_tracks/track112_seam24c_mixed_2n_plus_nlogn_bare_cuts_and_total_evaluators/Audit.lean": "b18812f5ffbe9ceef9bc02cf2158a5002b3a3fc7239d0bae6776d3985cb88f52",
    "sketches/frontier_tracks/track112_seam24c_mixed_2n_plus_nlogn_bare_cuts_and_total_evaluators/scan_track112.py": "9c11d4b3e8d4445f4602d3a3c3913525045b0f30d7e5d69c5750cccd1b4f17d4",
    "sketches/frontier_tracks/track112_seam24c_mixed_2n_plus_nlogn_bare_cuts_and_total_evaluators/TRACK112_BRIEF.md": "e6a65b9e01a195ac637240d0ac7cce89700c486ba0c4c2cbe376cdefbf410742",
    "sketches/frontier_tracks/track112_seam24c_mixed_2n_plus_nlogn_bare_cuts_and_total_evaluators/TRACK112_PROOF_DRAFT.md": "cb634c008f41fd2ccce7ec2d8cca2087d4a55551f9323aadd74d93fc4cd4aaac",
    "sketches/frontier_tracks/track112_seam24c_mixed_2n_plus_nlogn_bare_cuts_and_total_evaluators/TRACK112_LEAN_STATUS.md": "4a3aa2f2fb5a59cca9b6cd032a7153e0059984b51ae4492f32adbee18c2ae5b2",
}
SELF_HASH = "5ecac632a817b070200d922358ad120604d72a4fc7f14b78e3f41b45789d1446"


def limits():
    check(__debug__ and sys.dont_write_bytecode and "error" in sys.warnoptions, "use -W error -B")
    check(os.sched_getaffinity(0) == {0} and os.environ.get("LEAN_NUM_THREADS") == "1", "CPU / threads")
    group = Path("/sys/fs/cgroup") / Path("/proc/self/cgroup").read_text().strip().split("::")[1].lstrip("/")
    for name, value in (("memory.max", 8 << 30), ("memory.swap.max", 0)):
        check((group/name).read_text().strip() == str(value), name)


def digest(key, raw):
    if key == VERIFY:
        raw, n = re.subn(rb'(?m)^SELF_HASH = "[0-9a-f]{64}"$', b'SELF_HASH = "' + b'0'*64 + b'"', raw)
        check(n == 1, "self pin")
    return sha256(raw).hexdigest()


def check_sources():
    directory_check()
    pins = SEALED | {VERIFY: SELF_HASH}
    exact_files(list(pins), FILES)
    files = {}
    for key, signature in (pins | FROZEN).items():
        path = ROOT / key
        check(not path.is_symlink(), "symlink " + key)
        data = path.read_bytes()
        check(digest(key, data) == signature and digest(key, data + b" ") != signature, "SHA-256 " + key)
        if key not in FROZEN:
            source = data.decode()
            check(len(source.splitlines()) < 1500 and source.endswith("\n"), "lines " + key)
            check("file:" + "//" not in source.lower() and "/ho" + "me/" not in source, "path " + key)
            if key.endswith(".lean"):
                files[key] = source
    components, definitions = lean_inventory(files)
    print(f"PASS CPU 0, one thread, 8 GiB, no swap, {len(FROZEN)} frozen inputs, {len(pins)} sealed additions")
    print(f"PASS {components} components, {definitions} definitions, {source_controls(files)} source mutations, "
          f"{len(pins)+len(FROZEN)} hash controls, {python_controls()} Python dead/live pairs")
    return files


def log_up(x):
    return (x-1).bit_length()


def ceil_div(x, y):
    return -(-x//y)


def power_price(n):
    a, b = 0, 1 << ceil_div((n**11).bit_length(), 10)
    while a+1 < b:
        mid = (a+b)//2
        if mid**10 >= n**11:
            b = mid
        else:
            a = mid
    assert (b-1)**10 < n**11 <= b**10
    return b


def parameters(n, s):
    a = log_up(n+s+2)
    b = (2*s+1)*a + 4*s
    d = log_up(2*b)
    return a, b, d, 1 << d


def pack(values):
    return sum(int(x) << i for i, x in enumerate(values))


def raw(d):
    size = 1 << d
    mask = (1 << size)-1
    return [0, mask] + [mask // (1 + (1 << (1 << i))) << (1 << i) for i in range(d)]


def lut(code, columns, mask):
    # Shannon expansion in reverse coordinates. The same oracle word is
    # shared by all gates of each arity.
    layer = [mask if code >> j & 1 else 0 for j in range(1 << len(columns))]
    for x in columns:
        layer = [a ^ ((a ^ b) & x) for a, b in zip(layer[::2], layer[1::2])]
    return layer[0]


def binary(code, x, y, mask):
    a = (mask if code & 1 else 0) ^ (x if (code ^ (code >> 1)) & 1 else 0)
    b = (mask if code & 4 else 0) ^ (x if (code ^ (code >> 1)) & 4 else 0)
    return a ^ (y & (a ^ b))


def mixed():
    rng = Random(11201)
    merges = compressed = interactions = 0
    for trial in range(2800):
        n = rng.randrange(5, 13)
        oracle = {a: rng.getrandbits(1 << a) for a in range(1, 6)}
        graph = {}
        # Constants -2 and -1. Attach all input paths, including repeated pins.
        for _ in range(rng.randrange(n+1)):
            args = tuple(rng.randrange(-2, n+len(graph)) for _ in range(rng.randrange(1, 6)))
            graph[n+len(graph)] = (args, len(args) == 2 and rng.randrange(2))
        roots = list(range(n)) * (1+(trial % 4 == 0))
        if graph:
            roots.append(n+len(graph)-1)
        while len(roots) > 1:
            rng.shuffle(roots)
            a = rng.randint(2, min(4, len(roots)))
            args, roots = roots[:a], roots[a:]
            if rng.randrange(5) == 0:
                args.append(rng.randrange(-2, n+len(graph)))
            index = n+len(graph)
            graph[index] = (tuple(args), len(args) == 2 and rng.randrange(2))
            roots.append(index)
        output, = roots
        demand = Counter({output: 1})
        for v in reversed(graph):
            if demand[v]:
                demand.update(graph[v][0])
        gates = [v for v in graph if demand[v]]
        truth = {v: rng.randrange(16) if ordinary else oracle[len(inputs)]
                 for v, (inputs, ordinary) in graph.items()}
        g = sum(not graph[v][1] for v in gates)
        price = sum(1 if graph[v][1] else len(graph[v][0]) for v in gates)
        excess = sum(demand[v]-1 for v in demand if v >= 0) + demand[-1]+demand[-2]
        assert excess + g + n == price + 1
        live, stops, meetings, end = {}, [], [], []
        for v in list(range(n)) + gates:
            arriving = [v] if v < n else [live[u] for u in graph[v][0] if u in live]
            if len(arriving) > 1:
                meetings.append((v, arriving))
            elif arriving:
                if v == output:
                    end += arriving
                elif demand[v] == 1:
                    live[v] = arriving[0]
                else:
                    stops.append((v, arriving[0]))
        assert sorted(end + [i for _, i in stops] + [i for _, group in meetings for i in group]) == list(range(n))
        fixed = rng.getrandbits(n)

        def evaluate(indices):
            cols = raw(len(indices))
            ones = cols[1]
            value = {i: ones*((fixed >> i) & 1) for i in range(n)}
            value.update(zip(indices, cols[2:]))
            value[-2], value[-1] = 0, ones
            for v in gates:
                value[v] = lut(truth[v], [value[u] for u in graph[v][0]], ones)
            return value, ones

        if len(meetings) >= 2:
            chosen = meetings[0][1][:2] + meetings[1][1][:1]
            word = evaluate(chosen)[0][output]
            assert len({(word >> x & 1, word >> (x+4) & 1) for x in range(4)}) <= 2
            merges += 1
        if len(stops) < 2:
            continue
        k = rng.randint(2, min(len(stops), 5))
        cut = stops[-k][0]
        selected = [i for _, i in stops[-k:]]
        value, ones = evaluate(selected)
        late = sum(demand[v]-1 for v in demand if v >= cut)
        assert late+len(stops)-k <= excess
        base = {v: value[v] for v in selected}
        pointers = {v: (v, 2) for v in selected}
        kept = named = 0
        for v in gates:
            args, ordinary = graph[v]
            active = [u for u in args if u in pointers]
            if not active:
                assert value[v] in (0, ones)
                continue
            assert demand[v] == 1 or v >= cut
            if len(active) == 1:
                source, unary = pointers[active[0]]
                images = []
                for bit in range(2):
                    address = pack((unary >> bit & 1) if u in pointers else value[u] & 1 for u in args)
                    images.append(truth[v] >> address & 1)
                pointers[v] = source, pack(images)
            else:
                kept += 1
                named += len(active)
                interactions += int(v in dict(stops[-k:]))
                rebuilt = [lut(pointers[u][1], [base[pointers[u][0]]], ones) if u in pointers
                           else ones*(value[u] & 1) for u in args]
                base[v] = lut(truth[v], rebuilt, ones)
                pointers[v] = v, 2
            source, unary = pointers[v]
            assert lut(unary, [base[source]], ones) == value[v]
        assert kept <= named-kept <= k-1+late and named <= 2*(k-1+late)
        compressed += 1
    assert min(merges, compressed, interactions) > 10
    for d, exponent in product((1, 5, 32, 1000), (20, 32, 128, 512)):
        n = 1 << exponent
        k = log_up((50 + 5*d)*n)
        h = ceil_div(d*n, exponent) + 3*k+2
        second = 30*n+8*h+(2*h+1)*(2+log_up(k+h+2))
        first = 2 + log_up(3*n+1) + 3*n + (k+1)*log_up(1+12*n*k)
        assert max(first, second)+2 < 1 << k and k*exponent+2*k+1 < n
    for bits in range(256):
        out = [x.bit_count() % 2 if x & 16 else bits >> (x % 8) & 1 for x in range(32)]
        assert all(any(out[x] != out[x ^ (1 << i)] for x in range(32)) for i in range(5))
    print(f"PASS 2800 mixed DAGs, {merges} merger tests, {compressed} contractions, {interactions} interacting stops, "
          "16 menu budgets, 256 essential muxes")


def extension():
    rng = Random(11202)
    programs = [list(range(10))] + [rng.choices(range(12), k=10) for _ in range(18)]
    frozen = next(set(ids) for n in range(13) for ids in combinations(range(12), n)
                  if max(len(set(p)-set(ids)) for p in programs) <= 4)
    possible = set()
    for p in programs:
        tables = {pack(x >> i & 1 if i not in frozen else 0 for i in p) for x in range(4096)}
        assert len(tables) == 2**len(set(p)-frozen)
        possible.update(tables)
    assert len(possible) <= 19*16
    for cells in combinations(range(16), 3):
        address = next(i for i in range(4) if all(x//4 != i for x in cells))
        for table in range(16):
            data = table << (4*address)
            assert data >> (4*address) == table and all(not (data >> j & 1) for j in cells)
    for n in range(1, 18):
        for p in (Fraction(1, 4), Fraction(2, 3)):
            weights = [comb(n, j)*p**j*(1-p)**(n-j) for j in range(n+1)]
            assert sum(w/2**j for j, w in enumerate(weights)) == (1-p/2)**n
            assert sum(j*w for j, w in enumerate(weights)) == p*n
    for _ in range(300):
        m, c = rng.randrange(1, 5), rng.randrange(1, 4)
        size = c*m
        oracle = [rng.getrandbits(1 << j) for j in range(size+1)]
        width = size+log_up((m+2)**5)+32
        flag = 1 << (width-1)
        child = {flag+(1 << j)+x: q >> x & 1 for j, q in enumerate(oracle) for x in range(1 << j)}
        bank = raw(m)
        r = log_up(m+2)
        for i in range(10):
            pins = rng.choices(range(m+2), k=rng.randint(1, size))
            length = log_up(size+1)
            desc = len(pins) + sum(p << (length+r*k) for k, p in enumerate(pins))
            for k in range(length+size*r):
                child[256*i+k] = desc >> k & 1
            read = pack(child[256*i+k] for k in range(length+size*r))
            a = read % (1 << length)
            assert a == len(pins)
            for x in range(1 << m):
                arg = pack(bank[(read >> (length+r*k)) % (1 << r)] >> x & 1 for k in range(a))
                expected = oracle[a] >> pack(bank[y] >> x & 1 for y in pins) & 1
                assert child[flag+(1 << a)+arg] == expected
    for c, power in product((1, 2, 5, 13), (32, 64, 128)):
        v = 1 << power
        for j in range(12):
            m = v//(c+1)
            u = c*m+log_up((m+2)**5)+32
            assert (2*c+2)*u <= (2*c+1)*v
            v = u
    print(f"PASS 19 one-call patterns, {len(frozen)} commitments, {len(possible)} tables, 8960 repairs, "
          "34 exact moments, 300 shared children, 144 width steps")


class Circuit:
    def __init__(self, d, q):
        self.p, self.q = 1 << (d-q), 1 << q
        self.val = raw(d)
        self.records = {}

    def add(self, op, x, y):
        idx = len(self.val)
        self.records[idx] = op, x, y
        self.val.append(binary(op, self.val[x], self.val[y], self.val[1]))
        return idx

    def width(self, out):
        spans = {}
        active = 0
        for j in range(self.p):
            todo, seen = [out], set()
            while todo:
                v = todo.pop()
                if v in seen or v not in self.records:
                    continue
                seen.add(v)
                bits = (self.val[v] >> (self.q*j)) % (1 << self.q)
                if bits in (0, (1 << self.q)-1):
                    continue
                op, x, y = self.records[v]
                todo.extend((x, y))
                if op.bit_count() % 2:
                    spans.setdefault(v, []).append(j)
                    active += 1
        cuts = [sum(js[0] < b <= js[-1] for js in spans.values()) for b in range(1, self.p)]
        assert active <= len(spans)+sum(cuts)
        return max(cuts, default=0)


def relay():
    rng = Random(11203)
    initial = 0
    for d, q in ((4, 2), (6, 3), (7, 5), (8, 4)):
        old = Circuit(d, q)
        x = old.add(8, 2, 3)
        assert old.width(old.add(6, x, 0)) == 1 and old.width(old.add(6, x, x)) == 0
        if q >= 3:
            assert old.width(old.add(6, x, 4)) == 1
        for _ in range(85):
            old = Circuit(d, q)
            out = old.add(8, 2, 3)
            for _ in range(rng.randint(5, 22)):
                out = old.add(rng.choice((6, 6, 14, 8, rng.randrange(16))), out, rng.randrange(len(old.val)))
            initial += int(old.width(out) > 0)
            nonlin = [i for i, (op, _, _) in old.records.items() if op.bit_count() % 2]
            for keep in ([], nonlin[::2]):
                new = Circuit(d, q)
                selectors = [1]
                for i in range(d+1, q+1, -1):
                    selectors = [new.add(code, u, i) for u in selectors for code in (2, 8)]
                remap = list(range(d+2))
                for v, (op, a, b) in old.records.items():
                    if v in nonlin and v not in keep:
                        masked = [new.add(8, new.add(op, remap[a], remap[b]), u) for u in selectors]
                        y = masked[0]
                        for z in masked[1:]:
                            y = new.add(6, y, z)
                    else:
                        y = new.add(op, remap[a], remap[b])
                    assert new.val[y] == old.val[v]
                    remap.append(y)
                assert new.width(remap[out]) <= len(keep)
                assert len(new.records) == len(old.records)+(3*old.p-2)*(len(nonlin)-len(keep))+2*old.p-2
    assert initial > 50
    print(f"PASS 680 charged relay simulations, {initial} original crossings, identity and cancellation")


def scale():
    rows = []
    for exp in (512, 1024, 2048):
        n = 1 << exp
        for s in (5*n, power_price(n)):
            a, b, d, M = parameters(n, s)
            blocks = M//n
            assert 4*a*s < M <= 16*d*s and (s+1)*a+6*s+2*a+8+6*n < b
            h = 1 << (48+log_up(d*d))
            k, v = h//4096, d-log_up(h)
            L = v//4
            B = 1 << (v//2)
            A = (1 << v)//B
            J = ceil_div(B, L)
            other = 2*h+d+(v+k)*h+v+3*k+1
            gates = 2*(2*(A+B)+v+J*L*2**L+k*A*(J+1))+other
            nonlinear = 2*(2*(A+B)+k*A)+other
            routed = gates+(3*blocks-2)*nonlinear+2*blocks+d
            assert routed < s and 22*(h >> 20) < k and h > 8*(1 << 40)*(v+2)
            assert (M >> 42) >= (n >> 48)
            assert (6*(1 << (exp//2))+3)*blocks+d < s
            for shift in (0, 6, 10):
                v = d-shift
                B = 1 << log_up(v**4)
                A = (1 << v)//B
                L = v-log_up(v**8)
                J = ceil_div(B, L)
                gates = 2*(A+B)+v+J*L*2**L+A*(J+1)
                wires = B*log_up(B)+J*(L+3)*2**L+A*(J+v)
                if shift:
                    assert max(gates, wires) < s
                else:
                    full = gates + (3*blocks-2)*2*B + 2*blocks+d
                    assert full*d < 2*M
                    width, weight = 64*d, d//12
                    packets = ceil_div(B, width)
                    library = sum((i-1)*comb(width, i) for i in range(1, weight+1))
                    assert library <= d*2**(10*weight+2*(d//16+1))
                    sparse = 2*(A+B)+d+packets*library+A*(packets+1)+(M//128)//weight+1
                    assert sparse < s
            bank = 1 << ((s//log_up(s)).bit_length()-1)
            assert d+2 < bank and (s-2*bank)*log_up(bank)*3 > b
            rows.append((d, 10000*routed//s, 1000*full*d//M))
    print("PASS six scales (width, routed per 10000, full per 1000)", rows)


def orders():
    rng = Random(11204)
    for d in range(6, 17):
        L = 1 << (d-6)
        assert {((code & 1), (code >> (L % L) & 1)) for code in range(2)} == {(0, 0), (1, 1)}
        assert all(i % L == i for i in range(L))
    # Arbitrary positions; independently assemble their high rows from
    # disjoint packet groups. Force one test with two low-bit aliases.
    for d in (12, 13, 16, 18):
        M, width, t = 1 << d, 64*d, d//12
        for _ in range(25):
            indices = [0, M//64] + rng.sample(range(1, M), M//64+10)
            indices = list(dict.fromkeys(indices))[:M//64]
            bits = [0, 1] + rng.choices((0, 1), k=len(indices)-2)
            default = int(2*sum(bits) > len(bits))
            buckets = {}
            B = 1 << (d//2+3)
            for i, b in zip(indices, bits):
                row, col = divmod(i, B)
                if b != default:
                    buckets.setdefault((row, col//width), []).append(col % width)
            groups = 0
            values = Counter()
            for (row, packet), support in buckets.items():
                for start in range(0, len(support), t):
                    group = support[start:start+t]
                    assert 0 < len(group) <= t
                    groups += 1
                    values[row] ^= sum(1 << (packet*width+j) for j in group)
            assert groups <= M//B*ceil_div(B, width)+M//128//t
            assert all(default ^ (values[i//B] >> (i % B) & 1) == b for i, b in zip(indices, bits))
    print("PASS 11 low-bit collisions missing 01, 100 arbitrary-order majority packet reconstructions")


def depth():
    rng = Random(11205)
    for word in range(65536):
        clauses = [0xffff ^ (0x1111 << j) for j in range(4)]
        result = 0
        for i in range(4):
            term = 15 << (4*i)
            for j in range(4):
                if not (word >> (4*i+j) & 1):
                    term &= clauses[j]
            result |= term
        assert result == word
    for hi, lo, L in ((1, 3, 3), (3, 2, 1), (4, 4, 5), (4, 5, 4)):
        A, B = 1 << hi, 1 << lo
        for _ in range(150):
            y = rng.getrandbits(A*B)
            recovered, cost = 0, A*hi + B*lo
            for offset in range(0, B, L):
                width = min(B-offset, L)
                group = {}
                for row in range(A):
                    choice = (y >> (row*B+offset)) % (1 << width)
                    group[choice] = group.get(choice, 0) ^ (((1 << B)-1) << (row*B))
                assert sum(mask.bit_count() for mask in group.values()) == A*B
                for choice, rows in group.items():
                    low = (choice << offset) * (((1 << (A*B))-1)//((1 << B)-1))
                    recovered ^= rows & low
                    cost += rows.bit_count()//B + choice.bit_count() + 3
            assert recovered == y and cost <= A*(hi+lo+ceil_div(B, L))+B*lo+ceil_div(B,L)*(L+3)*2**L
    for v in range(16, 129):
        r = max(i for i in range(v//2+1) if (v-2*i)**2 >= 16*v)
        assert 16*sum(comb(v, j) for j in range(r+1)) <= 1 << v
    for e in range(1, 25):
        assert sum(comb(16*e, j) for j in range(e+1)) <= 48**e < 2**(8*e)
    checks = 0
    for d, t in ((2, 3), (3, 3), (4, 2)):
        for x in range(1 << d):
            mistakes = 0
            for forms in product(range(1 << d), repeat=t):
                mistakes += bool(x) != any((x & f).bit_count() & 1 for f in forms)
                checks += 1
            assert mistakes == (1 << (t*(d-1)) if x else 0)
    print(f"PASS 65536 depth-three tables, 600 grouped depth-four tables, 113 tails, 24 balls, {checks} OR tuples")


def affine_solutions(mask, word):
    # Use the low bit as pivot and the high bit as augmented column.
    pivots = {}
    for i in range(16):
        if mask >> i & 1:
            z = 1 + 2*i + ((word >> i & 1) << 5)
            while z:
                pivot = z & -z
                if pivot == 32:
                    return 0
                if pivot not in pivots:
                    pivots[pivot] = z
                    break
                z ^= pivots[pivot]
    return 32 >> len(pivots)


def local_walk():
    rng = Random(11206)
    columns = [pack(((2*i+1) & a).bit_count() % 2 for i in range(16)) for a in range(32)]
    words = Counter(c ^ ((a & b)*enabled) for a, b, c in product(columns, repeat=3) for enabled in (0, 1))
    assert sum(words.values()) == 65536 and len(words) == 1152
    for a, b in product(columns, repeat=2):
        assert all(binary(code, a, b, 65535) in words for code in range(16))
    errors = [0] + [1 << i for i in range(16)]
    near = Counter(p ^ e for p, e in product(columns, errors))
    checks = 0

    def count(mask, word):
        nonlocal checks
        by_mask = sum(affine_solutions(mask, word ^ e) for e in errors)
        by_coeff = 0
        for p in columns:
            u = ((p ^ word) & mask).bit_count()
            if u <= 1:
                by_coeff += 1+(u == 0)*(16-mask.bit_count())
        assert by_mask == by_coeff == sum(v for x, v in near.items() if x & mask == word & mask)
        checks += 1
        return by_mask

    for _ in range(300):
        count(rng.randrange(65536), rng.randrange(65536))
    orders = [list(range(48))] + [rng.sample(range(48), 48) for _ in range(4)]

    def mass(z, length):
        total = 0
        for order in orders:
            counts, free = [], []
            for offset in range(0, 48, 16):
                block = order[offset:offset+16]
                mask = pack(i < length for i in block)
                free.append(1 << (16-mask.bit_count()))
                counts.append(count(mask, pack(z >> i & 1 for i in block)))
            total += prod(counts)
            total += sum(free[j]*prod(cnt for i, cnt in enumerate(counts) if i != j) for j in range(3))
        return total

    y = 0
    before = mass(y, 0)
    assert before < 1 << 48
    for i in range(48):
        low, high = mass(y, i+1), mass(y+(1 << i), i+1)
        assert low+high == before
        y += (high < low) << i
        before = min(low, high)
    assert before == 0 and checks == 1755
    for order in orders:
        assert sum(pack(y >> i & 1 for i in order[j:j+16]) in near for j in (0, 16, 32)) < 2
    print(f"PASS 65536 padded affine masks, 1152 words, {checks} multiplicity checks, hole {y:#014x}")


def degree(values):
    # Boolean Möbius inversion by bit-parallel block XOR.
    size = len(values)
    assert size & (size-1) == 0
    little = bytearray(values)
    word = int.from_bytes(little, "little")
    step = 8
    while step < size*8:
        mask = ((1 << (8*size))-1)//((1 << step)+1)
        word ^= (word & mask) << step
        step *= 2
    return max((i.bit_count() for i, x in enumerate(word.to_bytes(size, "little")) if x), default=-1)


def fold(p, width, modular):
    return p % width if modular else (p if p < width else 0)


def one_gate(a, modular):
    pool = raw(5)
    pointers = range(1 << a)
    result = []
    for op, left, right in product(range(16), pointers, pointers):
        gate = binary(op, pool[fold(left, 7, modular)], pool[fold(right, 7, modular)], pool[1])
        columns = pool+[gate]
        result.extend(columns[fold(idx, 8, modular)] for idx in pointers)
    return result


def overflow():
    cases = []
    for n in range(1, 16):
        for s in (power_price(n), 5*n):
            a, b, d, _ = parameters(n, s)
            cap = 2*(d+1) + 2*sum(prod(5*comb(d+i, 2) for i in range(t)) for t in range(1, s+1))
            assert cap <= 2**b
            if 2**a < s+d+2:
                cases.append((n, s))
    assert cases == [(1, 1), (1, 5), (2, 3), (2, 10), (5, 25), (6, 8)]
    a, b, d, _ = parameters(1, power_price(1))
    assert (a, b, d) == (2, 10, 5)
    broken = set(one_gate(a, True))
    pool = raw(5)
    all_words = {lut(op, (x, y), pool[1]) for x, y in combinations(pool[2:], 2) for op in range(16)}
    assert broken == set(pool[:4]) and pool[4] not in broken and pool[4] in all_words
    assert len(all_words) == 112
    by_index = tuple(sorted(all_words))
    assert {by_index[i % 112] for i in range(1024)} == all_words
    print("PASS N=1 modular 4/112 missing x3, exhaustive fallback 112/112, 30 capacity checks, 6 overflows")


def aggregate(d, a, s, length):
    mask = (1 << length)-1
    states = Counter({tuple(sorted(x & mask for x in raw(d))): 1})
    for _ in range(s):
        next_layer = Counter()
        for columns, count in states.items():
            bins = Counter(columns)
            bins[0] += (1 << a)-len(columns)
            for x, y, code in product(bins, bins, range(16)):
                value = binary(code, x, y, mask)
                next_layer[tuple(sorted((*columns, value)))] += count*bins[x]*bins[y]
        states = next_layer
    result = Counter()
    for columns, count in states.items():
        for v in columns:
            result[v] += count
        result[0] += ((1 << a)-len(columns))*count
    return result


def folding():
    degrees, masses = [], []
    for mod in (False, True):
        words = one_gate(4, mod)
        assert len(words) == 65536 and len(set(words)) == 112
        freq = Counter(words)
        for length in (1, 2, 4, 8):
            prefixes = [x % (1 << length) for x in words]
            if not mod:
                assert Counter(prefixes) == aggregate(5, 4, 1, length)
            e = degree([x == 0 for x in prefixes])
            assert prefixes.count(0)*2**e >= len(words)
            degrees.append(e)
        rare = min(freq, key=freq.get)
        e = degree([x == rare for x in words])
        assert 2**e*freq[rare] >= len(words) and 2**e >= len(freq)
        degrees.append(e)
        extended = set(freq) | {1 << j for j in range(32)}
        tagged = Counter()
        for x, tag in product(sorted(extended), range(64)):
            unit = (1 << tag) % (1 << 32)
            tagged[x if x & -x == unit else unit] += 1
        assert set(tagged) == extended
        for l in range(33):
            assert sum(v for x, v in tagged.items() if x % (1 << l) == 0) == len(extended)*(64-l)
        # Enumerate the first record, then count every second record from
        # the ordered columns. This comparison never uses histogram states.
        base = raw(2)
        weights = [Counter(fold(i, m, mod) for i in range(8)) for m in (4, 5, 6)]
        first = Counter(lut(op, (base[fold(i, 4, mod)], base[fold(j, 4, mod)]), 15)
                        for i, j, op in product(range(8), range(8), range(16)))
        total = Counter()
        for x, multiplicity in first.items():
            pool = base+[x]
            for left, right, code in product(range(5), range(5), range(16)):
                gate = lut(code, (pool[left], pool[right]), 15)
                weight = multiplicity*weights[1][left]*weights[1][right]
                for idx, value in enumerate(pool+[gate]):
                    total[value] += weight*weights[2][idx]
        assert sum(total.values()) == 2**23
        if not mod:
            for l in range(1, 5):
                shortened = Counter()
                for x, v in total.items():
                    shortened[x % 2**l] += v
                assert shortened == aggregate(2, 3, 2, l)
        w = weights[2]
        for x in range(4):
            expected = (1 << 19)*(2*w[1]+2*w[2]*(x & 1)+2*w[3]*(x >> 1)+w[4]+w[5])
            assert sum(count for word, count in total.items() if word >> x & 1) == expected
        masses.append(total[0])
    assert degrees == [13, 14, 15, 14, 15, 12, 12, 13, 13, 13] and masses == [3940784, 2732736]
    print("PASS folded degrees", degrees, "two-gate zero fibers", masses, "66 retag counts")


def bank_and_walk():
    degrees = []
    for n, s in ((8, 34), (16, 35), (32, 36)):
        a, _, d, _ = parameters(n, s)
        assert d+2 < 16 and 2**a >= s+d+2
        bank = [0, 1] + [0]*d
        for _ in range(32):
            bank.append(int(len(bank) != 31))
        t = s-32
        comparator = []
        for bits in range(1 << (t*4)):
            columns = bank.copy()
            last = 1
            for j in range(t):
                ptr = 16 + (bits >> (4*j) & 15)
                assert ptr < len(columns) <= 1 << a
                columns.append(columns[ptr] & columns[last])
                last = len(columns)-1
            comparator.append(1-columns[last])
        assert comparator.count(0) == 15**t
        degrees.append(degree(comparator))
    assert degrees == [8, 12, 16]
    rng = Random(11207)
    checked = 0
    final = []
    for _ in range(120):
        values = list(range(64)) + rng.choices(range(64), k=320) + [rng.randrange(64)]*640
        rng.shuffle(values)
        size, p, length = len(values), 0, 0
        for q in rng.choice(((1, 2, 3), (2, 2, 2), (1, 1, 3, 1), (3, 2, 1))):
            options = [p+(i << length) for i in range(1 << q)]
            length += q
            cnt = Counter(x % 2**length for x in values)
            assert sum(cnt[x] for x in options) == size
            estimates = {x: rng.randint(cnt[x], cnt[x]*(0, 5, 6, 8)[q]//4) for x in options}
            assert all(cnt[x]**100 * 2**(49*q) >= e**100 for x, e in estimates.items())
            p = min(options, key=estimates.get)
            size = cnt[p]
            assert size and size**100 * 2**(51*length) <= 1024**100
            estimate = estimates[p]
            assert estimate**100 * 2**(51*length-49*q) <= 1024**100
            assert 100*degree([i < estimate for i in range(1024)]) >= 51*length-49*q
            checked += 1
        final.append(degree([x == p for x in values]))
    print(f"PASS legal bank degrees {degrees}, 120 walks, {checked} boundaries, final degrees {min(final)}..{max(final)}")


def switched():
    rng = Random(11208)
    h, L, n, m, r = 16, 8, 4, 2, 5
    counts = Counter()
    for core in range(2**L):
        code = core % 2**n
        witness = core >> n & (2**m-1)
        counts[rng.randrange(2**r)] += 1
        tag = 1+2*code if code >> witness & 1 else 0
        counts[tag] += 2**h-1
    unit = (2**h-1)*2**(L-n-m)
    threshold = 2**(L+ceil_div(r, 2))
    assert sum(counts.values()) == 2**(L+h)
    for code in range(16):
        value = counts[1+2*code]
        z, remainder = divmod(value, unit)
        assert z == code.bit_count() and remainder <= 2**L
        if z:
            assert value**100 > threshold**100 * 2**(49*r)
        else:
            assert value**100 * 2**(49*r) < threshold**100
    collisions = distinct = 0
    for sat in product((0, 1), repeat=4):
        for outputs in product(range(4), repeat=3):
            if any((target < 2) != bool(sat[0] or sat[i+1]) for i, target in enumerate(outputs)):
                continue
            if len(set(outputs)) == 3:
                assert not sat[0]
                distinct += 1
            else:
                drop = next(i+1 for i in range(3) if outputs[i] in outputs[:i])
                assert any(sat) == any(sat[:drop]+sat[drop+1:])
                collisions += 1
    assert min(collisions, distinct) > 0
    print(f"PASS 16 switched verifiers, sparse pruning {collisions} collisions and {distinct} distinct reductions")


def projection_replay():
    # Solve on the ambient space, allowing every hidden bit to occur in
    # every operand. Project last, also testing non-surjective backgrounds.
    rng = Random(11209)
    for _ in range(512):
        dim, visible, t = rng.randrange(4, 10), rng.randrange(1, 6), rng.randrange(1, 4)
        mask = 1 << dim
        coordinates = rng.choices(range(mask), k=visible)
        left, right, out = [rng.choices(range(mask), k=t) for _ in range(3)]
        background, solutions, fixed = set(), set(), set()
        for x in range(mask):
            key = pack((x & f).bit_count() % 2 for f in coordinates)
            background.add(key)
            a, b, z = [pack((x & f).bit_count() % 2 for f in forms) for forms in (left, right, out)]
            if z == (a & b):
                solutions.add(key)
            if a == z == 0:
                fixed.add(key)
        assert fixed <= solutions and len(fixed)*4**t >= len(background)
    # A 2-bit decoder has image zero and all units in three positions.
    joint = {0, 1, 2, 4}
    assert {x ^ y for x in joint for y in (0, 7)} == set(range(8))
    assert len(joint)*2 == 8
    # Four-cycle edge labels. Every three edge values are uniform. The
    # only nonzero dependency has support on both sides of every vertex.
    words = [pack(((label >> i) ^ (label >> j)) & 1 for i, j in ((0, 2), (0, 3), (1, 2), (1, 3)))
             for label in range(16)]
    assert len(set(words)) == 8
    for locs in combinations(range(4), 3):
        frequencies = Counter(pack(word >> i & 1 for i in locs) for word in words)
        assert len(frequencies) == 8 and set(frequencies.values()) == {2}
    print("PASS 512 cyclic affine projections and four uniform three-coordinate projections")


def dfs_replay():
    rng = Random(11210)
    for trial in range(256):
        d = 4
        values = raw(d)
        graph = {}
        for _ in range(1+trial % 40):
            p, q = rng.choices(range(len(values)), k=2)
            op = rng.randrange(16)
            graph[len(values)] = op, p, q
            values.append(binary(op, values[p], values[q], values[1]))
        discovered, tokens = {}, []

        def visit(i):
            if i in graph and i not in discovered:
                discovered[i] = len(discovered)
                op, p, q = graph[i]
                tokens.append((True, op))
                visit(p)
                visit(q)
            else:
                tokens.append((False, d+2+discovered[i] if i in graph else i))

        visit(len(values)-1)
        t = len(discovered)
        assert len(tokens) == 2*t+1 and sum(b for b, _ in tokens[1:]) == t-1
        stream, bank = iter(tokens), raw(d)

        def decode():
            flag, field = next(stream)
            if not flag:
                return bank[field]
            slot = len(bank)
            bank.append(None)
            x, y = decode(), decode()
            bank[slot] = lut(field, (x, y), bank[1])
            return bank[slot]

        assert decode() == values[-1] and next(stream, None) is None
    print("PASS 256 pruned DFS serializations with discovery-order replay")


def main():
    limits()
    files = check_sources()
    mixed()
    extension()
    relay()
    scale()
    orders()
    depth()
    local_walk()
    overflow()
    folding()
    bank_and_walk()
    switched()
    projection_replay()
    dfs_replay()
    kernel(files)
    print(f"PASS {live_python(SEEN)} executed Python function bodies")


if __name__ == "__main__":
    SEEN = set()
    SOURCES = {str(ROOT/key) for key in (VERIFY, SCAN)}
    sys.setprofile(lambda frame, event, arg:
                   SEEN.add((frame.f_code.co_filename, frame.f_code.co_firstlineno, frame.f_code.co_name))
                   if event == "call" and frame.f_code.co_filename in SOURCES else None)
    try:
        main()
    finally:
        sys.setprofile(None)
