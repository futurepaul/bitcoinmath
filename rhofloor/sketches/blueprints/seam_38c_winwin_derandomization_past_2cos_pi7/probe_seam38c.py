if not __debug__:
    raise RuntimeError("This probe requires assertions. Run without -O.")

# Rational parameter certificates and small combinatorial audits for Seam 38C.
from fractions import Fraction as F
from itertools import combinations, product

C = F("1.80194")
P, D, R, TAU = map(F, (".554956", "1.246958", ".554983", ".554991"))
L = F(".554957")
LAM, Z, ETA = F(".99993"), F("3.247"), F(1, 10**13)
H = 10**6
LOSS = F(20, H + 1)
TINY = F(1, 10**14)
RESERVE = F(1, 10**9)
ONE = F(1)
ZERO = F(0)


def fixed(x, digits=10):
    """Floor to the displayed precision, including for negatives."""
    a, b = divmod(x * 10**digits // 1, 10**digits)
    return f"{a}.{b:0{digits}d}"


def capacity():
    v = F(2)
    for _ in range(39):
        v = 1 + v / C
    a = v / C**2
    w = v
    for _ in range(35):
        w = 1 + a * w
    return v, a, w


V, A, W = capacity()


def flat(x, tail):
    for _ in range(40):
        tail = C * max(x, tail - x)
    assert tail == C * x
    return tail


def nested(x, tail, depth=35):
    if depth:
        child = nested(A * x, max(ZERO, tail - x), depth - 1)
        tail = C * max(x, child)
    return flat(x, tail)


def certified(x, retained, local, replay):
    assert retained < x
    inner = nested(A * x, replay)
    return flat(x, C * max(retained, local, inner))


def inherited():
    assert P < L and C * L < 1 and C < D + R
    assert 1 / C < A < 1 and C * A * L > F(".6920181060")
    assert D < F("1.2469595669") < W * A * L
    assert certified(L, P, F(".692"), D) == C * L
    grid_loss = F(1, 10**5)
    assert R / TAU + RESERVE < F(H, H + 1) * (1 - grid_loss)
    assert grid_loss / (H + 1) > 4 * ETA
    assert LAM * TAU < P and (LAM + LOSS) * TAU < F(".69")
    assert max(C / TAU, R / TAU + 1 / (H + 1), F(3, H + 1)) < Z
    assert 2 + F(1, H + 1) < Z
    x = F("1.00001")
    nt = certified(x, ONE + RESERVE, ONE + LOSS, D / TAU)
    assert nt == F("1.8019580194") < F("1.802")
    print("37C capacity", fixed(C * A * L), fixed(W * A * L),
          "table NT", fixed(nt))


def nw():
    holes = F(1, 2500)
    # Concatenated RS and binary code. At least 1/5 of holes differ.
    assert F(7, 8) * F(1, 4) > F(1, 5)
    # Binary entropy H_2(1/4) < 7/8, by raising to the eighth power.
    assert 4**8 < 2**7 * 3**6
    for name, k, output, limit, seed_limit in [
        ("plain-long", F(2 * 10**13), ONE, LAM, F(20008000000001)),
        ("plain-short", F("1.0001"), TINY, LAM, F("1.00051")),
        ("small-tail", F(".4452"), TINY, P / TAU, F(".4454")),
    ]:
        seed = k * (1 + holes)
        advice = k * (1 - holes / 5) + output
        assert seed < seed_limit and output < k * ETA
        assert output / k < holes / (16 * 8 * 2)
        assert advice < k * limit
        if name.startswith("plain"):
            assert ONE < k * limit
            assert seed + output < k * Z
            if name == "plain-long":
                assert seed == 20008000000000 and Z * k == 64940000000000
                assert seed + output + k * Z == 84948000000001
            else:
                assert seed == F("1.00050004") and Z * k == F("3.2473247")
                assert seed + output + k * Z < F("4.248")
        else:
            assert F(".445") < k * limit
            assert seed == F(".44537808") and Z * k == F("1.4455644")
            # Extra slack even if the verifier is clocked a little high.
            scale = k / TAU
            replay = 1 + F(".00001")
            assert replay < D * scale
            assert F(".55") + k * LOSS < F(".692") * scale
            y = nested(A * L * scale, max(D * scale, replay))
            # Multiple predicted bits each need their own signed test.
            # Shrink that test's list scale by 1/10000, leaving headroom.
            small = A * L * scale * F(".9999")
            assert nested(small, replay) + k * LOSS + RESERVE < y
            assert A**35 * small > 10**6 * F(1, 10**14)
            x = F(".4454")
            assert max(advice, k, seed) + RESERVE < x
            nt = certified(x, seed + RESERVE, F(".55") + RESERVE,
                           max(replay, D * scale))
            assert nt == F(".802584076") < F(".8026")
            assert F(".8026") * C == F("1.446237044") < F("1.4463")
            assert seed + Z * k + output < F("1.891")
            assert max(k * Z, seed + replay) < F("1.446")
        print(name, "seed", fixed(seed), "per bit", fixed(Z * k),
              "stream all bits", fixed(seed + output + k * Z))


# label, hard length, coin length, block length, entropy loss, RS split,
# rounded seed, rounded print time, rounded nondeterministic time
ROWS = (
    ("circuit-only", "4.62", "1", "1.00072", ".00035", ".00036",
     "4.621", "15.002", "8.326"),
    ("old-guard", "2.91", "1", "1.00044", ".00020", ".00021",
     "2.911", "9.449", "5.244"),
    ("upper", "1.6046", "1", "1.00026", ".00012", ".00013",
     "1.605", "5.211", "2.892"),
    ("medium", "1.2473", ".5548", ".55500", ".00009", ".00010",
     "1.2475", "4.050", "2.248"),
    ("both", "2.25", "1", "1.00036", ".00016", ".00017",
     "2.251", "7.306", "4.055"),
)


def sampler_rows():
    # Independently transcribed from the printed table in section 4.3.
    ledger = {
        "circuit-only": ("4.62036", "2.00180", "15.00114", None),
        "old-guard": ("2.91021", "2.00109", "9.44877", None),
        "upper": ("1.60473", "2.00065", "5.2101362", "2.60499"),
        "medium": ("1.24740", "1.55510", "4.0499831", "2.24740"),
        "both": ("2.25017", "2.80247", "7.30575", "4.05211"),
    }
    for label, *values in ROWS:
        k, beta, b, gap, rho, seed_cap, print_cap, nt_cap = map(F, values)
        entropy = b - gap
        assert b > rho > gap > 0 and b > beta > 0
        assert b - rho < entropy and entropy - rho > beta
        assert entropy > b / 2 and rho * 2 < entropy
        assert k > b and k > 1
        # Cost of one sample is max(block length, verifier clock).
        # "both" runs SAT on each generated output of a nondeterministic test.
        cost = max(b, C if label == "both" else ONE)
        local = b + rho + cost
        assert local >= 2 * b  # even schoolbook hash evaluation fits
        prefix = k - b + local
        retained = max(ONE, b, k - gap)
        seed = k + rho
        printed_seed, printed_local, printed_time, printed_prefix = ledger[label]
        assert (seed, local, k * Z) == tuple(map(F, (printed_seed, printed_local, printed_time)))
        if printed_prefix:
            assert prefix == F(printed_prefix)
        assert seed < seed_cap
        assert max(k * Z, seed + cost) < print_cap
        assert max(k * F("1.802"), seed + ONE, seed + b) < nt_cap
        if label == "circuit-only":
            assert max(retained, C * local + max(ONE, b)) < LAM * k
        else:
            scale = k / TAU
            assert retained + RESERVE < P * scale
            if label == "old-guard":
                assert C * local + k * LOSS + RESERVE < F(".69") * scale
            else:
                assert local + k * LOSS + RESERVE < F(".692") * scale
                assert prefix + RESERVE < scale
        if label == "upper":
            assert local + k * LOSS < F("2.000683") < F("2.000722") < F(".692") * scale
            assert seed + cost < F("2.606")
            assert seed + beta + b + k * Z < F("8.816")
            assert b + k * Z == F("6.2103962") < F("6.211")
        print(label, "seed", fixed(seed), "local", fixed(local),
              "prefix", fixed(prefix), "print", fixed(k * Z),
              "NT", fixed(k * F("1.802")))


def barriers():
    def poly(x):
        return x**3 - x**2 - 2 * x + 1

    assert poly(F("1.8019377358")) < 0 < poly(F("1.8019377359")) < poly(C)
    replay = 1 / (C * (C * (C - 1) - 1))
    assert C - 1 / C - replay == poly(C) / (C * (C - 1) - 1) > 0
    assert D + P < C and C * R > 1
    assert F(3, 4) * C == F("1.351455") > 1 and 2 * C > 1
    assert C - 1 / C - replay > F(".0000210474")
    assert C * (1 - 1 / (C * (C - 1))) < F(".8026")
    assert F(1, 20) - F(2, 100) == F(".03") and F(".03") / 2 == F(".015")
    assert F(1, 3) + F(1, 16) < F(1, 2)
    assert 3**10 > 2**2 and F("1.605") < 2
    assert Z / LAM > 3 and Z * TAU / D > 1
    assert ONE / ETA == 10**13
    # Relaxed necessary inequalities for the *charged* split construction.
    for v in (ONE, C):
        lo = max(TAU * (1 + v) / (C * A * L), v * TAU / (1 - TAU))
        print("full block scale floor for test", fixed(v), fixed(lo))
        assert lo > (F("1.603978") if v == 1 else F("2.247281"))
    assert TAU / (1 - TAU) > F("1.247")
    assert TAU * 2 / F(".692") > F("1.604")
    # Baseline: inner SAT, then outer challenge and a flat sequence.
    x = F("1.446")
    assert C**2 < V * x
    assert flat(x, C**2) < F("2.606")
    print("charged literal deficit", fixed(C - 1 / C - replay))


def hybrid_audit():
    # Given a true bit and both acceptance bits, reconstruct by testing
    # a fair guess. If the test rejects, flip it. Compare signed masses.
    trials = 0
    for size in (1, 2, 3, 4):
        for states in product(tuple(product((0, 1), repeat=3)), repeat=size):
            correct = 0
            difference = 0
            for actual, zero, one in states:
                d = (zero, one)
                correct += sum((guess if d[guess] else 1 - guess) == actual
                               for guess in (0, 1))
                difference += 2 * d[actual] - zero - one
            assert correct - size == difference
            trials += 1
    return trials


def hash_audit():
    # Every nonzero input difference gives a uniform Toeplitz image.
    trials = 0
    for n in range(1, 6):
        for m in range(1, 5):
            for diff in range(1, 1 << n):
                freq = [0] * (1 << m)
                for s in range(1 << (n + m - 1)):
                    out = sum((((s >> i) & diff).bit_count() & 1) << i
                              for i in range(m))
                    freq[out] += 1
                assert freq == [1 << (n - 1)] * (1 << m)
                trials += 1
    return trials


def split_audit():
    # Two set-valued responses, one at each cut. A forged nonempty
    # relation must pass on every pair. Empty relations can fake rejection.
    cases = holes = 0
    for masks in product(range(4), repeat=2):
        sets = [[b for b in (0, 1) if m >> b & 1] for m in masks]
        for trans in product((0, 1), repeat=2):
            for goal in (0, 1):
                local = all(s == 0 for s in sets[0]) and all(t == goal for t in sets[1])
                local &= all(trans[s] == t for s, t in product(*sets))
                if local and all(sets):
                    assert trans[0] == goal
                holes += int(local and trans[0] != goal)
                cases += 1
    assert holes > 0
    return cases, holes


def shifts_audit():
    # For every dense set on three bits, every four-point support
    # has a cover by two shifts: expected uncovered <= 4*(2/8)^2.
    cases = 0
    for good in combinations(range(8), 6):
        for support in combinations(range(8), 4):
            assert any(all(x ^ a in good or x ^ b in good for x in support)
                       for a, b in product(range(8), repeat=2))
            cases += 1
    return cases


def lines_audit():
    # Affine lines y = a*x+b (using x as parameter here)
    # for random a,b give pairwise independent evaluations at distinct x.
    count = 0
    for q in (3, 5, 7, 11):
        for x, y in combinations(range(q), 2):
            points = {((a*x + b) % q, (a*y + b) % q)
                      for a, b in product(range(q), repeat=2)}
            assert len(points) == q**2
            count += 1
    return count


def main():
    inherited()
    nw()
    sampler_rows()
    barriers()
    print("hybrid cases", hybrid_audit(), "Toeplitz differences", hash_audit())
    print("split cases and false positives without existence", split_audit())
    print("shift covers", shifts_audit(), "line pairs", lines_audit())
    print("PASS: exact arithmetic and finite audits only")


if __name__ == "__main__":
    main()
