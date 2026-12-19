"""Exact adapter and obstruction checks, plus a live graph smoke test."""
import io
import re
from contextlib import redirect_stdout
from fractions import Fraction
from itertools import combinations, permutations, product

import join


def pack(pairs, coefficients):
    """Weights on the pair products, then the terms with native (mod 2, mod 3) weights."""
    def centered(u, v):
        return (3*u + 4*v + 3) % 6 - 3

    return (6,) * pairs + tuple(-5 * centered(u, v) for u, v in coefficients)


def error_bit(score, bias, table):
    """Table bits are in row-major order, two binary rows by three ternary columns."""
    u, v = bias
    index = 3 * ((score + u) % 2) + (score + v) % 3
    return ((table >> index) & 1) ^ int(score % 5 == 0)


def verify_adapter():
    # One representative per joint residue, not independent-circuit assumptions.
    native = list(product(range(2), range(3)))
    cases = 0
    for w, (u, v), (a, b) in product(range(5), native, native):
        weights = pack(w, [(u, v)])
        score = sum(weights)
        if sum(map(abs, weights)) > 6*w + 15:
            raise ValueError("mass overflow")
        row, col = (u+a) % 2, (v+b) % 3
        for t in range(64):
            direct = bool(t & (1 << (3*row + col))) != (w == 0)
            if error_bit(score, (a, b), t) != direct:
                raise ValueError("packed count mismatch")
            cases += 1
    return cases


def one_hot(edges):
    """Fair mass numerator and denominator of a test certain on every legal flow."""
    accepted = sum(sum(x) % 6 == 1 for x in product((0, 1), repeat=5))
    return accepted ** edges, 32 ** edges


def network(h, radius):
    """Reversed Beneš from one output. Each exposed bit doubles the reachable layer."""
    if h < 1 or radius < 0:
        raise ValueError("invalid network parameters")
    n = 1 << h
    ball = sum(1 << min(step, h) for step in range(min(2*h-1, radius) + 1))
    # DFS uses at most one saved predecessor per recursion level plus leaf and placement.
    return n, 2*h + 1, ball


def potential(family):
    """56N. A star supplies neither forced bit, even if a completion could."""
    count = 0
    for mask in range(4):
        positions = [i for i in range(2) if mask >> i & 1]
        traces = {tuple(row[i] for i in positions) for row in family
                  if all(row[i] != "*" for i in positions)}
        count += len(traces) == 2 ** len(positions)
    return count


def verify_halving():
    rows = list(product("01*", repeat=2))
    checked = 0
    for size in range(len(rows) + 1):
        for family in combinations(rows, size):
            phi = potential(family)
            if all("*" not in row for row in family) and phi < size:
                raise ValueError("total Sauer bound failed")
            for i in range(2):
                sides = [potential([row for row in family if row[i] == bit]) for bit in "01"]
                if sum(sides) > phi:
                    raise ValueError("forced split increased potential")
                checked += 1
    # Total trace cardinality cannot simply be applied to partial columns.
    if potential(rows) >= len(rows):
        raise ValueError("partial negative control failed")
    return checked


def verify_cycle():
    # 56N L134. Demand (i,i), forbid row i+1 at column i. No two mutual failures.
    vertices = range(3)
    failed = {(i, (i + 1) % 3) for i in vertices}
    if failed & {(j, i) for i, j in failed}:
        raise ValueError("mutual conflict in cycle")
    covered = [{i for i, j in failed if order.index(i) < order.index(j)}
               for order in permutations(vertices)]
    if any(len(s) == 3 for s in covered) or not any(len(a | b) == 3 for a, b in combinations(covered, 2)):
        raise ValueError("cycle requires exactly two orders")
    return len(covered)


def edge_kernel(b, z):
    """56F endpoint kernel. The recurrence also exposes out-of-domain growth."""
    if b < 1:
        raise ValueError("positive degree required")
    if z == 1:
        return Fraction(1)
    y = 2 * z - 1
    a, c = 1, y
    for _ in range(1, b):
        a, c = c, 2 * y * c - a
    return Fraction(1 - c, 2 * b * b * (1 - z))


def verify_kernel():
    checked = 0
    for b, i in product(range(1, 13), range(-64, 65)):
        x = Fraction(i, 64)
        value = edge_kernel(b, 1 - x*x)
        if not (0 <= value <= 1 and b*b*x*x*value <= 1):
            raise ValueError("endpoint kernel inequality")
        checked += 1
    if abs(edge_kernel(3, 1 - 2**2)) <= 1:
        raise ValueError("missing outlier witness")
    return checked


def audit_mentions():
    """Count reports, not lines. These ten citations were classified by reading the passages."""
    uses = {"52F": 85, "52N": 251, "52S": 19, "52W": 303, "53F": 674,
            "53W": 17, "54F": 693, "54W": 300, "55F": 720, "56F": 977}
    hits = {}
    for r, lane in product(range(52, 57), "FNSWX"):
        name = f"{r}{lane}"
        hits[name] = [i for i, line in enumerate(join.report(name)[2], 1)
                      if re.search(r"\bjoin\b", line)]
    false_hits = {name for name, lines in hits.items() if lines and name not in uses}
    if false_hits != {"53S", "54N", "54S", "55N"} or any(i not in hits[s] for s, i in uses.items()):
        raise ValueError("recheck adoption passages against pins")
    return len(hits), len(uses) + len(false_hits), len(uses)


def audit_transfers(notes):
    """Check all earlier cross-letter report citations in the three audited rounds."""
    rounds = (58, 59, 60)
    cited = {(donor, name) for donor, name, _ in join.citations(rounds, pinned=True)}
    recorded = {(n.donor.seam, n.request.seam) for n in notes
                if n.tag != "TRY" and join.number(n.request.seam) in rounds
                and n.donor.seam[-1] != n.request.seam[-1]}
    if cited != recorded:
        raise ValueError(f"review cross-letter citations: {sorted(cited ^ recorded)}")
    return len(cited)


def verify_graph():
    def capture(*args):
        output = io.StringIO()
        with redirect_stdout(output):
            join.main(args)
        return output.getvalue()

    types, cards = join.catalog()
    audit_transfers(list(join.receipts(types, cards, join.rows("receipts.txt"))))
    anchors = sum(len(c.evidence.split(",")) for c in cards.values())
    if f"{len(cards)} cards verified" not in capture("demo"):
        raise ValueError("incomplete demo")
    coverage = capture("coverage")
    if join.missing(cards) or "0 missing seams" not in coverage or "STALE" in coverage:
        raise ValueError("ledger gaps")
    for r in (*range(52, 57), 58, 59, 60):
        if not any(line.startswith(f"R{r} ") and "5/5" in line for line in coverage.splitlines()):
            raise ValueError(f"missing R{r} coverage")
    widths = []
    for lane in "FNSWX":
        for command in ("bridges", "intel"):
            panel = capture(command, lane)
            widths.append(len(panel.encode()))
            tags = {line.split()[0] for line in panel.splitlines() if line}
            if widths[-1] > join.BRIDGE_BYTES or not {"TRY", "STOP"} <= tags or not tags & {"USED", "PORT"}:
                raise ValueError(f"missing or oversize {command} {lane}")
        if "→" not in capture("match", "56" + lane):
            raise ValueError(f"missing neighbor for 56{lane}")
    if "56X" not in join.warning({k: c for k, c in cards.items() if c.seam != "56X"}):
        raise ValueError("silent coverage gap")
    return len(cards), anchors, max(widths)


if __name__ == "__main__":
    print(f"CRT  {verify_adapter()} exact comparisons, all 64 tables, all biases")
    num, den = one_hot(4)
    print(f"Flow  one-hot mass {num}/{den} on fair bits, 1 on admissible labels")
    b, price, ball = network(18, (1 << 18) // 4096)
    print(f"Beneš  b={b}, DFS price <= {price}, radius b/4096 ball={ball}=19b-1")
    print(f"VC  {verify_halving()} forced splits, {verify_cycle()} cyclic orders")
    print(f"Kernel  {verify_kernel()} exact grid checks plus an outlier")
    reports, hits, uses = audit_mentions()
    print(f"Audit  {hits}/{reports} word hits, {uses}/{reports} explicit tool mentions")
    count, anchors, width = verify_graph()
    print(f"Graph  {count} cards, {anchors} pinned anchors, all eligible ledger seams covered, max panel {width} bytes")
