"""Small exact tests of the proposed score adapter and the network obstruction."""
from itertools import product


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


if __name__ == "__main__":
    print(f"CRT  {verify_adapter()} exact comparisons, all 64 tables, all biases")
    num, den = one_hot(4)
    print(f"Flow  one-hot mass {num}/{den} on fair bits, 1 on admissible labels")
    b, price, ball = network(18, (1 << 18) // 4096)
    print(f"Beneš  b={b}, DFS price <= {price}, radius b/4096 ball={ball}=19b-1")
