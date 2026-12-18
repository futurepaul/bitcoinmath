"""One-sided entailment and scoped method stops. Edges have prerequisites."""
from collections import deque
from copy import deepcopy
from itertools import combinations, product

from docket import GAPS, GOALS, MIXED, QUESTIONS

# The first field names the evidence needed for each implication.
# P ⊆ P/poly follows by unrolling a polynomial-time machine.
ARCS = (
    ("f2-all", "f2-all", "f2-power"),
    ("f2-all", "f2-all", "f2-dense"),
    ("f2-all", "f2-power", "nonuniform"),
    ("f1", "f1", "nonuniform"),
    ("f1", "nonuniform", "f1"),
    (None, "nonuniform", "clay"),
)


def path(edges, start, end):
    queue, seen = deque([(start,)]), {start}
    while queue:
        seq = queue.popleft()
        if seq[-1] == end:
            return seq
        for evidence, source, dest in ARCS:
            if source == seq[-1] and dest not in seen and (not evidence or evidence in edges):
                queue.append(seq + (dest,))
                seen.add(dest)
    return ()


def hardness(board, key):
    if key == "natural" and key in board.edges:
        return f"CONDITIONAL · {board.edges[key]} · Test all four hypotheses. No unconditional veto."
    forward = path(board.edges, key, "nonuniform")
    if forward and key != "nonuniform":
        reverse = path(board.edges, "nonuniform", key)
        chain = " → ".join((*forward[:-1], "NP ⊄ P/poly", "P ≠ NP"))
        relation = "↔ NP ⊄ P/poly only" if reverse else "one way"
        source = board.edges["f1" if key == "f1" else "f2-all"]
        return f"HARD · {source} · {chain} ({relation}). Escalate as a separation attempt."
    if key in ("clay", "nonuniform"):
        return "HARD · Direct separation target."
    if key == "f2-dense":
        return "UNKNOWN · No registered implication. Density one can omit powers of two."
    return "UNKNOWN · No registered implication. This gives no clearance."


def witnesses():
    # Same row and column laws, opposite labels. Count independent of board annotations.
    count = 0
    for t in product(("00", "01", "10", "11"), repeat=3):
        # Couple uniform rows with uniform columns on two selected positions.
        found = any(t[i][0] == t[j][1] != t[j][0] == t[i][1] for i, j in combinations(range(3), 2))
        if found != (t in MIXED):
            raise ValueError("switch mask disagrees with coupling")
        count += found
    real = {(x, y, x & y) for x, y in product(range(2), repeat=2)}
    fake = (1, 1, 0)
    pairs = sum(any((v[i], v[j]) == (fake[i], fake[j]) for v in real)
                for i, j in combinations(range(3), 2))
    if fake in real or pairs != 3:
        raise ValueError("pair witness failed")
    return {"pairs": "110 impossible for t=x∧y, all 3 pairs realized.",
            "marginals": f"{count} tables admit opposite labels with identical marginals."}


def hunt(board, key, trials):
    if key in QUESTIONS:
        if trials:
            raise ValueError("implication queries take no observations")
        return [QUESTIONS[key], hardness(board, key)]
    if key not in GOALS:
        raise ValueError("UNKNOWN · no registered scope. Supply a known ID or request review.")
    goal = GOALS[key]
    output = [f"{key} · {goal.title}", board.state(key) + " · " + board.origin.get(key, "no matching result")]
    if board.complete(key):
        tag = "STOP" if goal.mode == "method" else "BANKED"
        if key in ("pairs", "marginals"):
            output.append(witnesses()[key])
        return output + [f"{tag} · {goal.next}"]
    if goal.mode == "method":
        return output + ["UNKNOWN · No exclusion registered at this cutoff."]
    if key == "neg" and "f2-all" in board.edges:
        output.append(hardness(board, "f2-all"))
        if not trials or "all" in trials:
            return output + ["HOLD · Check feasibility and the power-of-two subsequence."]
    if not trials:
        return output + [f"OPEN · {goal.next}"]
    # A scheduler supplies consecutive failed attempts for this frozen target.
    # Compare each to admitted evidence only. No union of speculative proofs.
    for i, trial in enumerate(trials[:2], 1):
        change = deepcopy(board).step(key, trial)
        if change.tag in {"MODEL", "INPUT"}:
            return output + [f"REVIEW · try {i} · {change.describe()} · Unverified, no ledger change."]
        output.append(f"try {i} · {change.describe()}")
    action = "PIVOT" if len(trials) >= 2 else "RETEST ONCE"
    return output + [f"{action} · {goal.next}"]


def preflight(board, target, trials, via=None):
    """Check the next required lemma before crediting even a proposed target change."""
    if via and trials:
        raise ValueError("check the required lemma separately before comparing observations")
    if not via:
        return hunt(board, target, trials)
    if target not in GOALS:
        raise ValueError("UNKNOWN · name a target from the docket")
    prefix = [f"{target} via {via} · {GOALS[target].title}"]
    if via in QUESTIONS or (via in GOALS and GOALS[via].mode == "method"):
        return prefix + hunt(board, via, [])
    if via in GOALS and board.complete(via):
        if (target, via) in GAPS:
            return prefix + [f"GAP · {board.origin[via]} · {GAPS[target, via]}."]
        return prefix + [f"KNOWN · {board.origin[via]} · Verify the transfer before claiming {target}."]
    return prefix + ["UNKNOWN · Require an explicit implication or a scoped counterexample."]
