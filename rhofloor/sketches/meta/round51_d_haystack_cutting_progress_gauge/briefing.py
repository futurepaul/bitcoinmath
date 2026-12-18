"""Shared, evidence-gated summaries for the terminal and the board."""
from docket import GAPS, GOALS, LANES

# A caption is attached to an observation, never to a round number. A step
# appears only after replay sees that observation. Tracks keep units separate.
STEPS = {
    ("univ", "all"): ("All-m surplus", "k/2"),
    ("univ_gt_half", "all"): ("All-m surplus", "0.502k"),
    ("univ_3fifths", "all"): ("All-m surplus", "3k/5"),
    ("formula", "read_h"): ("B₂ selector", "read-h"),
    ("formula", "avg_inf"): ("B₂ selector", "avg. influence ≤ √N"),
    ("sp", "all"): ("Stored SP", "w2"),
    ("sp", "width3_up"): ("Stored SP", "w3 UP"),
    ("sp", "arb_width"): ("Stored SP", "any width, h cap"),
    ("rcp", "ent_union"): ("DAG R(CP)", "w2 VC cap"),
    ("w3_pair", "excluded"): ("DAG R(CP)", "w3 pair stall"),
    ("trial_d3", "excluded"): ("Trial stall · d ≥ 3", "d+3 live signs"),
    ("frege", "all"): ("Depth-3 written Frege", "5/3"),
    ("frege_replay", "all"): ("Depth-3 written Frege", "57/34"),
    ("frege_replay", "prop_quota"): ("Depth-3 written Frege", "32/19"),
    ("frege_replay", "pure_lines"): ("Pure lines · purchase cap", "(B/L)³⁄²"),
    ("lines", "sim_death"): ("Closed Res(MOD₆)", "joint drops"),
    ("lines", "pair_drop"): ("Closed Res(MOD₆)", "pair-drop"),
    ("thr", "activity"): ("Pair CAPP · powers − ε", "n⁵⁄²"),
    ("thr", "multiscale"): ("Pair CAPP · powers − ε", "n¹¹⁄⁴"),
    ("thr", "central_ltf"): ("Pair CAPP · powers − ε", "central quasipoly"),
    ("thr", "depth3_j2"): ("Depth 3", "n^2.9 J₂"),
    ("thr", "mod6_d3"): ("Depth 3", "n^2.9 mod-6"),
    ("l2_rank_d3", "excluded"): ("All balanced splits", "L² rank barrier"),
    ("iso", "shared_bank"): ("AC⁰[p] · d ≥ 3", "1/(2d+1)"),
    ("iso", "ac0p_2dm1"): ("AC⁰[p] · d ≥ 3", "1/(2d−1)"),
    ("iso", "ac0p_2dm3"): ("AC⁰[p] · d ≥ 3", "1/(2d−3)"),
    ("iso", "demorgan_43"): ("De Morgan · exponent − ε", "4/3"),
    ("iso", "demorgan_32"): ("De Morgan · exponent − ε", "3/2"),
    ("iso", "demorgan_2"): ("De Morgan · exponent − ε", "2"),
    ("iso", "wit_sec"): ("Secrecy · clauses", "t²"),
    ("iso", "subquad_sec"): ("Secrecy · clauses", "t^(1+ε)"),
}


def by_seam(board):
    groups = {}
    for fact, delta in board.changes:
        groups.setdefault(fact.seam, []).append((fact, delta))
    return groups


def featured(rows):
    """Prefer a result over a method stop in the one-line seam preview."""
    active = [f for f, d in rows if d.tag != "RETIRE"]
    return next((f for f in active if (f.key, f.result) in STEPS),
                active[0] if active else rows[0][0])


def targets(board, lane):
    seen = {f.key for f, _ in board.changes}
    for key, label in LANES[lane].targets.items():
        if key in seen:
            yield key, label, "MODEL" if board.complete(key) else "OPEN"


# Earlier replays cannot assume the evidence behind today's pivots.
EARLIER = {
    "rcp": ("branch_cnt", "excluded", "Handle ternary and quaternary exclusions at merges."),
    "sp": ("sp", "arb_width", "Extend to joint leaf certificates with more than two signs."),
    "lines": ("lines", "pair_drop", "Keep arbitrary reuse. Force volume beyond n² using dependent marks."),
    "frege_replay": ("frege_replay", "pure_lines", "Avoid paying a whole center even temporarily."),
    "formula": ("formula", "read_h", "Charge repeated outer uses with the table on input."),
    "univ": ("univ_3fifths", "all", "Price how often each observed row is read."),
    "univ_gt_half": ("univ_3fifths", "all", "Improve repeated-pair comparison beyond 0.502k."),
    "thr": ("l2_rank_d3", "excluded", "Keep both queries and arbitrary independent top weights."),
    "iso": ("iso", "demorgan_2", "Share verification work across blocks without exposing inactive witnesses."),
}


def pivot(board, key):
    if key in EARLIER:
        source, result, earlier = EARLIER[key]
        if not any(f.key == source and f.result == result for f, _ in board.changes):
            return earlier
    return GOALS[key].next


def stops(board, lane):
    return [f for f, d in reversed(board.changes)
            if d.tag == "RETIRE" and f.key in LANES[lane].walls]


def gaps(board, lane):
    for (target, via), warning in GAPS.items():
        if target in LANES[lane].targets and board.complete(via):
            yield f"GAP {target} via {via} · {warning}"


def briefing(board, lane):
    if lane == "all":
        return "\n\n".join(briefing(board, name) for name in LANES)
    spec = LANES[lane]
    lines = [f"{lane} · {spec.name}"]
    for key, label, status in targets(board, lane):
        state = board.state(key)
        detail = "" if state in ("open", "covered") else f" · {state}"
        lines.append(f"{status} {key} · {label}{detail} → {pivot(board, key)}")
    groups = by_seam(board)
    recent = [featured(groups[s]) for s in reversed(groups) if s.endswith(lane)][:3]
    for f in recent:
        track, value = STEPS.get((f.key, f.result), (f.key, f.anchor))
        lines.append(f"{f.ref} · {track} · {value}")
    for f in stops(board, lane):
        lines.append(f"STOP {f.key} · {spec.walls[f.key]} · {f.ref}")
    lines.extend(gaps(board, lane))
    if not recent:
        lines.append("No evidence at this cutoff.")
    return "\n".join(lines)
