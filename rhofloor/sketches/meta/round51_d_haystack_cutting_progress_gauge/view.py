"""Static evidence board. Interactions enhance ordinary links and native details."""
from html import escape as h

from briefing import STEPS, by_seam, featured, pivot, stops, targets
from docket import ACTIVE, CONSTANT, GOALS, LANES, QUESTIONS, TABLES
from stack_view import render_stacks
from frontier import CAMPAIGN, HERE, TOOLING, campaign_seams, parse_bound

STYLE = (HERE / "board.css").read_text(encoding="utf-8")
SCRIPT = (HERE / "board.js").read_text(encoding="utf-8")


def grid(board):
    def bits(row):
        return "".join(str((row >> j) & 1) for j in range(3))
    cells = []
    for a in range(8):
        for b in range(8):
            t = tuple(x + y for x, y in zip(bits(a), bits(b)))
            hit = t in board.cover["ip"]
            trivial = t in CONSTANT and hit
            tip = f"Rows {bits(a)} / {bits(b)} · " + ("constant" if trivial else "covered" if hit else "open")
            cells.append(f'<i class="{"hit" if hit else "hole"}" title="{tip}">{"×" if trivial else "✓" if hit else "·"}</i>')
    return "".join(cells)


def entry(f, d):
    title = GOALS[f.key].title if f.key in GOALS else QUESTIONS[f.key]
    return f"""<article><div class="row"><span class="tag label {d.tag}">{h(d.describe())}</span>
    <code>{h(f.ref)} · {h(f.key)}</code></div><b>{h(title)}</b><p>{h(f.note)}</p></article>"""


def link(f, text):
    return f'<a href="#s{f.seam}" title="{h(f.ref)} · {h(f.note)}">{h(text)}</a>'


def scorecard(board, groups):
    recent = [(f, d) for f, d in board.changes if f.round > TOOLING]
    walls = {f.key for f, d in recent if d.tag == "RETIRE"}
    models = {f.key for f, d in recent if d.tag == "MODEL" and board.complete(f.key)}
    end = board.changes[-1][0].round
    scores = (
        (len(campaign_seams(groups)), "audited seams", f"Rounds {CAMPAIGN}–{end}"),
        (len(board.changes), "anchored claims", f"{len(groups)} reports incl. prior checks"),
        (len(walls), "retired walls", f"Since round {TOOLING}"),
        (len(models), "covered models", f"Since round {TOOLING}"),
    )
    return "".join(f'<div><strong>{n}</strong> {label}<small>{scope}</small></div>'
                   for n, label, scope in scores)


def card(board, lane):
    facts = [f for f, _ in board.changes if f.seam.endswith(lane)]
    if not facts:
        return ""
    tracks = {}
    latest = facts[-1]
    marked = set()
    for f in facts:
        step = f.key, f.result
        if step in STEPS and step not in marked:
            track, value = STEPS[step]
            tracks.setdefault(track, []).append(link(f, value))
            marked.add(step)
    if not any(f.seam == latest.seam and (f.key, f.result) in STEPS for f in facts):
        tracks["Latest evidence"] = [link(latest, latest.anchor)]
    steps = "".join(f'<div><dt>{h(name)}</dt><dd>{" → ".join(items)}</dd></div>'
                    for name, items in tracks.items())
    key = next((k for k, _, status in targets(board, lane) if status == "OPEN"),
               next(iter(LANES[lane].targets)))
    count = len(stops(board, lane))
    return f"""<article class="lane {lane}" id="lane-{lane}">
<header><span class="badge">{lane}</span><h3>{h(LANES[lane].name)}</h3>{link(latest, latest.seam)}</header>
<dl>{steps}</dl>
<div class="pivot"><b>Next · {key}</b><p>{h(pivot(board, key))}</p></div>
<footer><code>briefing {lane}</code><a href="#walls-{lane}">{count} stops ↓</a></footer>
</article>"""


def archive(groups):
    rounds = {}
    for rows in groups.values():
        number = rows[0][0].round
        if number > TOOLING:
            rounds.setdefault(number, []).append(rows)
    items = []
    for number, reports in reversed(rounds.items()):
        previews = []
        for rows in reports:
            f = featured(rows)
            previews.append(f'<li>{link(f, f.seam)}<p>{h(f.note)}</p></li>')
        count = sum(map(len, reports))
        items.append(f'<details id="round-{number}"{"" if items else " open"}>'
                     f'<summary>Round {number}<small>{len(reports)} seams · {count} claims</small></summary>'
                     f'<ul>{"".join(previews)}</ul></details>')
    return "".join(items)


def graveyard(board):
    groups, filters = [], []
    for lane, spec in LANES.items():
        walls = stops(board, lane)
        if not walls:
            continue
        filters.append(f'<button type="button" data-lane="{lane}" aria-pressed="false">{lane}</button>')
        rows = []
        for f in walls:
            goal = GOALS[f.key]
            rows.append(f'<li><div class="row"><code>STOP {f.key}</code>{link(f, f.ref)}</div>'
                        f'<p>{h(goal.title)}</p><small>{h(goal.next)}</small></li>')
        groups.append(f'<details id="walls-{lane}" class="{lane}">'
                      f'<summary>{lane} · {h(spec.name)}<small>{len(walls)} stops</small></summary>'
                      f'<ul>{"".join(rows)}</ul></details>')
    return f"""<div class="filters" role="group" aria-label="Filter retired walls by lane" hidden>
<button type="button" data-lane="all" aria-pressed="true">All</button>{"".join(filters)}</div>
{"".join(groups)}"""


def inspector(groups, refs):
    choices, index = [], []
    for seam in reversed(groups):
        rows = groups[seam]
        choices.append(f'<option{"" if choices else " selected"}>{seam}</option>')
        entries = "".join(entry(f, d) for f, d in rows)
        index.append(f'<details id="s{seam}"{"" if index else " open"}>'
                     f'<summary>{seam} · {h(refs[seam].split(":")[0])}<small>{len(rows)} claims</small></summary>'
                     f'{entries}<code class="locator">git show {h(refs[seam])}</code></details>')
    return f"""<div class="row"><h2>Inspect a claim</h2>
<select hidden aria-label="Seam">{"".join(choices)}</select></div>
<p class="sub">Each claim links a scoped result to its Git object and report lines. 41M and 42I are prior checks.</p>
{"".join(index)}"""


def baselines(board):
    prices, trail = [], []
    for f, d in board.changes:
        # The original series measures a specific resource and scale. New
        # results beyond that scale still appear in the inspector.
        if f.key == "lines" and f.result not in GOALS["lines"].cases:
            a, b = parse_bound(f.result)
            if a == 2 and -3 <= b <= 0:
                prices.append(f'<div>{link(f, f.seam)}<span><i style="width:{float(-b/3)*100:.3f}%"></i></span>{-b}</div>')
        if f.key == "ip" and f.result in ("chain.cqw", "chain.geometry", "equality"):
            caption = {"42I": "Covered under CQW.",
                       "48I": "Same scope. Constant-error rank changes separately.",
                       "49I": "Equality-type terms and smaller errors on the 18.",
                       "50I": "Same 46 without CQW. Tensor geometry remains."}.get(f.seam, f.note)
            trail.append(f'<div class="event">{link(f, f.seam)}<div><b class="tag {d.tag}">{d.tag}</b> {h(caption)}</div></div>')
    n = len(TABLES & board.cover["ip"])
    return f"""<div class="split">
<section class="panel">
<div class="row"><h2>IP₅ · depth 3</h2><b>{n} covered · {len(TABLES)-n} open</b></div>
<p class="sub">2<sup>Ω(√N)</sup> distinct inner ANDs at uniform error ≤ 1/100, arbitrary bottom tests.</p>
<div class="ip"><div class="grid" role="img" aria-label="{n} checked tables, {len(TABLES)-n} open">{grid(board)}</div>
<div>{''.join(trail)}</div></div>
<p class="sub">Row masks 0–7 on each axis. Both constants (×) are vacuous. Dashed cells contain both switch directions.</p>
</section>
<section class="panel">
<div class="row"><h2>Res(MOD₆) · DAG lines</h2><b>n² / logᵇ n</b></div>
<p class="sub">Smaller b improves the guarantee. Crossing ω(n²) at this power requires b &lt; 0.</p>
<div class="price">{''.join(prices)}</div>
<p><a href="#s50S">50S</a> reduced the log loss and retired independent-key decoys. Dependent scores remain possible.</p>
<p><a href="#s50N">50N</a> covered width-two stored-context SP. Semantic R(CP) stays open. At t = x ∧ y, every pair in 110 is possible but the triple fails.</p>
<p><a href="#s44R">44R</a> · Feasible scalar NP, F−2 NOTs, superpolynomial at all large lengths ⇒ at powers of two ⇒ NP ⊄ P/poly ⇒ P ≠ NP. Density one can miss all powers of two.</p>
</section></div>"""


def render(board, refs):
    groups = by_seam(board)
    end = board.changes[-1][0].round
    stacks, earlier, illustrated = render_stacks(board, refs)
    newer = f" · Ledger through round {end}" if end > illustrated else ""
    total = sum(d.tag == "RETIRE" for _, d in board.changes)
    return f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>P ≠ NP · Progress stacks · Round {end} frontier</title><style>{STYLE}</style></head>
<body><main id="top">
<header class="mast">
<div><h1><em>P ≠ NP</em> Progress stacks</h1>
<p>Five active approaches and one banked foundation · Audited research drafts through round {illustrated}{newer}</p></div>
<div class="actions"><span id="instructions">Select a block to read its story</span>
<a href="#technical-ledger">Audit ledger ↓</a></div>
</header>
{stacks}
<details id="technical-ledger">
<summary>Under the hood · Verified audit ledger, {total} retired walls &amp; seam inspector</summary>
<nav><a href="#archive">Archive</a><a href="#walls">Retired walls</a>
<a href="#inspect">Inspect a claim</a><a href="#baselines">Baselines</a></nav>
<div class="scores">{scorecard(board, groups)}</div>
<section aria-labelledby="active">
<div class="row"><h2 id="active">Active lanes</h2><small>Scoped results only · P ≠ NP and NP ≠ coNP remain open</small></div>
<div class="lanes">{"".join(card(board, lane) for lane in ACTIVE)}</div>
<p class="sub">Select a milestone for its assumptions and source. Arrows trace research steps across scopes. Run <code>tools/gauge briefing all</code> for all pivots and transfer gaps.</p>
</section>
<div class="split">
<section id="archive" class="panel"><h2>Round archive</h2>
<p class="sub">One result per seam. Choose its ID for the full record.</p>{archive(groups)}</section>
<section id="walls" class="panel"><div class="row"><h2>Retired walls</h2><b class="stop">STOP · {total} total</b></div>
<p class="sub">Includes earlier rounds. An exclusion applies to the stated method only.</p>{graveyard(board)}</section>
</div>
<section id="inspect" class="panel">{inspector(groups, refs)}</section>
{earlier}
<div id="baselines">{baselines(board)}</div>
<footer class="sub"><a href="#top">Back to top ↑</a> · MODEL changes a specified regime. INPUT changes a proof dependency. RETIRE rules out a route.
PRICE, SCOPE and REPEAT leave the chosen question unchanged. HARD flags an implication, IF a conditional warning. BASE initializes a comparison.</footer>
</details>
</main><script>{SCRIPT}</script></body></html>
"""
