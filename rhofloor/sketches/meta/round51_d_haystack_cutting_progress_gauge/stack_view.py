"""Static, linkable towers. The SVG connectors are an optional enhancement."""
from dataclasses import dataclass
from html import escape as h
import json

from stacks import (EARLY, METHODS, OUTSIDE, PEG, SIDE, TOP, TOWERS,
                    bridges, early_refs, evidence_rows, observations)

WIDTH = 200
HEIGHT = 560
GROUND = 552
FRONTIER = 423
BASE = GROUND - 96
RISE = FRONTIER - 13


@dataclass(frozen=True)
class Box:
    id: str
    kind: str
    left: int
    top: int
    width: int
    height: int
    target: str = ""

    @property
    def style(self):
        return (f"left:{100 * self.left / WIDTH:g}%;width:{100 * self.width / WIDTH:g}%;"
                f"top:{100 * self.top / HEIGHT:g}%;height:{100 * self.height / HEIGHT:g}%")


def layout(lane):
    """Stack from the ground up. Reserve the right side only at an actual slot."""
    tower = TOWERS[lane]
    slots = {gap.target: gap for gap in tower.slots}
    for row, bottom in ((tower.base, GROUND), (tower.rise, RISE)):
        for i, p in enumerate(row):
            bottom -= p.height
            gap = slots.get(p.id)
            center = 62 if gap else WIDTH // 2 + (-5, 4, -2, 6, -4)[(i + ord(lane)) % 5]
            yield Box(p.id, "peg" if p.badge == PEG else "brick",
                      center - p.width // 2, bottom, p.width, p.height)
            if gap:
                height = min(42, p.height - 2)
                yield Box(gap.id, "slot", 135, bottom + (p.height - height) // 2, 63, height, p.id)
    yield Box(tower.summit.id, "goal", 13, bottom - 50, 174, 42, tower.summit.target)
    yield Box(lane + "-ref", "reference", 3, FRONTIER + 10, 194, BASE - FRONTIER - 10)


def arrow(slot, target):
    x, y = target.left + target.width + 1, slot.top + slot.height // 2
    # Stay within the reserved gap, including when a column scales horizontally.
    return (f'<path data-points-to="{target.id}" d="M{slot.left - 1} {y - 3} '
            f'Q{x + 8} {y + 6} {x} {y} m5 -3 -5 3 4 5"/>')


def swatch(key):
    return f'<span class="swatch {key}" aria-hidden="true">{METHODS[key][0]}</span>'


def jump(key, label):
    return f'<a class="jump" href="#story-{key}" data-jump="{key}">{h(label)}</a>'


def story(key, badge, title, text, why, math, source="", methods=""):
    names = " · ".join(METHODS[k][1] for k in methods.split())
    return f"""<article id="story-{key}" class="story">
<div><div class="kicker">{h(badge)}</div><h3>{h(title)}</h3>
<small>{h(names)}</small></div>
<div><p>{h(text)}</p><p><b>Why it matters</b> {h(why)}</p>
<div class="footnote">{source} {h(math)}</div></div></article>"""


def early_archive(refs):
    items = []
    for f in EARLY:
        items.append(f'<details id="s{f.seam}"><summary>{f.seam} · {refs[f.seam].split(":")[0]}</summary>'
                     f'<p>{h(f.ref)} · {h(f.note)}</p><code class="locator">git show {h(refs[f.seam])}</code></details>')
    return ('<section class="panel" id="earlier"><h2>Earlier foundations</h2>'
            '<p class="sub">Additional report excerpts checked for the stacks, outside the replay totals.</p>'
            + "".join(items) + "</section>")


def citation(fact, locators):
    rev = locators[fact.seam].split(":")[0]
    return f'<a href="#s{fact.seam}">{fact.ref} · {rev}</a>'


def render_stacks(board, refs):
    early = early_refs()
    locators = {**early, **refs}
    rows = evidence_rows(board)
    records = {p.id: (p, f) for p, f in observations(board)}
    links = list(bridges({key: p for key, (p, _) in records.items()}))
    legend, headings, columns, stories = [], [], [], []
    for method, (_, label, name, meaning) in METHODS.items():
        legend.append(f'<a class="method" data-method="{method}" href="#story-{method}" '
                      f'aria-label="{h(name)}">{swatch(method)}{h(label)}</a>')
        stories.append(story(method, "Shared technique", name, meaning,
                             "Matching symbols show related ideas. Only links marked Used or Adapted record a transfer.",
                             "Trial links are proposed experiments."))
    for lane, tower in TOWERS.items():
        bank = ' <em>Banked</em>' if lane == "I" else ""
        headings.append(f'<div><h2 id="name-{lane}"><span>{lane}</span>{tower.name}{bank}</h2>'
                        f'<p>{h(tower.mission)}</p></div>')
        gaps = {g.id: g for g in (*tower.slots, tower.summit)}
        boxes = {b.id: b for b in layout(lane)}
        items, arrows = [], []
        for key, box in boxes.items():
            source = methods = target = marker = ""
            if box.kind == "reference":
                label, title = tower.benchmark, tower.outside
                badge, text, why, math = OUTSIDE, tower.comparison, tower.why, tower.citation
            else:
                p, f = records[box.target or key]
                source = citation(f, locators)
                if p.also:
                    source += " · " + citation(rows[p.also], locators)
                methods = p.methods
                if box.target:
                    g = gaps[key]
                    if g.wall:
                        wall = next(row for row, _ in board.changes if row.key == g.wall)
                        source = citation(wall, locators)
                    label, title, text, why, math = g.label, g.title, g.story, g.why, g.math
                    target = f' data-target="{box.target}"'
                    badge = SIDE if box.kind == "slot" else TOP
                    if box.kind == "slot":
                        arrows.append(arrow(box, boxes[box.target]))
                else:
                    label, title, text, why, math, badge = p.label, p.title, p.story, p.why, p.math, p.badge
                    if box.kind == "brick":
                        marker = swatch(methods.split()[0])
            tone = methods.split()[0] if methods else ""
            caption = h(label).replace("\n", "<br>")
            items.append(f'<a class="piece {box.kind} {tone}" id="b-{key}" href="#story-{key}" '
                         f'data-key="{key}" data-methods="{methods}"{target} style="{box.style}" '
                         f'aria-label="{h(badge)} · {h(title)}">{marker}<span>{caption}</span></a>')
            stories.append(story(key, badge, title, text, why, math, source, methods))
        columns.append(f"""<section class="tower" aria-labelledby="name-{lane}" data-stack="{lane}">
{"".join(items)}
<svg class="pointers" viewBox="0 0 {WIDTH} {HEIGHT}" preserveAspectRatio="none" aria-hidden="true">
{"".join(arrows)}<path class="ground" d="M3 553 Q85 550 198 553 M30 557 Q100 555 169 557"/></svg></section>""")
    data = json.dumps(links, ensure_ascii=False, separators=(",", ":")).replace("<", r"\u003c")
    illustrated = max(f.round for _, f in records.values())
    return f"""<section id="stacks" aria-label="Interactive progress stacks">
<div class="legend" aria-label="Highlight a shared technique"><strong>Techniques</strong>{"".join(legend)}</div>
<div class="map-scroll" tabindex="0" role="region" aria-label="Six stacks, scroll sideways on small screens">
<div class="map">
<header class="tower-heads">{"".join(headings)}</header>
<div class="drawing" style="--frontier:{100 * FRONTIER / HEIGHT:g}%">
<div id="summit" class="datum">
<span><svg viewBox="0 0 35 32" aria-hidden="true"><path d="M2 30 13 15 20 24 24 20 33 30 M13 15 13 2"/>
<path class="flag" d="M13 2 Q20 -1 26 4 L21 7 26 11 Q19 7 13 10Z"/></svg>
The summit <b>P ≠ NP</b> <i>or the stronger</i> <b>NP ≠ coNP</b> <strong>Both open</strong></span></div>
<svg class="sky" viewBox="0 0 1200 68" preserveAspectRatio="none" aria-hidden="true">
<path d="M36 38 q2 -8 11 -7 c-1 -14 23 -18 27 -5 q10 -4 13 8 q9 -2 12 5 l-65 0 M55 44h26
M1043 50 q1 -9 15 -8 c3 -18 30 -18 34 -3 q12 -5 16 6 q14 -1 17 6 l-85 0 M1078 56h17
M903 27 q5 -4 11 2 q4 -7 10 -5 M934 40 q4 -3 9 2 q3 -6 7 -5 M266 31 q6 -3 11 4 q4 -6 9 -5"/></svg>
<div id="outside-frontier" class="datum"><span>Known outside frontier <i>· best published comparisons</i></span></div>
{"".join(columns)}
<svg class="web" aria-hidden="true"></svg>
</div></div></div>
<div class="reader" id="reader">
<div class="notes" aria-live="polite">
{"".join(stories)}
<article class="story introduction">
<div><div class="kicker">Reading the stacks</div><h3>What would it take to reach the top?</h3></div>
<div><p>We can check a solution quickly. Can we always find one quickly too? Each stack rules out shortcuts in a particular setting.</p>
<p><b>The leap</b> A proof needs to rule them out in general. The dotted line marks the comparison in each report. A higher block can mean a bigger result under extra assumptions.</p></div>
</article></div>
<aside><div class="row"><b id="connection-title">Follow an idea</b><button type="button" id="clear" hidden>Clear ×</button></div>
<div id="connections">{jump("47I", "Used in Modular Proofs →")}{jump("50I", "Adapted in Witness Isolation →")}</div></aside>
</div>
<div class="guide"><span class="solid-key">Result</span><span class="peg-key">Assumption</span>
<span class="dashed-key">Missing piece</span><span>Heights show significance within a lane. The distance to a proof is unknown.</span></div>
<script type="application/json" id="bridges">{data}</script></section>""", early_archive(early), illustrated
