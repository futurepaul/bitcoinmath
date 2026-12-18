"""Self-contained board. Native details still work with scripts disabled."""
from html import escape as h

from docket import CONSTANT, GOALS, QUESTIONS, TABLES
from frontier import parse_bound

STYLE = """
*{box-sizing:border-box}
body{margin:0;color:var(--foreground,CanvasText);font:14px/1.45 var(--font-sans,system-ui)}
main{max-width:960px;margin:auto;--line:var(--border,#89959866);
 --sea:var(--chart-2,#168379);--amber:var(--chart-4,#be8123);--red:var(--destructive,#cb5050)}
h2,h3,p{margin:0}h2{font-size:19px;letter-spacing:-.03em}h3{font-size:15px}
small,.sub{font-size:12px;opacity:.79}code,big,.label,.ticks,.price{font:12px/1.45 var(--font-mono,monospace)}
big{font-size:17px;font-weight:bold}code{overflow-wrap:anywhere}
section{padding:14px 0;border-bottom:1px solid var(--line)}
.head,.row,.caption{display:flex;align-items:baseline;gap:10px;flex-wrap:wrap;justify-content:space-between}
.label{letter-spacing:.025em;font-weight:bold}
.grid{display:grid;gap:3px;grid-template-columns:repeat(8,1fr);aspect-ratio:1}
.grid i{display:grid;place-items:center;font:12px monospace;border-radius:3px;
 background:color-mix(in srgb,var(--sea) 46%,transparent);font-style:normal}
.grid .hole{background:transparent;border:1px dashed var(--amber)}
.ip{display:grid;grid-template-columns:minmax(132px,26%) 1fr;gap:20px;align-items:center;margin-top:10px}
.event{display:grid;grid-template-columns:3.6em 1fr;gap:6px;padding:5px 0}
.tag{border-left:3px solid var(--sea);padding-left:7px;display:inline-block}
.PRICE,.REPEAT,.SCOPE,.BASE{border-color:var(--amber)}
.IF,.HARD{border-color:var(--red)}
.price{display:grid;grid-template-columns:repeat(5,1fr);gap:8px;margin:10px 0 7px}
.price div{display:grid;gap:3px;text-align:center}
.price i{height:8px;background:var(--amber);display:block;border-radius:2px}
.price span{background:color-mix(in srgb,var(--amber) 12%,transparent);height:8px}
.compare{display:grid;grid-template-columns:1fr 1fr;gap:16px;margin-top:8px}
.compare article{display:grid;gap:5px;align-content:start}
select{font:inherit;background:var(--card,Canvas);color:inherit;border:1px solid var(--line);border-radius:6px;padding:5px 8px}
summary{cursor:pointer;padding:5px 0}
details{margin-top:7px}article p{margin:3px 0 6px}details article{padding:9px 0;border-top:1px solid var(--line)}
details article b{display:block;margin-top:4px}footer{padding-top:10px}
@media(max-width:490px){.ip{grid-template-columns:1fr;gap:6px}.grid{width:100%;aspect-ratio:2.6}.compare{grid-template-columns:1fr;gap:10px}.grid i{font-size:10px}.price{font-size:11px;gap:4px}.label{font-size:11px}}
"""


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


def render(board, refs):
    groups = {}
    prices, trail = [], []
    for f, d in board.changes:
        groups.setdefault(f.seam, []).append(entry(f, d))
        if f.key == "lines" and f.result not in GOALS["lines"].cases:
            a, b = parse_bound(f.result)
            if a != 2 or not -3 <= b <= 0:
                raise ValueError("revisit log plot scale")
            prices.append(f'<div>{f.seam}<span><i style="width:{float(-b/3)*100:.3f}%"></i></span>{-b}</div>')
        if f.key == "ip" and f.result in ("chain.cqw", "chain.geometry", "equality"):
            caption = {"42I": "Already covered under CQW.",
                       "48I": "Same scope here. New constant-error rank result separately.",
                       "49I": "Equality-type terms and smaller errors on the 18.",
                       "50I": "Same 46 without CQW. Tensor geometry remains."}[f.seam]
            trail.append(f'<div class="event"><code>{f.seam}</code><div><b class="tag {d.tag}">{d.tag}</b> {caption}</div></div>')
    index, choices = [], []
    for s, rows in groups.items():
        choices.append(f'<option{" selected" if s == "56F" else ""}>{s}</option>')
        index.append(f'<details id="s{s}"><summary>{s} · {refs[s][:7]}</summary>{"".join(rows)}'
                     f'<code>git show {h(refs[s])}</code></details>')
    n = len(TABLES & board.cover["ip"])
    return f"""<!doctype html><html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>What changed · Rounds 44–56</title><style>{STYLE}</style>
<main>
<div class="head"><h2>What changed in rounds 44–56</h2><span class="label">60 seams · paper evidence · 40-for-40 streak · 112 straight zero-P0</span></div>
<p class="sub">Selected claims against fixed questions. No P ≠ NP separation follows.</p>
<section>
<div class="head"><h3>Round 56 · 5/5 audited breakthroughs (0 P0 · 0 P1 · 112 straight zero-P0!)</h3><big>all-m m+3k/5 · 1/(2d−3) AC⁰[p] · pure Frege (B/L)<sup>3/2</sup> · arb-width SP</big></div>
<div class="compare">
<article><h3 class="tag">56F · model covered (univ_3fifths)</h3><p>Unconditionally jumps all-m universal composition from 0.502k to <b>log T ≥ m + 3k/5 − O(√k)</b> for every m≥1 (both-signs Taylor, random-parity supremum charging, unequal singleton coloring, empirical domination; 1.33M exponent checks). Adds automatic read-h full-basis B₂ <b>Ω(N<sup>2+1/h</sup>/(h k<sup>5</sup>))</b> with <b>zero certificate assumptions</b> &amp; average-influence two-test recovery.</p></article>
<article><h3 class="tag">56X · 1/(2d−3) AC⁰[p], t<sup>1+ε</sup> secrecy, &amp; n<sup>2−ε</sup></h3><p>Disjoint-bases affine expansion + common switching lift unrestricted candidate-dependent depth-d≥3 AC⁰[p] isolation to <b>n<sup>−1/(2d−3)+o(1)</sup></b> (depth 3: 1/5→<b>1/3</b>) + n<sup>−1/3+o(1)</sup> zero conjunctions. Schur-square AG codes achieve <b>O<sub>ε</sub>(t<sup>1+ε</sup>)</b> clauses for linear-fraction full-witness secrecy; two proofs lift De Morgan isolation to <b>n<sup>2−ε</sup></b> leaves.</p></article>
<article><h3 class="tag">56S &amp; 56W · pure Frege (B/L)<sup>3/2</sup> &amp; L² rank split</h3><p>56S: bivariate matched-pair game frees all licensed pair edits and yields pure line/distinct-gate depth-3 Frege <b>Ω((B/L)<sup>3/2</sup>)</b> under the nonlocal purchase cap; closed Res(MOD₆) pair-drop sampler proves N(b<sup>7/4</sup>√L+R)=Ω(b<sup>4</sup>) (Ω(B<sup>9/4</sup>/√L)=ω(n²) with O(n) other drops; Ω(B<sup>3</sup>/L) on 55S's block). 56W: central-vote quasipoly CAPP on 54W's bank, all-split L² rank-2<sup>(1−ε)s</sup> depth-3 separation, &amp; private-order cubic P hardness.</p></article>
<article><h3 class="tag">56N · Core 7 13th straight 0/0!</h3><p>Arbitrary-width stored-context DAG SP satisfies <b>L &gt; q<sup>(a−4−β−ε)k</sup></b> under partial shattering dimension h=⌊q<sup>β</sup>⌋ (arbitrarily many signs in leaf certificates; 650,787 paths). Width-d conditional matching trees (B) generalize beyond storage 2; O(t)-vertex linear-size barrier retires raw branch/VC counting; exact width-d stall minimum is <b>d+3 live signs</b> (6 at d=3; 139.27M checks).</p></article>
</div>
</section>
<section>
<div class="head"><h3>Round 55 · 5/5 audited breakthroughs (0 P0 · 0 P1 · 107 straight zero-P0!)</h3><big>all-m m+0.502k · all-degree D Θ(1/n) · Frege 32/19 no-L³ · post-rank TC⁰</big></div>
<div class="compare">
<article><h3 class="tag">55F · model covered (univ_gt_half)</h3><p>Unconditionally breaks 54F's m+k/2 partition-count wall for <b>all m≥1</b>: log T ≥ m + <b>0.502k</b> − O(√k) via Reichardt span-program degree &amp; empirical-pool Taylor cancellation. Direct forbidden-set tests remove <b>both I and h²</b> from dense-mask B₂ formulas (Ω(N²/√(k log k)) beating Nečiporuk; B=ω(Nd) on fibers).</p></article>
<article><h3 class="tag">55X · model covered (iso_deg_d)</h3><p>One-page elementary paired-puncture descent proves the punctured phase inequality for <b>every fixed prime p and every fixed degree D</b>, giving sharp Θ(1/n) 3-CNF isolation for arbitrary degree-D lists. Adds full-witness linear-fraction secrecy (BZE=T) and lifts De Morgan formula isolation to <b>n<sup>3/2−ε</sup></b> leaves.</p></article>
<article><h3 class="tag">55S &amp; 55W · Frege 32/19 &amp; post-rank TC⁰</h3><p>55S: proportional quotas + randomized OR scan boost all 3 unrestricted depth-h AC⁰[6]-Frege powers (<b>32/19, 38/25, 19/14</b> at h=3, dropping L³), plus single-component simultaneous deaths N(b+R<sub>b</sub>)=Ω(b⁴) in closed Res(MOD₆). 55W: cracks 54W's real-rank wall post-threshold (rank-O(n²)/rank-2 decisions), margin-free n<sup>2.9</sup> mod-6 depth-3 banks, &amp; direct P⊆E<sup>NP</sup> 1/2−o(1) hardness.</p></article>
<article><h3 class="tag">55N · Core 7 12th straight 0/0!</h3><p>Entrance-union bisection replay proves N &gt; q<sup>(a−3−β−ε)k</sup> under VC ≤ q<sup>β</sup> with zero separator/Strahler/round bounds (443.7M cases checked). Conditional matching trees force depth ⌊q<sup>1+β</sup>⌋ fresh score directions surviving sparse changes (superpoly vertices, zero separator hypothesis). Permanent width-3 two-literal stall (9 signs, 117 lines).</p></article>
</div>
</section>
<section>
<div class="head"><h3>Round 54 · 5/5 audited breakthroughs (0 P0 · 0 P1 · 102 straight zero-P0!)</h3><big>Frege past Davenport · elementary cubic Θ(1/n) · separator reuse · Walsh tilt</big></div>
<div class="compare">
<article><h3 class="tag">54S · model covered (frege_replay)</h3><p>Nested DFS bins + temporary-center residue recovery strictly beat 53S's Davenport ceiling at every fixed depth h≥3 across <b>all three</b> unrestricted AC⁰[6]-Frege resources: S (5/3→<b>57/34</b>), shared-DAG W (3/2→<b>68/45</b>), and P+E (4/3→<b>35/26</b>). Closed Res(MOD₆) needs Ω(B⁴/log(2N)) reachable wide pairs.</p></article>
<article><h3 class="tag">54X · all-prime cubic Θ(1/n) &amp; 1/(2d−1)</h3><p>Elementary all-prime punctured 4-bit cubic phase inequality (incl. p=2,3, zero Gowers inverse) yields exact Θ(1/n) isolation on linear-size 3-CNFs. Unrestricted candidate-dependent AC⁰[p] improves to n<sup>−1/(2d−1)+o(1)</sup> (d≥2) and n<sup>−1/2+o(1)</sup> (d=1), plus n<sup>4/3−ε</sup> De Morgan formulas and pure 3-XOR 1/(3d−2).</p></article>
<article><h3 class="tag">54N · Core 7 11th straight 0/0</h3><p>Earliest-exposed-vertex separator replay gives L &gt; q<sup>(a−2−β−ε)k</sup> under unbounded reuse (width-2 semantic R(CP) &amp; width-3 stored SP); citation-tree centroid &amp; Horton–Strahler give 2<sup>d</sup>M &gt; q<sup>(a−3−ε)k</sup>; exact 6-sign repeated-backbone minimum (57 lines, 309,736 candidates); superpolynomial matching charge &amp; sharp Θ(m/(q²H)) local-advice barrier.</p></article>
<article><h3 class="tag">54F &amp; 54W · Walsh tilt, arcsine B₂, &amp; signed TC⁰</h3><p>54F: Walsh tilting gives exact-label-independent row pricing (m+k−log 48, mixed 2k/3−O(√k)), arcsine detector drops covering arrays (whole-cube B=ω(Nd), few-copy Ω(N²/√(k log k)) beating Nečiporuk). 54W: exact #SAT on the entire n<sup>2.9</sup> all-move quadratic bank, k-sparse CAPP n<sup>5/2+1/(2k)−ε</sup> (E<sup>NP</sup>), &amp; exact (s−11)M real-rank barrier.</p></article>
</div>
</section>
<section>
<div class="head"><h3>Round 53 · 5/5 audited breakthroughs (0 P0 · 0 P1 · 97 straight zero-P0)</h3><big>all-m U<sub>m</sub>⋄KW<sub>g</sub> · shared-DAG Frege · Θ(1/n) 3-CNF isolation</big></div>
<div class="compare">
<article><h3 class="tag">53F · model covered (univ)</h3><p>Double label+row erasure proves CC(U<sub>m</sub>⋄KW<sub>g</sub>) ≥ m + max(k−log m, k/2) − O(√k) simultaneously for <b>every</b> m≥1 (smashing TR26-348 Cor. 6.8), charging raw leaves alone. Cross-cut masks give T<sub>0</sub>T<sub>P</sub>=Ω(N³B/(k³d)) even at full overlap b=N.</p></article>
<article><h3 class="tag">53S · model covered (frege_dag · 0/0/0/1)</h3><p>Spanning-forest discrepancy freezing upgrades 100% unrestricted fixed-depth h≥3 AC⁰[6]-Frege from written trees to <b>shared formula-DAG size</b> Ω<sub>h</sub>(B<sup>1+2/(3·2<sup>m</sup>−2)</sup>) (B<sup>3/2</sup> at depth 3), plus P+E freeing all OR/literal wires. Closes 4-reading sides inside O(B² log B).</p></article>
<article><h3 class="tag">53N · Core 7 10th straight 0/0</h3><p>Nested-pool heavy-light SCC replay crushes 52N's 5-word cycle at unbounded cycle length (2<sup>d</sup>L &gt; q<sup>(a−2−ε)k</sup> flat, L² iterated, L³ + trials); exact next minima 4/8 formal, 5/9 closed saturated (43 lines), ≥6 with trial backbone; closed independent-product control forces ≥m<sup>k−1</sup> thin matching price.</p></article>
<article><h3 class="tag">53W &amp; 53X · quadratic TC⁰ &amp; Θ(1/n) 3-CNF</h3><p>53W: post-lift joint-sum predictors (n<sup>11/4</sup> zero-cut majorities) &amp; fiber-grouped depth-3 quadratic bank (n<sup>2.9</sup> gates defeating all ≤n<sup>1/50</sup> adaptive moves, E<sup>NP</sup> transfer). 53X: sharp Θ(1/n) quadratic &amp; n<sup>−1+o(1)</sup> shared-bank 3-CNF isolation, certified-sampling wall, stronger readers, &amp; defect-filter rank-3+ IPS.</p></article>
</div>
</section>
<section>
<div class="head"><h3>Round 52 · 5/5 audited breakthroughs (0 P0 · 0 P1)</h3><big>fixed-depth h≥3 Frege · TR26-348 beaten · width-3 SP</big></div>
<div class="compare">
<article><h3 class="tag">52S · model covered (frege)</h3><p>First unconditional lower bound for 100% unrestricted depth-3 AC⁰[6]-Frege Ω((n/log n)<sup>5/3</sup>), extending to every fixed depth h≥3 with exponent 1+2/(2h−3). Zero log-shaving; width-3 open DAG retires naive tree-only volume tests.</p></article>
<article><h3 class="tag">52F · TR26-348 beaten &amp; explicit B₂</h3><p>U<sub>m</sub>⋄KW<sub>g</sub> improved to m+k−2 log m−2√d−O(1) up to m≤2<sup>k/2−8</sup> (raw leaves alone). Explicit full-basis B₂ selector needs Ω(n³/((1+b) log⁵ n)) address leaves, beating Nečiporuk for b=o(n/log⁴ n).</p></article>
<article><h3 class="tag">52N · width-3 SP &amp; exact 5-word stall</h3><p>Reversed UP replay gives 2<sup>d</sup>L &gt; q<sup>(a−2−ε)(q+1)</sup> for UP semantic width-2 DAG R(CP) and width-3 stored-context DAG SP (plus non-Horn contracting regions). Exact 3-sign, 5-word no-backbone stall realized in 33 lines.</p></article>
<article><h3 class="tag">52W &amp; 52X · J₂ depth-3 TC⁰ &amp; Dec 18 bridge</h3><p>52W: n<sup>11/4</sup> dense regular LTFs with arbitrary independent top weights, optimal d-dim tomography, and J₂ reaching n<sup>2.9</sup> quasipoly-fan-in depth-3 TC⁰ (E<sup>NP</sup> transfer). 52X: sharp (2+o(1))/n circuit-reading witness isolation &amp; rank-≤2 HC<sup>Q</sup> IPS transfer (escapes at rank 3 / pivot 5).</p></article>
</div>
</section>
<section>
<div class="head"><h3>IP₅ · depth 3, arbitrary bottom tests</h3><big>{n} covered · {64-n} open</big></div>
<p class="sub">2<sup>Ω(√N)</sup> distinct inner ANDs at uniform error ≤ 1/100. One cell per top table.</p>
<div class="ip"><div class="grid" role="img" aria-label="{n} checked tables, {64-n} open">{grid(board)}</div>
<div>{''.join(trail)}</div></div>
<p class="sub">Row masks 0–7 on each axis. Both constants (×) are vacuous. Dashed cells contain both switch directions.</p>
</section>
<section>
<div class="head"><h3>Res(MOD₆) · the line bound still falls short</h3><span class="label">n² / logᵇ n</span></div>
<p class="sub">Smaller b improves the guarantee. Crossing ω(n²) at this power requires b &lt; 0.</p>
<div class="price">{''.join(prices)}</div>
<div class="compare">
<article><h3 class="tag PRICE">50S · price changed</h3><p>The log loss shrank. Even b = 0 would only certify Ω(n²).</p></article>
<article><h3 class="tag">50S · method retired</h3><p>No polynomial independent-key example can pass the test for all blocked targets. Dependent scores remain possible.</p></article>
</div>
</section>
<section><div class="compare">
<article><h3 class="tag">50N · model covered</h3><p>q<sup>Ω(q)</sup> for width-two stored-context SP. Semantic R(CP) stays open. At t = x ∧ y, every pair in 110 is possible but the triple fails.</p></article>
<article><h3 class="tag HARD">44R · hard next step</h3><p>Feasible scalar NP, F−2 NOTs, superpolynomial at all large lengths ⇒ at powers of two ⇒ NP ⊄ P/poly ⇒ P ≠ NP. Density one can miss all powers of two.</p></article>
</div></section>
<section><div class="head"><h3>Inspect a claim</h3><select hidden aria-label="Seam">{''.join(choices)}</select></div>
<p class="sub">41M and 42I are prior checks. Each entry identifies the local Git object and report lines.</p>
{''.join(index)}</section>
<footer class="sub">MODEL changes a specified regime. INPUT changes a proof dependency. RETIRE rules out a route.
PRICE, SCOPE and REPEAT leave the chosen question unchanged. HARD flags an implication, IF a conditional warning. BASE initializes a comparison.</footer>
</main>
<script>
const select = document.querySelector('select');
function choose() {{
  for (const item of document.querySelectorAll('details')) {{
    item.hidden = item.id !== 's' + select.value;
    item.open = !item.hidden;
  }}
}}
select.hidden = false;
select.addEventListener('change', choose);
choose();
</script></html>"""
