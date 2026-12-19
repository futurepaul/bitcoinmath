"""Illustrated reading of the audited results. Heights are editorial, in pixels.

Observation IDs identify exact evidence rows, including the different resources
within a single seam. A missing piece inherits the source of its attachment.
"""
from dataclasses import dataclass

from docket import ACTIVE, LANES
from frontier import Fact, HERE, history_refs, sources

METHODS = {
    "vc": ("◆", "Shattering", "Shattering & VC geometry", "Which patterns of yes and no can the system realize?"),
    "wave": ("∿", "Spectral filters", "Spectral, Walsh & Chebyshev filters", "Separate a signal into simpler waves to pick out the part that matters."),
    "core": ("✱", "Spread & peeling", "Spread, peeling & hypergraph cores", "Strip away special cases to expose a large collection of choices that stay spread out."),
    "sample": ("⠿", "Sampling", "Empirical sampling & random domination", "Use a small random sample to control many possibilities at once."),
    "play": ("↻", "Replay", "Replay, erasure & local games", "Forget most of a proof, then replay just the steps needed to catch it making a mistake."),
    "rank": ("▥", "Rank", "Cross-field rank & bilinear rigidity", "Ask how many independent patterns survive a change in arithmetic or a little error."),
    "code": ("⬡", "Codes & phases", "Algebraic codes & punctured phases", "Encode choices so a simple test barely notices when one option disappears."),
}

FOUNDATION = "Foundation"
PAST = "Past outside frontier"
LANDMARK = "Landmark"
PEG = "Assumption"
TOP = "Missing piece (top)"
SIDE = "Missing piece (slot-in)"
OUTSIDE = "Outside frontier"


@dataclass(frozen=True)
class Piece:
    id: str
    evidence: str                 # goal:result within the seam in id
    methods: str                  # primary first
    width: int                    # in a 200-unit column
    height: int
    label: str
    title: str
    story: str
    why: str
    math: str
    badge: str = "Step up"
    also: str = ""

    @property
    def seam(self):
        return self.id.split("-")[0]


@dataclass(frozen=True)
class Gap:
    id: str
    target: str
    label: str
    title: str
    story: str
    why: str
    math: str
    wall: str = ""


@dataclass(frozen=True)
class Tower:
    name: str
    mission: str
    benchmark: str
    outside: str
    comparison: str
    why: str
    citation: str
    base: tuple[Piece, ...]
    rise: tuple[Piece, ...]
    summit: Gap
    slots: tuple[Gap, ...]


# These pre-campaign foundations have no comparison row in the gauge. Verify
# their quotes with the same Git range checker, without changing replay totals.
EARLY = (
    Fact("39F", "8", "ips", "pivot", "pivot degree by four", "A restricted algebraic proof can expose a hard polynomial. Degree five admits a shortcut."),
    Fact("40F", "7-14", "ips", "orders", "independently ordered", "A short general proof can be hard for programs with separate reading orders."),
    Fact("41F", "7-9", "ips", "clauses", "1546-CNFs", "Explicit clauses separate general proofs from restricted ones with limited mixed tests."),
    Fact("42N", "7-12", "rcp", "semantic", "DAG semantic Cutting Planes", "Clique versus coloring remains costly with many premises per step."),
    Fact("40K", "7", "thr", "wires", "input wires", "A two-layer weighted vote needs many wires for the Andreev function."),
    Fact("40L", "26-36", "thr", "residues", "arbitrary real", "A modular output above real thresholds can require stretched exponential size, using CQW."),
    Fact("39I", "13", "ip", "rows", "distinct bottom linear forms", "Counting modulo five is hard with a limited supply of bottom forms."),
    Fact("41I", "18-25", "ip", "single", "exact computation requires", "A single residue or its complement at the top is costly even with unlimited bottom tests, using CQW."),
)


def early_refs():
    pins = history_refs(first_round=39)
    return sources(EARLY, {f.seam: pins[f.seam] for f in EARLY})


TOWERS = {
    "F": Tower(
        "Formula Towers", "Make formulas pay for every copy",
        "Limited rows · n² / log n",
        "A lookup has a price",
        "TR26-348 gets nearly the full extra cost for m ≤ k² rows and gives weaker guarantees in an exponential range. Nečiporuk’s separate benchmark concerns explicit formulas with any two-input gates.",
        "We now have one guarantee for all row counts. The fully general two-input formula problem remains open.",
        "TR26-348 §6 · 52F L64–73 · Nečiporuk Ω(n²/log n)",
        (
            Piece("49F", "formula:variation", "vc", 183, 31, "Count repeated work",
                  "When does copying cost extra?", "We built an explicit task where repeating a computation is costly if the formula follows a particular path rule.",
                  "The task is public. The path rule still limits which shortcuts we can rule out.", "Explicit iteration · restricted paths", FOUNDATION),
            Piece("50F", "xor:dimension", "rank", 150, 31, "Two copies", "Two copies of one random table",
                  "Even with every two-input gate available, the formula must pay for the different ways shifting the table changes the answer.",
                  "This counts distinct shifts. The full cost of the outer calculation is still missing.", "Random G · Ω(d·2ᵏ/log k)", FOUNDATION),
            Piece("52F", "xor:universal", "sample", 171, 34, "More rows at once", "The lookup scales to much larger tables",
                  "The extra cost stays substantial even when the number of rows grows exponentially.",
                  "This improves the large-table range in TR26-348. The next step removes the upper cutoff entirely.", "k ≤ m ≤ 2^(k/2−8) · gain k−2 log m−O(√k)", FOUNDATION),
        ), (
            Piece("53F", "univ:all", "play", 186, 28, "Every size · ½k", "One guarantee for every table size",
                  "Choose one random lookup rule. With high probability, no matter how many rows we ask it to handle, finding a disagreement costs at least half an extra row of information, up to a small loss.",
                  "Earlier guarantees weakened as the number of rows grew. This one never runs out.", "All m ≥ 1 · gain ≥ max(k−log m, k/2)−O(√k)", PAST),
            Piece("54F", "univ:walsh_tilt", "wave", 157, 18, "Hide the label", "A peek gives nothing away",
                  "We can rebalance the inputs so that reading slightly less than half a row reveals nothing about its label.",
                  "Two thirds becomes possible with a reading rule. Counting partitions alone stalls at half.", "Mixed reads · gain 2k/3−O(√k)"),
            Piece("55F", "univ_gt_half:all", "sample wave", 174, 26, "Past half · 0.502k", "A small gain breaks a hard ceiling",
                  "By charging the cost of computing answers, we pushed the guarantee past one half for every row count.",
                  "The tiny extra 0.002 matters because a whole class of counting arguments provably stops at 0.5.", "All m · log T ≥ m+0.502k−O(√k)", LANDMARK),
            Piece("56F-clips", "formula:avg_inf", "wave vc", 166, 18, "Check two inputs", "Test the lookup twice",
                  "A formula can be sensitive to many input changes at a few exceptional addresses. Two checks still expose its cost if the average sensitivity stays low.",
                  "58F removed the sensitivity cap, and 59F moved past pointwise certificates to average approximation.", "B₂ · influence ≤ √N on average · Ω(N²/√(k log k)) for B = Θ(N), d = O(1)"),
            Piece("56F-read", "formula:read_h", "vc", 185, 28, "Copies alone cost extra", "Repeated reads now pay automatically",
                  "For an explicit lookup task, the formula can use any two-input gate. If each data bit appears in at most h pieces, the size bound follows without extra certificates.",
                  "For fixed h this beats the classical near-quadratic benchmark. 58F relaxed it to average read.", "B₂ · Ω(N^(2+1/h)/(hk⁵)) · payload read-h", LANDMARK),
            Piece("56F-peg", "univ_3fifths:all", "wave", 94, 26, "Address\ngates",
                  "How the address is built matters", "The universal composition bounds allow AND, OR, and (in 59F) even polynomial-length XOR paths under a weighted address cost.",
                  "Arbitrary unweighted full-basis B₂ address trees remain open.", "De Morgan → poly-length XOR paths (59F)", PEG),
            Piece("56F", "univ_3fifths:all", "wave sample", 174, 26, "Three fifths · +3k/5",
                  "Three fifths of an extra row, every time", "To find where two lookups disagree, even the best strategy typically pays an extra three fifths of a row, up to a small loss, for every row count.",
                  "Jumped all the way from 0.502k to 0.6k using both-signs cancellation and empirical domination.", "All m ≥ 1 · log T ≥ m + 3k/5 − O(√k)"),
            Piece("58F-noinf", "formula:no_inf_cap", "sample wave", 168, 22, "Avg. read & zero inf. cap",
                  "Drop the sensitivity cap & relax read limits", "Point-centered resampling removed the uniform sensitivity limit from two-test lookup recovery, while discrete convexity extended the automatic bound to average read h.",
                  "59F goes further by replacing pointwise fiber certificates with average approximation.", "B₂ · no influence cap · avg-read h Ω(N^(2+1/h)/k⁵)", also="58F:formula:avg_read"),
            Piece("58F", "univ_gt_3fifths:all", "wave sample", 178, 28, "Past 3/5 · +0.616k",
                  "Breaking three fifths for every table size", "Transferring heavy rows before differentiating and averaging thresholds continuously lifted the all-m guarantee from 0.6k to 0.6162k.",
                  "59F pushes this framework to its exact two-threshold ceiling at 0.6212k.", "All m ≥ 1 · log T ≥ m + (11−√13)/12·k − O(√k)"),
            Piece("59F-b2", "formula:avg_approx", "wave sample", 166, 34, "No freezing · N^(2+1/8)",
                  "Average approximation beats N^(2+1/8) without freezing", "On the explicit full-basis selector, average d-junta approximation under any common payload recoding replaces pointwise fiber certificates and yields Ω(N^(2+1/8)) with zero freezing.",
                  "Paired with an explicit dense-parity obstruction surviving every payload permutation, pinpointing the exact last wall for explicit B₂.", "B₂ · average approx · Ω(N^(2+1/8)) without freezing"),
            Piece("59F", "univ_06212:all", "wave sample", 119, 52, "Two thresholds\n+ 0.6212k",
                  "Two thresholds reach 0.6212k & pin the ceiling", "Second-difference derivatives for high exceptional slots plus a separate first-square threshold lift universal all-m composition to 0.6212k, pin the two-threshold ceiling to [0.62120, 0.62121), and admit polynomial-length XOR address paths.",
                  "Extracts the exact optimum of two-threshold charging (verified to 19 digits), showing a new charging law is needed for 2k/3.", "All m ≥ 1 · log T ≥ m + 1553/2500·k − O(√k)", LANDMARK, also="59F:univ_06212:poly_xor"),
        ),
        Gap("F-top", "59F", "Prove every shortcut\nfails on one NP task", "Find a task no small circuit can solve",
            "First make repeated work costly for general formulas. Then show that even circuits that share every intermediate answer cannot solve one explicit, easily checked task with polynomial size.",
            "That last step would separate P from NP. A formula bound alone leaves sharing wide open.", "General KRW → new circuit argument needed · NP ⊄ P/poly would suffice"),
        (
            Gap("F-cost", "59F", "Past two-\nthresh wall", "Escape the 0.62121 two-threshold ceiling toward 2k/3",
                "59F pinned the exact optimum of two-threshold inequalities inside [0.62120, 0.62121). Move to a multi-scale or 3-threshold charging law to climb toward m + 2k/3.",
                "Tells us the current two-threshold relaxation is tapped out; a qualitatively new idea is needed next.", "Break 59F two-threshold ceiling 0.62121 → 2k/3", "two_thresh"),
            Gap("F-xor", "56F-peg", "Full B₂\naddresses", "Remove weighted caps for arbitrary B₂ addresses",
                "59F already allows polynomial-length XOR paths under a weighted recursive address cost. Lift that to completely unrestricted full-basis B₂ address trees.",
                "Unweighted deep parities can still spoil the interpolation estimate.", "Weighted poly-XOR → arbitrary B₂ addresses"),
        )),
    "N": Tower(
        "Geometric Proofs", "Force long proofs with cuts and branches",
        "Trees · limited reuse", "What if proof branches meet again?",
        "Classical Stabbing Planes branches like a tree. Semantic Cutting Planes lets a step follow from the meaning of earlier inequalities. Sharing whole branches changes the size question.",
        "We measure what happens when stored comparisons and entire proof branches can be reused.",
        "Beame et al. · Gläser–Pfetsch · semantic CP · 42N L20–27",
        (
            Piece("42N", "rcp:semantic", "vc", 184, 32, "Many premises", "One big deduction still costs work",
                  "Even combining many inequalities in one step can leave the clique-versus-coloring proof enormous.",
                  "This starts with a different hard instance from the later branching results.", "Semantic Cutting Planes · up to N premises", FOUNDATION),
            Piece("44N", "rcp:diagonals", "rank", 146, 30, "Trace one path", "One path can expose a bottleneck",
                  "Follow a proof backwards. Several large patterns along the same path put a limit on how short it can be.",
                  "A single path can miss what happens where many paths meet.", "Width-2 semantic R(CP) · induced diagonals", FOUNDATION),
            Piece("48N", "rcp:profiles", "play", 176, 34, "Track reused steps", "Record what feeds a shared step",
                  "A small description of a step’s predecessors can be enough to make short proofs impossible.",
                  "The test for a dead end also supplied a way to organize cuts in modular proofs.", "Ancestor profiles · polynomial capacity", FOUNDATION),
        ), (
            Piece("49N", "sp:range", "core", 168, 18, "Sweep the choices", "Clear away failed choices in batches",
                  "A sweep inspired by Park and Pham lets one of two comparisons be completely free while limiting the range of the other.",
                  "The next proof keeps the sweep and drops that last range limit.", "Stored SP and semantic R(CP) · q^Ω(q) with range cap", PAST),
            Piece("50N", "sp:all", "core vc", 190, 32, "Two tests, any reuse\nExponential cost", "Two saved comparisons force a huge proof",
                  "A branching proof that stores two comparisons needs exponentially many steps on our examples. It can reuse branches freely and choose any coefficients.",
                  "This settles the two-comparison storage model. Arbitrary deductions based on meaning can still evade it.", "Width-2 stored-context DAG SP · q^Ω(q)", LANDMARK),
            Piece("52N", "sp:width3_up", "play core", 158, 18, "A third test", "Save a third comparison",
                  "The bound survives a third saved test when simple forced choices can expose the contradiction at the end of a path.",
                  "The end-of-path rule replaces the old two-test limit.", "Width-3 stored DAG SP · unit propagation"),
            Piece("53N", "rcp:scc", "core play", 153, 18, "Replay cycles", "Long loops of implications can be replayed",
                  "Trace how each forced choice leads to the next. The method can now follow cycles of any length.",
                  "This resolves a small loop that stopped the earlier replay argument.", "Width-2 semantic R(CP) · SCC replay"),
            Piece("54N", "rcp:sep_reuse", "play", 176, 18, "Split the proof", "Cut a huge proof into manageable halves",
                  "We can handle arbitrarily many paths if each half connects to the other through a small boundary.",
                  "A bound on the boundary replaces a bound on the number of times a step is used.", "Separator width O(q^β) · L > q^((a−2−β−ε)k)"),
            Piece("55N", "rcp:ent_union", "vc play", 118, 28, "Count entry\npatterns", "Count ways in, even across a wide boundary",
                  "A proof can have many entrances. What matters here is how many different combinations of entrances it can activate.",
                  "This removes the narrow-boundary requirement for two-test semantic proofs.", "Entrance-union VC ≤ q^β · N > q^((a−3−β−ε)k)"),
            Piece("56N-peg", "sp:arb_width", "vc", 96, 18, "Pattern cap", "Per-split limit on forced patterns",
                  "The first arbitrary-width proof limited how many rows could realize every pattern of forced answers at each split.",
                  "58N relaxed it to whole-path info, and 59N bypassed original shattering completely via LP cancellation.", "Per-split partial shattering h = ⌊q^β⌋", PEG),
            Piece("56N", "sp:arb_width", "vc core", 178, 24, "Any number of tests", "Save as many comparisons as you like",
                  "The branching proof can keep an arbitrarily wide set of tests together and still need exponential size when forced patterns stay simple.",
                  "Width disappeared from the assumptions. 58N and 59N sharpened both hypothesis and exponent.", "Stored DAG SP · L > q^((a−4−β−ε)k)"),
            Piece("58N-tern", "tern_full21:excluded", "play core", 166, 22, "7 & 21-sign ternary stalls",
                  "Even a full ternary oracle can stall", "Local ternary support tables hit an exact 7-sign stall, and a full exact ternary-SAT backbone oracle stalled at 21 signs (narrowed to 11 in 59N).",
                  "Mapped the exact boundary where local replay needs global reasoning.", "Exact 7-sign local & 21-sign full-ternary oracle stalls", also="58N:tern_sup7:excluded"),
            Piece("58N", "sp:path_pot", "vc core", 174, 28, "Whole-path cap · a−3−β",
                  "One whole-path potential lifts arbitrary width", "A single path-information budget replaced per-split pattern caps and lifted arbitrary-width stored SP to a−3−β, plus fresh distinct width-2 steps across incompatible columns.",
                  "59N goes further by eliminating original path shattering via actual LP multipliers.", "Stored SP L > q^((a−3−β−ε)k) · fresh width-2 slots", also="58N:rcp:fresh_slots"),
            Piece("59N-stall", "tern_full11:excluded", "play core", 166, 32, "11-sign stall & 6n cut",
                  "Full ternary oracle stalls at 11 signs; 6n-vertex cut wall", "Narrows the full ternary-SAT backbone oracle minimum to [7, 11] (163-line proof, exact quaternary thresholds 1 and 3) AND builds a closed 6n-vertex auxiliary-input DAG with exponentially many incompatible patterns.",
                  "Separates rounded-cut conditioning from superpolynomial counts unless collision-only closure is exploited.", "Full ternary stall [7,11] · 6n-vertex closed countermodel", also="59N:aux_6n:excluded"),
            Piece("59N", "sp:lp_cancel", "rank core", 119, 50, "Shattering-free\nLP (L+1)N",
                  "LP cancellation drops original path shattering", "Using actual LP multipliers at leaves forces (L+1)N > q^((a−2−ε)k) for arbitrary-width stored SP with ZERO original path-information or shattering-dimension cap (giving N=1 when one side is integral at every cancellation).",
                  "Removes the entire original shattering hypothesis from arbitrary-width stored SP, reducing the problem cleanly to bounding cancellation branching N.", "Arbitrary-width stored SP · (L+1)N > q^((a−2−ε)k)", LANDMARK),
        ),
        Gap("N-top", "59N", "Rule out short proofs\nin every system", "From one proof language to all of them",
            "Handle unrestricted branching and deduction, then find an argument that rules out a polynomial bound for every efficient proof system for tautologies.",
            "The universal statement would give NP ≠ coNP. Even a complete result for one geometric system would leave that leap.", "All Cook–Reckhow systems → NP ≠ coNP ⇒ P ≠ NP"),
        (
            Gap("N-cap", "59N", "Bound LP\nbranch N", "Bound the LP cancellation branching cost N",
                "59N eliminated original path shattering completely via LP cancellation (L+1)N > q^((a−2−ε)k). Bound the new scalar-cancellation tree size N to settle unrestricted arbitrary-width stored SP.",
                "Notice N=1 already holds whenever one side is integral at every cancellation step.", "Bound cancellation tree leaves N in 59N (9)"),
            Gap("N-reuse", "55N", "Collision-\nonly reuse", "Exploit collision-only closure past the 6n-vertex wall",
                "59N constructed a closed auxiliary-input width-2 DAG realizing exponentially many incompatible patterns in just 6n private vertices. Use collision-only closure on the original pointer-color formula to break past polynomial vertices.",
                "Rules out any purely generic rounded-cut argument that ignores the collision clauses.", "59N aux_6n · exploit collision-only closure", "aux_6n"),
        )),
    "S": Tower(
        "Modular Proofs", "Show why mixing primes still takes work",
        "One prime · shallow proofs", "What happens when two kinds of counting mix?",
        "Prime-field results handle one kind of arithmetic at a time. Counting by six mixes twos and threes. Our starting comparisons are depth two and proofs that limit how the two interact.",
        "The large step here covers every fixed depth from three up while allowing mixed arithmetic.",
        "Xiao · Pang · Alekseev et al. · 45S L49–55",
        (
            Piece("45S", "lines:2,-3", "play", 183, 24, "Count proof lines", "Count the steps a proof writes down",
                  "A puzzle built from counting by five forces many lines in a proof system that counts by six, even when lines can be reused.",
                  "Counting all the symbols on a line gives a different measure.", "Res(MOD₆) · Ω(n²/log³ n) lines", FOUNDATION),
            Piece("48S", "lines:thin", "rank play", 154, 24, "Thin proof graphs", "A narrow proof graph grows rapidly",
                  "When the part of the proof with long lines has few connections across a cut, the proof needs far more lines.",
                  "A decision tree borrowed from Mod‑6 Circuits also helps a separate decoding argument here. That argument still needs an overlap bound.", "Wide subgraph treewidth ≤ n^(1−ε) · 48S (1), (9)", FOUNDATION),
            Piece("49S", "lines:2,-23/12", "play", 170, 24, "Block shortcuts", "Find an expensive step",
                  "We adapt a test from geometric proofs to stop short lists of steps from evading the count.",
                  "The line bound improves even without the thin-graph assumption.", "Ω(n²/log^(23/12) n) lines", FOUNDATION),
            Piece("50S", "lines:2,-38/21", "play", 156, 24, "Every blocked step", "Every blocked target has a cost",
                  "The counting argument now applies around each blocked target in the proof.",
                  "The remaining logarithmic loss still puts the general line count below quadratic.", "Ω(n²/log^(38/21) n) lines", FOUNDATION),
        ), (
            Piece("52S", "frege:all", "play", 188, 34, "Written proofs at\nevery fixed depth", "Break through the two-layer limit",
                  "For the first time in this series, even unrestricted mixed-prime proofs at any fixed depth of three or more must write more than a linear amount.",
                  "The result counts every written copy. Proofs can save space by sharing repeated expressions.", "AC⁰[6]-Frege · Ω((n/log n)^(1+2/(2h−3))) · h ≥ 3", LANDMARK),
            Piece("53S", "frege_dag:all", "play", 164, 24, "Count shared work", "Pay for a shared expression just once",
                  "Proofs can now reuse expressions as often as they like. Even counting only distinct gates and incoming wires, the cost still grows faster than linearly.",
                  "The earlier written-size argument could count the same work many times.", "Shared formula DAG · Ω(B^(3/2)) at depth 3", PAST),
            Piece("54S", "frege_replay:all", "sample play", 179, 19, "Beat the old limit", "Replay beats a fixed checklist",
                  "Choosing which parts to revisit as the proof unfolds improves all three measures of proof size.",
                  "A family of examples had blocked strategies that decide everything to inspect in advance.", "Past Davenport · depth-3 written exponent 5/3 → 57/34"),
            Piece("55S", "frege_replay:prop_quota", "play sample", 161, 22, "Pay by group size", "Give larger groups a bigger budget",
                  "Sharing the available checks in proportion to group size raises the cost of even the most economical proofs.",
                  "Written size and shared size both improve at every fixed depth of three or more.", "Depth 3 · written 32/19 · shared 38/25 · edits 19/14"),
            Piece("56S-drop", "lines:pair_drop", "sample core", 162, 20, "Track paired losses", "Two losses can share a cause",
                  "In closed Res(MOD₆), sampling pairs lets a large class of pair-sum steps drop out of the bill entirely.",
                  "58S and 59S extend this to growing arity k and arbitrary pair coefficients.", "Res(MOD₆) · N(b^(7/4)√L + R) = Ω(b⁴)"),
            Piece("56S-peg", "frege_replay:pure_lines", "play", 96, 20, "Edit cap", "Nonlocal edits needed a cap",
                  "56S gave pure line counts by capping nonlocal edited children.",
                  "58S–59S dropped matching, spacing, and density caps on vertical & two horizontal layers.", "Nonlocal purchase cap · 56S L15–19", PEG),
            Piece("56S", "frege_replay:pure_lines", "play sample", 174, 24, "Count lines alone", "Even short lines have to be numerous",
                  "For three layers, the proof needs superlinearly many lines even when we stop charging for each written symbol, under a nonlocal edit cap.",
                  "Separated step count from written size for the first time in this lane.", "Depth-3 lines or distinct gates · Ω((B/L)^(3/2))"),
            Piece("58S-k", "lines:arity_k", "core sample", 168, 24, "Fixed-arity sums free",
                  "Exempt all fixed-arity sums & use mean dimension", "Weighted-core hypergraph peeling exempted every fixed-arity k unit-coefficient sum in closed Res(MOD₆), and mean pairwise dimension replaced worst-head multiplicity.",
                  "59S scales this to growing arity k and arbitrary pair coefficients.", "N(b^(2−1/(2k))√L + R) = Ω_k(b⁴) · mean dim r̄", also="58S:lines:mean_dim"),
            Piece("58S", "frege_replay:overlap_vert", "play core", 176, 26, "Overlapping edits · n^(6/5)",
                  "Pure lines with zero matching or component cap", "Routing a hidden expander through 3-link subdivisions let arbitrary overlapping bounded-site vertical edits run free at Ω(n^(6/5)/L^(12/5)).",
                  "59S removes horizontal spacing and handles dense vertical & two horizontal layers at n^(3/2).", "Depth-3 pure lines & gates · Ω(n^(6/5)/L^(12/5))"),
            Piece("59S-k", "lines:grow_k", "core sample", 119, 42, "Growing k &\nany pair coeffs",
                  "Unbounded arity k & arbitrary pair coefficients", "Closed Res(MOD₆) unit-coefficient exemption now scales to growing arity k ≤ L/(100 log L), arbitrary non-unit Z/6Z pair coefficients hit Ω(B^(2+1/500)), and a quotient-space refinement drops the mixed exception for full-projection tables.",
                  "Pushes closed Res(MOD₆) past fixed arity and unit coefficients, leaving common-erasure witness inflation as the core open wall.", "Growing k ≤ L/(100 log L) · arb pair coeffs Ω(B^(2.002))", also="59S:lines:arb_coeff2"),
            Piece("59S", "frege_replay:dense_2l", "play core", 119, 50, "Dense 2-layer\nPure n^(3/2)",
                  "Dense vertical & 2-layer edits hit pure n^(3/2)", "Star-cloud routing removes horizontal spacing for arbitrary bounded-site edits (even exempting unrestricted literal ORs) and proves pure depth-3 Ω((n/L⁴)^(3/2)) lines & distinct gates under arbitrarily dense vertical edits and dense edits on two of three horizontal layers.",
                  "Only edits dense across all three horizontal layers simultaneously remain outside pure Frege line bounds.", "Pure depth-3 Ω((n/L⁴)^(3/2)) · spacing-free Ω(n^(6/5)/L^(12/5))", LANDMARK, also="59S:frege_replay:no_spacing"),
        ),
        Gap("S-top", "59S", "Outgrow every\nefficient proof system", "Can any proof language stay short?",
            "First push modular proofs beyond every fixed polynomial. Then find a reason every efficient proof checker must sometimes need a very long proof.",
            "This second step would give NP ≠ coNP. Changing the proof language could still defeat every bound here.", "No polynomially bounded propositional proof system ⇒ NP ≠ coNP"),
        (
            Gap("S-edits", "59S", "Third dense\nhoriz. layer", "Allow dense edits across all three horizontal layers",
                "59S handled arbitrarily dense vertical edits AND dense edits on two of three horizontal layers at pure Ω((n/L⁴)^(3/2)). Closing the third dense horizontal layer settles unrestricted pure depth-3 Frege lines.",
                "Every single-layer and two-layer dense obstruction is now conquered.", "Dense 2-of-3 horizontal → all 3 horizontal layers"),
            Gap("S-drops", "59S-k", "Force small\nquotient dim", "Defeat common-erasure inflation in closed Res(MOD₆)",
                "59S scaled to growing arity k and arbitrary pair coefficients, but its referee showed typical sampled-edge preparations can force r̄* = Ω(b) via common erasures. Exploit actual closed-proof ancestry to keep quotient dimension small.",
                "Closing this gap pushes unrestricted closed Res(MOD₆) unconditionally past ω(n²).", "Defeat common-erasure r̄* = Ω(b) or lift non-unit arity > 2"),
        )),
    "W": Tower(
        "Threshold Circuits", "Turn fast vote counting into hard problems",
        "Two layers · n^2.5", "How fast can we count weighted votes?",
        "Chen, Tal and Wang handle unrestricted two-layer votes up to just below the 2.5 exponent. Our larger counts require extra structure, so the unrestricted record is still a target.",
        "Bigger structured examples help identify which features still prevent a general speedup.",
        "CTW TR26-039 §6 · XOR-CAPP at n^(5/2−2ε) · 52W L18",
        (
            Piece("40K", "thr:wires", "rank", 182, 24, "Count the wires", "Even weighted votes need wiring",
                  "One explicit function requires many input wires in a two-layer voting circuit, even with arbitrary real weights.",
                  "A heavily connected vote can use many wires. Counting votes is a different problem.", "Andreev · Ω(n^(5/2)/log² n) wires", FOUNDATION),
            Piece("40L", "thr:residues", "rank", 150, 24, "A modular vote", "Change the final counting rule",
                  "With a final test for a multiple of six, some simple tasks need an enormous number of weighted votes under a result of Cao, Qi and Wang.",
                  "This shows what is possible when the top gate has a particular form.", "CQW · MOD₆ ∘ THR · 2^Ω(√m)", FOUNDATION),
            Piece("49W", "thr:activity", "sample", 170, 24, "Count active votes", "Skip votes that barely change",
                  "When only a limited number of votes matter at each digit, we can count satisfying inputs faster than checking them one by one.",
                  "A counting speedup can be turned into evidence that certain circuits cannot solve a problem.", "Exact #SAT under activity and digit budgets", FOUNDATION),
            Piece("50W", "thr:mass", "rank", 156, 24, "Pool the weights", "Limit the total voting power",
                  "Integer weights can be grouped into a single score. A budget on their total size gives a faster way to estimate agreement.",
                  "This still restricts how much weight individual voters may carry.", "Pair CAPP · integer mass n^(3−ε)", FOUNDATION),
        ), (
            Piece("52W", "thr:local_pred", "sample rank", 183, 22, "Free final weights", "Choose every final weight freely",
                  "We can count exactly with roughly n²·⁷⁵ dense voters when local predictions pass a check. A separate test reaches n²·⁹ influential middle gates in three layers.",
                  "Both counts go above the 2.5 benchmark in structured cases. Completely arbitrary voters remain open.", "#SAT · n^(11/4) regular LTFs · depth-3 J₂ at n^2.9", PAST),
            Piece("53W", "thr:quad_d3", "rank", 149, 18, "Every move hurts", "Even a tiny move changes many votes",
                  "We found a family in which any change of input flips at least three eighths of the gates.",
                  "This rules out seeking a quick count just by changing a few votes at a time.", "Shifted quadratic gates · M = ⌊n^2.9⌋ · ≥ 3M/8 flips"),
            Piece("54W", "thr:all_move_cnt", "wave", 181, 22, "Count them exactly", "Count the whole unstable family exactly",
                  "Even though every input change flips many votes, a short table of wave patterns gives exact joint counts for the whole family.",
                  "Instability blocks the old shortcut. It does not make counting inherently hard.", "Joint #SAT · n^2.9 all-move bank · O(n) Walsh lookups", LANDMARK),
            Piece("55W", "thr:cert_margin", "wave rank", 168, 20, "Keep only the verdict", "The winner is easier than the score",
                  "A full numerical score can be very hard to compress. A much simpler approximation can still get the final yes or no right most of the time.",
                  "This bypasses the earlier obstacle for raw scores on the same random family of voters.", "Approximate decision rank O(n²) · M = ⌊n^(11/4)⌋"),
            Piece("56W-orders", "thr:priv_ord", "rank", 171, 18, "Read in any order", "Each reader can choose its own order",
                  "We can estimate agreement faster than exhaustive search even when different programs read the inputs in completely different orders.",
                  "58W–59W scale private-window products to polynomial length and width n^(1/2−ε) with exact counting.", "Logarithmic product length · 2^(n−Ω(n^(7/8)))"),
            Piece("56W-rank", "l2_rank_d3:excluded", "rank", 160, 20, "Depth-3 parity resists splits", "The last bit defeats every balanced split",
                  "Ask whether the vote total is odd. Even a huge low-rank approximation misses almost all the signal across every balanced split.",
                  "Held for three layers; 58W answered the two-layer question directly above.", "Depth 3 · L² error squared ≥ 1−o(1) at rank 2^((1−ε)s)"),
            Piece("56W-peg", "thr:central_ltf", "wave", 96, 18, "Preset\nweights", "Subspaces before 58W",
                  "56W's fastest central estimate required fixed weights or preselected low-dimensional subspaces.",
                  "58W retired this subspace cap, and 59W derandomized the entire bank in polynomial time.", "Pre-58W subspace peg · retired by 58W–59W", PEG),
            Piece("56W", "thr:central_ltf", "wave rank", 176, 20, "Fast estimates at a tie", "A fast estimate even at a tie",
                  "For a random collection of dense majority gates, we can estimate agreement at every cutoff, even right in the middle.",
                  "58W removed preset weights and 59W made the bank deterministic.", "Pair CAPP · θ = Mμ included · subspaces 2^(n^(1/2+o(1)))"),
            Piece("58W-rank", "l2_rank_d2:excluded", "rank wave", 119, 30, "Depth-2 L² rank\n2^(log² n)",
                  "Two layers resist every balanced split", "An explicit two-layer threshold of fewer than n² signed majorities defeats every rank-2^o(log² n/log log n) approximation on EVERY balanced input split.",
                  "Shows quasipolynomial rank cannot compress general depth-2 THR∘MAJ, while 59W proves subexponential rank for an extended deterministic subclass.", "Explicit depth-2 THR∘MAJ · tight rank 2^Θ(log² n/log log n)"),
            Piece("58W", "thr:all_rm", "wave rank", 178, 28, "ALL real weights · random bank",
                  "Fast estimates for EVERY real weight vector", "Peeling degree-1 and full-parity waves gave quasipolynomial certified pair-CAPP simultaneously for every adaptive real weight vector up to n^(3−γ) voters on a random bank.",
                  "59W derandomizes the bank in polynomial time and proves an explicit error rate.", "All w ∈ ℝᴹ, M ≤ n^(3−γ) · poly-window 2^(n−Ω(n^(5/8)))", also="58W:thr:poly_win"),
            Piece("59W-win", "thr:exact_win", "rank wave", 168, 34, "Exact n^(1/2−ε) windows & subexp rank",
                  "Exact counting for wide private windows & subexponential rank", "Products of 2⌊n^(1/4)⌋ private-window comparisons up to width n^(1/2−ε) can be counted EXACTLY in 2^(n−Ω(n^(1/4+ε))) time, and the extended designated-input bank subclass admits constructive subexponential all-split L² rank.",
                  "Directly transfers to advice-free P ⊆ E^NP average-case hardness for one explicit cubic bit.", "Exact count 2^(n−Ω(n^(1/4+ε))) · subexp rank 2^O(n^(γ/100))", also="59W:thr:subexp_rk"),
            Piece("59W", "thr_det:all", "wave rank", 119, 56, "Deterministic\nbanks · n^(3−γ)",
                  "Poly-time deterministic banks + explicit error rate", "Polynomial-time checkable Gram/coherence frame conditions and a deterministic polynomial-time construction give dense majority banks up to M ≤ n^(3−γ) with quasipolynomial pair-CAPP for ALL adaptive real weights and explicit error O_γ((log log n)^(−1/200)).",
                  "Retires random advice AND non-quantitative error in one stroke, surpassing n^(5/2) deterministically on checkable dense frames.", "Poly-time det. M ≤ n^(3−γ) · all w ∈ ℝᴹ · error O_γ((log log n)^(−1/200))", LANDMARK),
        ),
        Gap("W-top", "59W", "Turn counting into\na hard NP problem", "Make fast counting rule out all small circuits",
            "Extend the speedup to much richer circuits and turn it into a task in NP that no polynomial-size circuit can solve.",
            "The current transfers cover particular circuit classes. Getting the right hard problem and removing those limits are both big gaps.", "Beyond TC⁰ and E^NP transfers · target NP ⊄ P/poly"),
        (
            Gap("W-arb", "59W", "Arbitrary\nbottom LTFs", "Allow arbitrary bottom weights & cutoffs past n^(5/2)",
                "59W constructed deterministic poly-time dense majority banks up to n^(3−γ) for all real top weights with explicit error. Extend to arbitrary bottom LTF weights and cutoffs (and break the cubic M=n³ frame wall).",
                "That would unconditionally surpass CTW's unrestricted depth-2 n^(5/2) benchmark.", "Checkable majority frames → arbitrary bottom LTFs past n^(5/2)"),
            Gap("W-exp", "58W-rank", "Subexp →\nexp rank?", "Push depth-2 L² rank past 2^(log² n) — or exploit it",
                "58W's depth-2 barrier is tight at 2^Θ(log² n/log log n) while 59W proves subexponential rank for an extended deterministic subclass. Either push arbitrary depth-2 THR∘THR to 2^(n^Ω(1)) or compress it in subexponential rank.",
                "Decides whether low-rank compression can crack general two-layer threshold circuits.", "Depth-2 THR∘THR · 2^(log² n/log log n) vs. 2^(n^Ω(1))", "l2_rank_d2"),
        )),
    "X": Tower(
        "Witness Isolation", "Stop a circuit from picking one winner",
        "Simple filters · low rank", "What does picking one winner mean?",
        "Given a puzzle with many valid solutions, keep exactly one. We compare small-degree filters with stronger readers. A separate algebraic proof thread uses an outside result for a restricted rank-two transfer.",
        "For short puzzles the leap is from pairs and triples to every fixed degree of rejection test.",
        "Ben Daniel · Dolotov–Gorev · Alderliefste · 52X L19–25",
        (
            Piece("39F", "ips:pivot", "rank", 185, 24, "A fragile proof test", "One extra degree opens a shortcut",
                  "In an algebraic proof, limiting one special variable can expose a hard polynomial. Increasing its allowed degree from four to five permits a short proof.",
                  "This is the start of a separate proof thread. It supplies a technique for the rank-two result.", "Restricted IPS · pivot degree 4 vs. 5", FOUNDATION),
            Piece("41F", "ips:clauses", "code", 161, 24, "Explicit puzzles", "Make the hard example concrete",
                  "A short ordinary algebraic proof can still be extremely costly for a reader that has to follow restricted orders and combine only certain tests.",
                  "40F separated reading orders on equations. The next example uses explicit clauses.", "40F → 41F · restricted nonlinear IPS over 𝔽₂", FOUNDATION, also="40F:ips:orders"),
            Piece("52X-rank", "ips:rank2", "rank", 150, 24, "Two directions", "A proof with only two local directions",
                  "A result of Alderliefste would force long proofs under local rank and degree limits. The argument adapts the older pivot trick.",
                  "A third direction already allows short proofs in some cases. This is a conditional transfer.", "Formal IPS · local rank ≤ 2 · conditional", FOUNDATION),
            Piece("52X", "iso:ac0p_unate", "rank code", 175, 24, "Pick one solution", "A reader can inspect the puzzle and still fail",
                  "We built circuit puzzles on which several kinds of simple filters can keep exactly one solution only about twice in n tries in the worst case.",
                  "Turning these into short lists of three-variable clauses initially weakened the guarantee.", "Circuit inputs · (2+o(1))/n · linear 3-CNF at 1/(2d+6)", FOUNDATION),
        ), (
            Piece("53X", "iso:quad_3cnf", "code rank", 180, 22, "Pairs · one in n", "Even looking at pairs barely helps",
                  "On short puzzles made of three-variable clauses, filters using quadratic rejection tests can isolate one solution only about once in n tries in the hardest case.",
                  "This is tight in order even counting the extra variables. A separate result for stronger readers adapts the Mod‑6 shift decoder.", "Linear 3-CNF · quadratic 𝔽ₚ rejection · Θ(1/n)", PAST, also="53X:iso:stronger"),
            Piece("54X", "iso:cubic_3cnf", "code", 155, 19, "Triples · one in n", "Triples do no better",
                  "Even filters that multiply three variables at a time hit the same limit. The proof works for every fixed prime, including two and three.",
                  "A separate test for formulas counts how often changing one input flips the answer. The Formula Towers lane could try that idea.", "Cubic rejection Θ(1/n) · De Morgan n^(4/3−ε)", also="54X:iso:demorgan_43"),
            Piece("55X", "iso_deg_d:all", "code core", 189, 38, "Every fixed degree\nOne page · one in n", "One page covers every fixed degree",
                  "One short argument shows that every fixed-degree list of polynomial rejection tests hits the same one-in-n limit on these puzzles.",
                  "The proof covers every fixed prime and degree in one stroke. Reversing which test result counts as rejection changes the problem.", "Punctured phase · Θₚ,ᴰ(1/n) on linear-size 3-CNFs", LANDMARK),
            Piece("56X-code", "iso:subquad_sec", "code", 170, 20, "Hide a solution’s trail", "Keep the hidden choices private",
                  "A code hides a constant fraction of records even from someone who knows a full solution and chooses what to inspect next.",
                  "Dropped clauses from quadratic to t^(1+ε); 58X reached t log³ t and 59X hit optimal linear O(t).", "Schur-square AG codes · O_ε(t^(1+ε)) clauses"),
            Piece("56X-depth", "iso:ac0p_2dm3", "code play", 119, 28, "Three layers\n1/5 → 1/3", "A different filter for every candidate",
                  "Even if each candidate gets its own shallow circuit, the chance of isolating a winner shrinks. For three layers, the exponent improves from a fifth to a third.",
                  "59X beats 1/3 under forest structure; uncapped depth two still sits at one third.", "AC⁰[p] · d ≥ 3 · n^(−1/(2d−3)+o(1))"),
            Piece("56X", "iso:demorgan_2", "wave code", 174, 26, "Bigger filters · near n²", "Much bigger formulas still miss",
                  "Even an AND/OR formula with nearly n² leaves fails with polynomially small success on some puzzles.",
                  "58X broke past n² to n³ AND added arbitrary two-input gates (at 1/log n).", "De Morgan · n^(2−ε) leaves · polynomially small success"),
            Piece("58X-sec", "iso:log3_sec", "code", 168, 24, "Hide trail · t log³ t",
                  "Near-linear clauses hide a full solution", "Ordinary Reed–Solomon codes plus a rank-1 lift hid a constant fraction of records adaptively in O(t log³ t) clauses while preserving every old solution.",
                  "59X removes the last log³ t factor to reach optimal linear Θ(t) clauses.", "O(t log³ t) clauses · count-capped AC⁰[p] 1/(2d−4)", also="58X:iso:count_half"),
            Piece("58X", "iso:b2_n2_dm3", "code wave", 174, 29, "n³ DM & n² any gates",
                  "Much bigger formulas—even with XOR—still fail", "On linear-clause 3-CNFs, unrestricted n^(3−ε) De Morgan and n^(2−ε) full-basis B₂ formulas achieve at most O_ε(1/log n) isolation (polynomial decay under a count cap).",
                  "59X proves 1/log n is exact for small-intersection table relaxations and breaks the count cap via forest structure.", "n^(3−ε) DM & n^(2−ε) B₂ at O_ε(1/log n)"),
            Piece("59X-for", "iso:forest_comp", "code wave", 119, 46, "Forest structure\nexp counts, >⅓",
                  "Forest components beat count caps & push depth-2 past 1/3", "When retained sets have at most t^(β+o(1)) connected components in a fixed forest, exponentially many distinct positive counts are allowed yet polynomial decay holds for n³ DM / n² B₂ formulas AND depth-2/3 AC⁰[p] hits 1/(2+β/2) > 1/3 (for β<2).",
                  "Also pins the exact Θ(1/log n) ceiling of small-intersection table relaxations across all levels simultaneously.", "Forest exp counts · depth-2 1/(2+β/2) · table ceiling Θ(1/log n)", also="59X:table_log:excluded"),
            Piece("59X", "iso_lin_sec:all", "code", 182, 54, "Optimal O(t) clauses\nfull-witness privacy",
                  "Linear O(t) clauses hide a full witness adaptively", "Using Li's multiplicative-code theorem (2612.16305v1) with a sparse dual-verifying basis achieves optimal linear Θ(t) variables and clauses for constant-fraction adaptive full-witness privacy, preserving every old witness bit-for-bit across upgrades.",
                  "Closes the clause-overhead race completely (t² → t^(1+ε) → t log³ t → optimal Θ(t)) and combines directly with 55X's sharp Θ(1/n) rejection-list bound.", "Linear Θ(t) clauses & vars · Li Thm 1.3 · bit-for-bit preservation", LANDMARK, also="59X:bulk_conj:excluded"),
        ),
        Gap("X-top", "59X", "Connect picking one\nto solving any puzzle", "Link isolation to solving the puzzle",
            "Extend these limits to general efficient readers, then prove that an efficient solver would give a reader that breaks the limit.",
            "Picking one solution with a weak filter and deciding whether a solution exists are different tasks. The bridge is missing.", "General isolation lower bound + solver transfer needed"),
        (
            Gap("X-poly", "59X-for", "Beyond\ntable tests", "Use formula syntax past the Θ(1/log n) table ceiling",
                "59X proved small-intersection relaxations of 58X's table distributions have exact value Θ(1/log n) across all levels. Uncapped polynomial decay for n^(3−ε) DM / n^(2−ε) B₂ must exploit formula structure beyond local table moments.",
                "Retires purely moment-based inference from 58X's table bounds.", "59X table_log · syntax past Θ(1/log n) table ceiling", "table_log"),
            Gap("X-two", "56X-depth", "Beat ⅓\nuncapped", "Beat 1/3 at depth 2 past the bulk-conjunction wall",
                "59X showed literal conjunctions already hit inverse-polylog on the shortened 56X ordered XOR-of-majorities distribution, while forest structure beats 1/3. A new hard distribution is needed for uncapped depth-2 AC⁰[p] > 1/3.",
                "Rules out the shortened 56X bulk distribution for uncapped depth-2 improvements.", "59X bulk_conj · new distribution for uncapped depth-2 > 1/3", "bulk_conj"),
        )),
    "I": Tower(
        "Mod-6 Circuits", "Count by five using gates that count by six",
        "46 tables · with CQW", "An outside theorem held up the first version",
        "The original local proof used a rank theorem by Cao, Qi and Wang. Its 46 cases are our comparison point. The other 18 have two different kinds of switch in the final rule.",
        "We can now recover the same cases without that particular theorem.",
        "CQW Thm 3.1(5) · 42I L60, L162 · IP₅ depth 3",
        (
            Piece("39I", "ip:rows", "rank", 184, 30, "Limit the bottom row", "A mismatch between five and six",
                  "With only a linear supply of different first-layer sums, counting by six needs an enormous middle layer to recognize multiples of five.",
                  "The next examples drop the limit on the supply of tests for a different task.", "MOD₅ vs. MOD₆ ∘ AND ∘ MOD₆ · M = O(n)", FOUNDATION),
            Piece("41I", "ip:single", "rank", 147, 31, "Three layers", "Unlimited tests, one final rule",
                  "Using an outside rank theorem, even unlimited first-layer tests cannot save a three-layer circuit with a single final residue test on the new problem.",
                  "The new task counts positions where two input strings both have a one, modulo five.", "IP₅ · 2^Ω(√m) middle ANDs · CQW", FOUNDATION),
            Piece("42I", "ip:chain.cqw", "rank sample", 180, 35, "A fourth layer", "Add another layer and keep the cost",
                  "The lower bound survives particular four-layer arrangements. At three layers it covers 46 of the 64 possible final rules, including two trivial cases.",
                  "This establishes the comparison set under the outside rank theorem.", "Structured depth 4 · 2^Ω(√m) inner ANDs · CQW", FOUNDATION),
        ), (
            Piece("47I", "rank:exact", "rank", 161, 30, "Exact patterns", "An exact answer needs many patterns",
                  "Two ways of doing arithmetic both need many independent patterns to describe the exact answer.",
                  "A small decision tree developed here was also used to decode products in Modular Proofs.", "Both exact native ranks Ω(m²/log m)", PAST),
            Piece("48I", "rank:constant", "rank", 178, 29, "Allow a few errors", "A little error still leaves structure",
                  "Even an answer that is wrong one time in a hundred still needs many independent patterns, assuming the outside theorem.",
                  "This counts patterns. A single circuit gate may generate many of them.", "CQW · both native ranks Ω(N log N) at error 1/100"),
            Piece("49I", "eq:superlinear", "code rank", 153, 33, "Test the holdouts", "A partial result for the stubborn 18",
                  "We can force more than a linear number of terms when binary tests are equality checks and the allowed error shrinks.",
                  "Those extra restrictions keep all 18 outside the main count.", "CQW · equality terms · Ωₐ(N log log N) at error N⁻ᵃ"),
            Piece("50I-peg", "ip:chain.geometry", "rank", 90, 36, "46 of 64\nrules", "One family of final rules",
                  "The two rows of the final truth table must fit inside one another. Eighteen tables allow switches both ways.",
                  "Two of the 46 covered tables are constants, so their implications are vacuous.", "46 nested · 18 mixed", PEG),
            Piece("50I", "ip:chain.geometry", "wave rank", 184, 53, "Same 46, one fewer\nassumption", "The same result with fewer assumptions",
                  "The same 46 cases now follow directly from earlier results about waves and rectangles. The proof no longer depends on the Cao–Qi–Wang theorem.",
                  "Coverage stays put. The argument is less dependent on outside work, and its shift decoder found a new use in Witness Isolation.", "CQW-free · IP₅ · 2^Ω(√N) terms at error ≤ 1/10−γ", LANDMARK),
        ),
        Gap("I-top", "50I", "Handle all depths,\nthen general circuits", "Move beyond a handful of layers",
            "Show that counting by six fails at every fixed depth, then develop a different hard problem and argument for arbitrary circuits.",
            "The present task itself has an efficient algorithm. Even closing all 64 cases would leave a huge gap to P ≠ NP.", "General AC⁰[6] open · IP₅ ∈ P"),
        (Gap("I-tables", "50I-peg", "Close the\nlast 18", "Cover the last 18 final rules",
             "Allow switches in both directions while keeping arbitrary bottom tests and the same error allowance.",
             "We need to count actual gates. One gate can look expensive when measured only by its patterns.", "18 mixed tables · target 2^Ω(√N) ANDs at error 1/100"),)),
}

# Assign cards to the right result when a seam contains several experiments.
# Direction and level of evidence always come from join, never from a color.
CARD_RESULT = {
    "52X.pivot": "52X-rank",
    "56F.codes": "56F-read", "56F.partial": "56F-read",
    "56F.clips": "56F-clips", "56F.blocks": "56F-clips", "56F.light": "56F-clips",
    "56W.split": "56W-orders",
    "56S.loads": "56S-drop", "56S.local": "56S-drop",
}
RECEIPTS = HERE.parent / "round51_e_cross_track_composition_graph" / "receipts.txt"


def bridges(pieces):
    """Keep reported uses, adaptations and proposals distinct. Never import STOP."""
    for line in RECEIPTS.read_text(encoding="utf-8").splitlines():
        if not line or line.startswith("#"):
            continue
        route, note, limit = map(str.strip, line.split("|"))
        kind, donor, receiver = route.split()
        a, b = (CARD_RESULT.get(card, card.split(".")[0]) for card in (donor, receiver))
        if kind not in {"USED", "PORT", "TRY"} or a not in pieces or b not in pieces:
            continue
        if pieces[a].seam[-1] != pieces[b].seam[-1]:
            yield dict(kind=kind, a=a, b=b, route=route, detail=f"{note} · {limit}")


def evidence_rows(board):
    facts = [*EARLY, *(f for f, _ in board.changes)]
    return {f"{f.seam}:{f.key}:{f.result}": f for f in facts}


def observations(board):
    rows = evidence_rows(board)
    if tuple(TOWERS) != (*ACTIVE, "I"):
        raise ValueError("incomplete stack roster")
    for lane, tower in TOWERS.items():
        for p in tower.base + tower.rise:
            f = rows.get(f"{p.seam}:{p.evidence}")
            if not f or f.key not in LANES[lane].targets | LANES[lane].walls or (p.also and p.also not in rows):
                raise ValueError(f"missing stack source {p.id} {p.evidence}")
            yield p, f
