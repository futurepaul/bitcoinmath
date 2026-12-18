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
            Piece("53F", "univ:all", "play", 186, 46, "Every size · ½k", "One guarantee for every table size",
                  "Choose one random lookup rule. With high probability, no matter how many rows we ask it to handle, finding a disagreement costs at least half an extra row of information, up to a small loss.",
                  "Earlier guarantees weakened as the number of rows grew. This one never runs out.", "All m ≥ 1 · gain ≥ max(k−log m, k/2)−O(√k)", PAST),
            Piece("54F", "univ:walsh_tilt", "wave", 157, 27, "Hide the label", "A peek gives nothing away",
                  "We can rebalance the inputs so that reading slightly less than half a row reveals nothing about its label.",
                  "Two thirds becomes possible with a reading rule. Counting partitions alone stalls at half.", "Mixed reads · gain 2k/3−O(√k)"),
            Piece("55F", "univ_gt_half:all", "sample wave", 174, 39, "Past half · 0.502k", "A small gain breaks a hard ceiling",
                  "By charging the cost of computing answers, we pushed the guarantee past one half for every row count.",
                  "The tiny extra 0.002 matters because a whole class of counting arguments provably stops at 0.5.", "All m · log T ≥ m+0.502k−O(√k)", LANDMARK),
            Piece("56F-clips", "formula:avg_inf", "wave vc", 166, 26, "Check two inputs", "Test the lookup twice",
                  "A formula can be sensitive to many input changes at a few exceptional addresses. Two checks still expose its cost if the average sensitivity stays low.",
                  "This is another way past the classical benchmark under restrictions. We still need short certificates at the relevant inputs.", "B₂ · influence ≤ √N on average · Ω(N²/√(k log k)) for B = Θ(N), d = O(1)"),
            Piece("56F-read", "formula:read_h", "vc", 185, 40, "Copies alone cost extra", "Repeated reads now pay automatically",
                  "For an explicit lookup task, the formula can use any two-input gate. If each data bit appears in at most h pieces, the size bound follows without extra certificates.",
                  "For fixed h this beats the classical near-quadratic benchmark. The unrestricted formula question remains open.", "B₂ · Ω(N^(2+1/h)/(hk⁵)) · payload read-h", LANDMARK),
            Piece("56F-peg", "univ_3fifths:all", "wave", 94, 37, "AND + OR\naddresses",
                  "How the address is built matters", "The three-fifths argument needs address trees built from AND, OR and negated inputs.",
                  "The game itself allows unrestricted row reads. The separate limited-copy result below allows arbitrary two-input gates.", "De Morgan addresses · 56F L24", PEG),
            Piece("56F", "univ_3fifths:all", "wave sample", 119, 62, "Three fifths\n+ 3k/5",
                  "Three fifths of an extra row, every time", "To find where two lookups disagree, even the best strategy typically pays an extra three fifths of a row, up to a small loss. The same random rule works for every row count.",
                  "The old all-size guarantee was barely over half. We still need a rule that works for general formulas.", "All m ≥ 1 · log T ≥ m + 3k/5 − O(√k)", LANDMARK),
        ),
        Gap("F-top", "56F-read", "Prove every shortcut\nfails on one NP task", "Find a task no small circuit can solve",
            "First make repeated work costly for general formulas. Then show that even circuits that share every intermediate answer cannot solve one explicit, easily checked task with polynomial size.",
            "That last step would separate P from NP. A formula bound alone leaves sharing wide open.", "General KRW → new circuit argument needed · NP ⊄ P/poly would suffice"),
        (
            Gap("F-cost", "56F", "Reach\ntwo thirds", "Can we keep two thirds of a row?",
                "The present estimate loses ground when it pays for the worst possible parity pattern. Find a way to avoid that charge.",
                "The stronger result with a special reading rule gives a target for the unrestricted game.", "Remove √H loss · aim for m + 2k/3"),
            Gap("F-xor", "56F-peg", "Allow\nXOR", "Let the address use any gate",
                "Allow a single operation to test whether two bits differ, even deep inside the address tree.",
                "A parity shortcut can spoil the estimate that keeps the current proof small.", "De Morgan → B₂ address computations"),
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
            Piece("49N", "sp:range", "core", 168, 30, "Sweep the choices", "Clear away failed choices in batches",
                  "A sweep inspired by Park and Pham lets one of two comparisons be completely free while limiting the range of the other.",
                  "The next proof keeps the sweep and drops that last range limit.", "Stored SP and semantic R(CP) · q^Ω(q) with range cap", PAST),
            Piece("50N", "sp:all", "core vc", 190, 55, "Two tests, any reuse\nExponential cost", "Two saved comparisons force a huge proof",
                  "A branching proof that stores two comparisons needs exponentially many steps on our examples. It can reuse branches freely and choose any coefficients.",
                  "This settles the two-comparison storage model. Arbitrary deductions based on meaning can still evade it.", "Width-2 stored-context DAG SP · q^Ω(q)", LANDMARK),
            Piece("52N", "sp:width3_up", "play core", 158, 29, "A third test", "Save a third comparison",
                  "The bound survives a third saved test when simple forced choices can expose the contradiction at the end of a path.",
                  "The end-of-path rule replaces the old two-test limit.", "Width-3 stored DAG SP · unit propagation"),
            Piece("53N", "rcp:scc", "core play", 153, 26, "Replay cycles", "Long loops of implications can be replayed",
                  "Trace how each forced choice leads to the next. The method can now follow cycles of any length.",
                  "This resolves a small loop that stopped the earlier replay argument.", "Width-2 semantic R(CP) · SCC replay"),
            Piece("54N", "rcp:sep_reuse", "play", 176, 28, "Split the proof", "Cut a huge proof into manageable halves",
                  "We can handle arbitrarily many paths if each half connects to the other through a small boundary.",
                  "A bound on the boundary replaces a bound on the number of times a step is used.", "Separator width O(q^β) · L > q^((a−2−β−ε)k)"),
            Piece("55N", "rcp:ent_union", "vc play", 118, 41, "Count entry\npatterns", "Count ways in, even across a wide boundary",
                  "A proof can have many entrances. What matters here is how many different combinations of entrances it can activate.",
                  "This removes the narrow-boundary requirement for two-test semantic proofs.", "Entrance-union VC ≤ q^β · N > q^((a−3−β−ε)k)"),
            Piece("56N-peg", "sp:arb_width", "vc", 85, 29, "Pattern cap", "One limit on possible patterns",
                  "The argument limits how many rows can realize every possible pattern of forced answers at a split.",
                  "Optional answers are free. Removing this limit is a major open step.", "Partial shattering h = ⌊q^β⌋", PEG),
            Piece("56N", "sp:arb_width", "vc core", 181, 50, "Any number of tests", "Save as many comparisons as you like",
                  "The branching proof can now keep an arbitrarily wide set of tests together. It still needs enormous size when the forced patterns stay simple.",
                  "Width is gone from the assumptions. The pattern cap under this block is doing real work.", "Stored DAG SP · L > q^((a−4−β−ε)k)", LANDMARK),
        ),
        Gap("N-top", "56N", "Rule out short proofs\nin every system", "From one proof language to all of them",
            "Handle unrestricted branching and deduction, then find an argument that rules out a polynomial bound for every efficient proof system for tautologies.",
            "The universal statement would give NP ≠ coNP. Even a complete result for one geometric system would leave that leap.", "All Cook–Reckhow systems → NP ≠ coNP ⇒ P ≠ NP"),
        (
            Gap("N-cap", "56N-peg", "Lift the\ncap", "Remove the pattern limit",
                "Make the size argument survive a split that allows every possible pattern on many rows.",
                "This would extend the arbitrary-width result to much freer branching.", "Drop partial shattering cap h"),
            Gap("N-reuse", "55N", "Force\nnew steps", "Make branches spend distinct steps",
                "A tiny graph can imitate a vast branching tree by recycling the same steps. Use the obligation to finish every proof path to rule this out.",
                "Counting branches alone has a known counterexample.", "56N (13) · O(t) vertices can serve (T+1)^t leaves", "branch_cnt"),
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
            Piece("52S", "frege:all", "play", 188, 51, "Written proofs at\nevery fixed depth", "Break through the two-layer limit",
                  "For the first time in this series, even unrestricted mixed-prime proofs at any fixed depth of three or more must write more than a linear amount.",
                  "The result counts every written copy. Proofs can save space by sharing repeated expressions.", "AC⁰[6]-Frege · Ω((n/log n)^(1+2/(2h−3))) · h ≥ 3", LANDMARK),
            Piece("53S", "frege_dag:all", "play", 164, 39, "Count shared work", "Pay for a shared expression just once",
                  "Proofs can now reuse expressions as often as they like. Even counting only distinct gates and incoming wires, the cost still grows faster than linearly.",
                  "The earlier written-size argument could count the same work many times.", "Shared formula DAG · Ω(B^(3/2)) at depth 3", PAST),
            Piece("54S", "frege_replay:all", "sample play", 179, 29, "Beat the old limit", "Replay beats a fixed checklist",
                  "Choosing which parts to revisit as the proof unfolds improves all three measures of proof size.",
                  "A family of examples had blocked strategies that decide everything to inspect in advance.", "Past Davenport · depth-3 written exponent 5/3 → 57/34"),
            Piece("55S", "frege_replay:prop_quota", "play sample", 161, 36, "Pay by group size", "Give larger groups a bigger budget",
                  "Sharing the available checks in proportion to group size raises the cost of even the most economical proofs.",
                  "Written size and shared size both improve at every fixed depth of three or more.", "Depth 3 · written 32/19 · shared 38/25 · edits 19/14"),
            Piece("56S-drop", "lines:pair_drop", "sample core", 119, 42, "Track paired\nlosses", "Two losses can share a cause",
                  "In a separate proof system, sampling pairs lets a large class of steps drop out of the bill entirely.",
                  "The line count beats quadratic if the remaining simultaneous losses stay small.", "Res(MOD₆) · N(b^(7/4)√L + R) = Ω(b⁴)"),
            Piece("56S-peg", "frege_replay:pure_lines", "play", 88, 32, "Edit cap", "Distant edits need a budget",
                  "The proof can change paired terms freely, but it can only reach so many other edited children at once.",
                  "This is the extra condition behind the pure line count above.", "Nonlocal edited-child purchase cap · 56S L15–19", PEG),
            Piece("56S", "frege_replay:pure_lines", "play sample", 175, 48, "Count lines alone", "Even short lines have to be numerous",
                  "For three layers, the proof needs more than a linear number of lines even when we stop charging for each written symbol. The limit on distant edits still applies.",
                  "We can finally separate the number of steps from the amount written inside them in this setting.", "Depth-3 lines or distinct gates · Ω((B/L)^(3/2))", LANDMARK),
        ),
        Gap("S-top", "56S", "Outgrow every\nefficient proof system", "Can any proof language stay short?",
            "First push modular proofs beyond every fixed polynomial. Then find a reason every efficient proof checker must sometimes need a very long proof.",
            "This second step would give NP ≠ coNP. Changing the proof language could still defeat every bound here.", "No polynomially bounded propositional proof system ⇒ NP ≠ coNP"),
        (
            Gap("S-edits", "56S-peg", "Free all\nedits", "Let edits reach anywhere",
                "Find a way to handle distant edits without paying for each one separately.",
                "Then the depth-three count could stand on its own for unrestricted proofs.", "Remove the nonlocal purchase cap"),
            Gap("S-drops", "56S-drop", "Limit joint\nlosses", "Limit how much a shared step can erase",
                "Several parts of a proof can hide their work in a single shared companion. Bound how much can disappear at once.",
                "This could push the general line count above quadratic without an extra assumption.", "Bound ρ or R · target ω(n²) in Res(MOD₆)"),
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
            Piece("52W", "thr:local_pred", "sample rank", 183, 39, "Free final weights", "Choose every final weight freely",
                  "We can count exactly with roughly n²·⁷⁵ dense voters when local predictions pass a check. A separate test reaches n²·⁹ influential middle gates in three layers.",
                  "Both counts go above the 2.5 benchmark in structured cases. Completely arbitrary voters remain open.", "#SAT · n^(11/4) regular LTFs · depth-3 J₂ at n^2.9", PAST),
            Piece("53W", "thr:quad_d3", "rank", 149, 27, "Every move hurts", "Even a tiny move changes many votes",
                  "We found a family in which any change of input flips at least three eighths of the gates.",
                  "This rules out seeking a quick count just by changing a few votes at a time.", "Shifted quadratic gates · M = ⌊n^2.9⌋ · ≥ 3M/8 flips"),
            Piece("54W", "thr:all_move_cnt", "wave", 181, 36, "Count them exactly", "Count the whole unstable family exactly",
                  "Even though every input change flips many votes, a short table of wave patterns gives exact joint counts for the whole family.",
                  "Instability blocks the old shortcut. It does not make counting inherently hard.", "Joint #SAT · n^2.9 all-move bank · O(n) Walsh lookups", LANDMARK),
            Piece("55W", "thr:cert_margin", "wave rank", 168, 32, "Keep only the verdict", "The winner is easier than the score",
                  "A full numerical score can be very hard to compress. A much simpler approximation can still get the final yes or no right most of the time.",
                  "This bypasses the earlier obstacle for raw scores on the same random family of voters.", "Approximate decision rank O(n²) · M = ⌊n^(11/4)⌋"),
            Piece("56W-orders", "thr:priv_ord", "rank", 171, 25, "Read in any order", "Each reader can choose its own order",
                  "We can estimate agreement faster than exhaustive search even when different programs read the inputs in completely different orders.",
                  "This covers short products of programs. An explicit cubic function remains hard for this class.", "Logarithmic product length · 2^(n−Ω(n^(7/8)))"),
            Piece("56W-rank", "l2_rank_d3:excluded", "rank", 118, 38, "Parity resists\nevery split", "The last bit defeats every balanced split",
                  "Ask whether the vote total is odd. Even a huge low-rank approximation misses almost all the signal, however we divide the input into two balanced parts.",
                  "The obstacle holds for three layers. A single threshold at the top could behave differently.", "Depth 3 · L² error squared ≥ 1−o(1) at rank 2^((1−ε)s)"),
            Piece("56W-peg", "thr:central_ltf", "wave", 94, 34, "Preset\nweights", "Choose the allowed weights first",
                  "For the fastest guarantee the weights are fixed in advance. A slower version allows later choices within preselected low-dimensional spaces.",
                  "Choosing any possible weights after seeing the voters is still open.", "Fixed weights or 2^t prescribed p-dimensional subspaces", PEG),
            Piece("56W", "thr:central_ltf", "wave rank", 183, 43, "Fast estimates,\neven at a tie", "A fast estimate even at a tie",
                  "For a random collection of dense majority gates, we can estimate how often two votes disagree at every cutoff, even right in the middle.",
                  "The fastest version takes quasipolynomial time with preselected weights. It needs no promise that votes stay away from a tie.", "Pair CAPP · θ = Mμ included · subspaces cost 2^(n^(1/2+o(1)))", LANDMARK),
        ),
        Gap("W-top", "56W", "Turn counting into\na hard NP problem", "Make fast counting rule out all small circuits",
            "Extend the speedup to much richer circuits and turn it into a task in NP that no polynomial-size circuit can solve.",
            "The current transfers cover particular circuit classes. Getting the right hard problem and removing those limits are both big gaps.", "Beyond TC⁰ and E^NP transfers · target NP ⊄ P/poly"),
        (
            Gap("W-free", "56W-peg", "Any\nweights", "Pick weights after seeing all the voters",
                "Allow every combination of real weights, even one designed around this exact collection of voters.",
                "Preselected small spaces cover only a sliver of that freedom.", "Prescribed p-dimensional subspaces → all ℝᴹ"),
            Gap("W-depth", "56W-rank", "Two\nlayers?", "Does the same obstacle survive one layer less?",
                "Replace the final parity test with one weighted vote. Can every balanced split still be hard to approximate?",
                "The answer would tell us whether compression is worth pursuing for these simpler circuits.", "Depth-2 THR∘THR · superpolynomial all-split L² rank?"),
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
            Piece("53X", "iso:quad_3cnf", "code rank", 180, 35, "Pairs · one in n", "Even looking at pairs barely helps",
                  "On short puzzles made of three-variable clauses, filters using quadratic rejection tests can isolate one solution only about once in n tries in the hardest case.",
                  "This is tight in order even counting the extra variables. A separate result for stronger readers adapts the Mod‑6 shift decoder.", "Linear 3-CNF · quadratic 𝔽ₚ rejection · Θ(1/n)", PAST, also="53X:iso:stronger"),
            Piece("54X", "iso:cubic_3cnf", "code", 155, 30, "Triples · one in n", "Triples do no better",
                  "Even filters that multiply three variables at a time hit the same limit. The proof works for every fixed prime, including two and three.",
                  "A separate test for formulas counts how often changing one input flips the answer. The Formula Towers lane could try that idea.", "Cubic rejection Θ(1/n) · De Morgan n^(4/3−ε)", also="54X:iso:demorgan_43"),
            Piece("55X", "iso_deg_d:all", "code core", 189, 63, "Every fixed degree\nOne page · one in n", "One page covers every fixed degree",
                  "One short argument shows that every fixed-degree list of polynomial rejection tests hits the same one-in-n limit on these puzzles.",
                  "The proof covers every fixed prime and degree in one stroke. Reversing which test result counts as rejection changes the problem.", "Punctured phase · Θₚ,ᴰ(1/n) on linear-size 3-CNFs", LANDMARK),
            Piece("56X-code", "iso:subquad_sec", "code", 170, 36, "Hide a solution’s trail", "Keep the hidden choices private",
                  "A code hides a constant fraction of records even from someone who knows a full solution and chooses what to inspect next.",
                  "The puzzle now needs only slightly more than a linear number of clauses instead of a quadratic number.", "Schur-square AG codes · O_ε(t^(1+ε)) clauses"),
            Piece("56X-depth", "iso:ac0p_2dm3", "code play", 119, 45, "Three layers\n1/5 → 1/3", "A different filter for every candidate",
                  "Even if each candidate gets its own shallow circuit, the chance of isolating a winner shrinks. For three layers, the exponent improves from a fifth to a third.",
                  "Two layers are stuck at the same one-third exponent.", "AC⁰[p] · d ≥ 3 · n^(−1/(2d−3)+o(1))"),
            Piece("56X", "iso:demorgan_2", "wave code", 117, 53, "Bigger filters\nnear n²", "Much bigger formulas still miss",
                  "Even a formula with nearly the square of the number of variables in leaves fails reliably on some puzzles. It can use AND, OR and negated inputs.",
                  "The old size exponent was 1.5. Allowing every kind of two-input gate is still a challenge.", "De Morgan · n^(2−ε) leaves · polynomially small success", LANDMARK),
        ),
        Gap("X-top", "56X", "Connect picking one\nto solving any puzzle", "Link isolation to solving the puzzle",
            "Extend these limits to general efficient readers, then prove that an efficient solver would give a reader that breaks the limit.",
            "Picking one solution with a weak filter and deciding whether a solution exists are different tasks. The bridge is missing.", "General isolation lower bound + solver transfer needed"),
        (
            Gap("X-gates", "56X", "Any\ngates", "Allow every two-input gate",
                "Show that even a formula using shortcuts like XOR needs more than a linear number of leaves to isolate reliably.",
                "The current argument depends on how AND and OR shrink when some inputs are fixed.", "Superlinear full-basis B₂ isolation"),
            Gap("X-two", "56X-depth", "Beat ⅓\nat two", "Make two layers fall below the one-third limit",
                "Find puzzles where a two-layer reader’s chance of picking exactly one solution shrinks faster than the inverse cube root.",
                "A matching improvement for long lists of zero tests is also missing.", "Depth-2 AC⁰[p] · seek exponent > 1/3"),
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
