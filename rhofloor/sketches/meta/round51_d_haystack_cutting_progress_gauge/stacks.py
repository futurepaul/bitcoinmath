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
            Piece("53F", "univ:all", "play", 186, 12, "Every size · ½k", "One guarantee for every table size",
                  "Choose one random lookup rule. With high probability, no matter how many rows we ask it to handle, finding a disagreement costs at least half an extra row of information, up to a small loss.",
                  "Earlier guarantees weakened as the number of rows grew. This one never runs out.", "All m ≥ 1 · gain ≥ max(k−log m, k/2)−O(√k)", PAST),
            Piece("54F", "univ:walsh_tilt", "wave", 157, 11, "Hide the label", "A peek gives nothing away",
                  "We can rebalance the inputs so that reading slightly less than half a row reveals nothing about its label.",
                  "Two thirds becomes possible with a reading rule. Counting partitions alone stalls at half.", "Mixed reads · gain 2k/3−O(√k)"),
            Piece("55F", "univ_gt_half:all", "sample wave", 174, 12, "Past half · 0.502k", "A small gain breaks a hard ceiling",
                  "By charging the cost of computing answers, we pushed the guarantee past one half for every row count.",
                  "The tiny extra 0.002 matters because a whole class of counting arguments provably stops at 0.5.", "All m · log T ≥ m+0.502k−O(√k)", LANDMARK),
            Piece("56F-clips", "formula:avg_inf", "wave vc", 166, 11, "Check two inputs", "Test the lookup twice",
                  "A formula can be sensitive to many input changes at a few exceptional addresses. Two checks still expose its cost if the average sensitivity stays low.",
                  "58F–60F dropped sensitivity caps and absorbed dense parities.", "B₂ · influence ≤ √N on average · Ω(N²/√(k log k))"),
            Piece("56F-read", "formula:read_h", "vc", 185, 12, "Copies alone cost extra", "Repeated reads now pay automatically",
                  "For an explicit lookup task, the formula can use any two-input gate. If each data bit appears in at most h pieces, the size bound follows without extra certificates.",
                  "For fixed h this beats the classical near-quadratic benchmark. 58F relaxed it to average read.", "B₂ · Ω(N^(2+1/h)/(hk⁵)) · payload read-h", LANDMARK),
            Piece("56F-peg", "univ_3fifths:all", "wave", 94, 20, "Address\ngates",
                  "How the address is built matters", "60F allows ⌊N^(1/16)⌋ disjoint affine subtrees per test, including XOR paths spanning an entire piece.",
                  "Dropping the projection/disjointness cap gives full unrestricted B₂ address trees.", "Up to N^(1/16) disjoint affine subtrees (60F)", PEG),
            Piece("56F", "univ_3fifths:all", "wave sample", 174, 12, "Three fifths · +3k/5",
                  "Three fifths of an extra row, every time", "To find where two lookups disagree, even the best strategy typically pays an extra three fifths of a row, up to a small loss, for every row count.",
                  "Jumped all the way from 0.502k to 0.6k using both-signs cancellation and empirical domination.", "All m ≥ 1 · log T ≥ m + 3k/5 − O(√k)"),
            Piece("58F-noinf", "formula:no_inf_cap", "sample wave", 168, 12, "Avg. read & zero inf. cap",
                  "Drop the sensitivity cap & relax read limits", "Point-centered resampling removed the uniform sensitivity limit from two-test lookup recovery, while discrete convexity extended the automatic bound to average read h.",
                  "59F–60F went further to freezing-free Ω(N^(9/4)/k⁵) accommodating dense parities.", "B₂ · no influence cap · avg-read h Ω(N^(2+1/h)/k⁵)", also="58F:formula:avg_read"),
            Piece("58F", "univ_gt_3fifths:all", "wave sample", 178, 12, "Past 3/5 · +0.616k",
                  "Breaking three fifths for every table size", "Transferring heavy rows before differentiating and averaging thresholds continuously lifted the all-m guarantee from 0.6k to 0.6162k.",
                  "59F–60F climbed further past the two-threshold ceiling to 0.6222k.", "All m ≥ 1 · log T ≥ m + (11−√13)/12·k − O(√k)"),
            Piece("59F-b2", "formula:avg_approx", "wave sample", 166, 12, "No freezing · N^(2+1/8)",
                  "Average approximation beats N^(2+1/8) without freezing", "Average d-junta approximation under arbitrary common payload recoding replaced pointwise fiber certificates, giving Ω(N^(2+1/8)) without freezing.",
                  "60F upgraded this directly to Ω(N^(9/4)/k⁵) accommodating 59F's dense-parity obstruction.", "B₂ · average approx · Ω(N^(2+1/8)) without freezing"),
            Piece("59F", "univ_06212:all", "wave sample", 174, 12, "Two thresholds · +0.6212k",
                  "Two thresholds reached 0.6212k & pinned that ceiling", "Pinned the exact two-threshold continuum optimum inside [0.62120, 0.62121).",
                  "60F broke past this ceiling via separate empirical repricing.", "All m ≥ 1 · log T ≥ m + 1553/2500·k − O(√k)", also="59F:univ_06212:poly_xor"),
            Piece("60F-b2", "formula:dense_mask", "wave sample", 168, 11, "Dense masks · N^(9/4)",
                  "Accommodate dense parities & jump to N^(9/4)", "Replaces pure d-juntas by d-juntas XORed with address-degree-≤k/16 polynomials carrying arbitrary full-payload coefficients—absorbing 59F's dense-parity obstruction and pushing freezing-free B₂ to Ω(N^(9/4)/k⁵).",
                  "Directly neutralizes the permutation-invariant dense-parity wall from Round 59.", "B₂ · freezing-free Ω(N^(9/4)/k⁵) with dense payload masks"),
            Piece("60F", "univ_06222:all", "wave sample", 119, 13, "Past 0.621 · +0.6222k",
                  "Separate empirical charging breaks the 0.62121 ceiling", "Keeping actual samples through Cauchy and re-pricing singleton averages with distinct row dictionaries breaks 59F's two-threshold wall to 0.6222k for all m ≥ 1, while allowing N^(1/16) disjoint affine subtrees per test.",
                  "62L-D pinned 60F's ceiling at 0.622474; 63F broke past it via direct empirical retention.", "All m ≥ 1 · log T ≥ m + 3111/5000·k − O(√k)", also="60F:univ_06222:affine_sub"),
            Piece("63F-b2", "formula:whole_row", "wave sample", 168, 11, "k/10 whole rows · N^(9/4)",
                  "Row-block coding absorbs k/10 entire rows & half-row blocks", "Extends the freezing-free Ω(N^(9/4)/k⁵) explicit B₂ selector to arbitrary dense additive masks on any sets of up to k/10 entire rows, O(log k) overlapping half-row blocks, and short-description masks.",
                  "Adapts 60W's box-coloring idea directly into explicit full-basis formula lower bounds.", "B₂ · freezing-free Ω(N^(9/4)/k⁵) · k/10 whole rows + blocks"),
            Piece("63F", "univ_062259:all", "wave sample", 119, 13, "Past 62L · +0.62259k",
                  "Direct empirical retention breaks Lean's 0.622474 ceiling", "Retaining the direct empirical bound breaks 62L-D's Lean-proved 0.622474 ceiling to m + 0.62258970k − O(√k) simultaneously for all m ≥ 1 (new ceiling 0.62258973) and allows ⌊N^(13/200)⌋ overlapping affine forms per test.",
                  "64F shattered this single-tuple ceiling by +0.020k using centered injective-anchor vector Bernstein.", "All m ≥ 1 · log T ≥ m + 0.62258970k − O(√k)", also="63F:univ_062259:overlap_aff"),
            Piece("64F-b2", "formula:mp_priv", "code sample", 168, 10, "Multiparty B₂ selector",
                  "Redesigned coded B₂ selector forces simultaneous recovery & privacy", "Constructs O(N²/k²) masks escaping 63F under every common payload recoding, defeated by a coded selector forcing any N²·2^√k formula to implement simultaneous cut recovery and adaptive multiparty privacy.",
                  "65F ported 64X's two-generator codes to boost probes to 0.618√k with o(N) advice.", "Escaping O(N²/k²) masks · simultaneous recovery + privacy selector"),
            Piece("64F", "univ_06426:all", "sample wave", 174, 11, "Vector Bernstein · +0.64263k",
                  "Centered injective-anchor vector Bernstein leaps +0.020k toward 2k/3!", "Centering signed sums over injective anchor tuples with randomized index separation and vector Bernstein concentration shatters 63F's 0.62259 single-tuple ceiling to log T ≥ m + 0.64262964k − O(√k) simultaneously for all m ≥ 1 with zero row-read restriction.",
                  "65F pushed to 0.6521k and 66F closed the summit at 2k/3.", "All m ≥ 1 · log T ≥ m + 0.64262964k − O(√k)"),
            Piece("65F-b2", "formula:mp_0618", "code sample", 168, 11, "0.618√k probes + o(N) advice",
                  "Two-generator B₂ selector boosts adaptive privacy to 0.618√k", "Ports 64X's self-contained two-generator binary codes into 65F's explicit B₂ selector, lifting adaptive privacy to ⌊((√5−1)/2)√k − 10⌈k^(1/4)⌉⌋ probes with any o(N) payload advice bits, plus a Loop 6 privacy-and-recovery-alone obstruction.",
                  "66F excluded this block-sharing obstruction via a wire-relation inequality.", "B₂ selector · 0.618√k adaptive probes + o(N) advice · 64X PORT"),
            Piece("65F", "univ_06521:all", "sample wave", 174, 11, "2nd sampling · +0.6521k",
                  "Rectangular sample lists + second sampling leap to m + 0.6521k!", "Sampling rectangular exceptional lists a second time before singleton contraction shatters 64F's 0.64263k converse by another +0.00947k to log T ≥ m + 6521/10000·k − O(√k) simultaneously for EVERY m ≥ 1 with zero row-read restriction.",
                  "66F closed the final 0.0145k gap to reach m + 2k/3!", "All m ≥ 1 · log T ≥ m + 0.6521k − O(√k)"),
            Piece("66F-b2", "formula:wire_rel", "code sample", 168, 11, "Wire-relation LB · no block share",
                  "Wire-relation local-failure sum excludes 65F block sharing & cancelling masks", "Proves a wire-relation local-failure inequality (18) on 65F's coded B₂ selector excluding block-sharing obstructions even with cancelling masks (1,048,576 cases verified; 65N transfer cleanly STOPs).",
                  "68F removed the description-length cap d under address spread and proved unconditional Ω(N²/log N) address leaves.", "B₂ wire-relation LB (18) · excludes cancelling masks · 65N STOP"),
            Piece("66F", "univ_twothirds:all", "sample wave", 174, 12, "SUMMIT: m + 2k/3! (Lean 67L-F)",
                  "SUMMIT REACHED: log T ≥ m + (2/3)k − O(√k) for ALL m ≥ 1!", "Pre-coloring all light indices BEFORE fixing differentiated rows J,K decouples empirical measures Λ_h from J,K so fresh-difference energies sum with Λ_h fixed—closing the entire 10-round climb (53F 0.5k → 66F 2k/3!) simultaneously for EVERY m ≥ 1 with zero row-read restriction (cemented in Round 67L-F Lean 4.36.0!).",
                  "68F cleared two 67L-F obstructions to hit conditional (3−δ)/4·k (9/13k at δ=3/13)!", "All m ≥ 1 · log T ≥ m + (2/3)k − O(√k) · DUAL-MODEL & LEAN"),
            Piece("68F-b2", "formula:addr_n2_log", "code sample", 119, 24, "Uncond. Ω(N²/log N)\nCap-free wire LB!",
                  "Unconditional Ω(N²/log N) B₂ address leaves + cap-free adaptive wire LB", "Proves an unconditional 2wk log₅(2^(N+1)−3) = Ω(N²/log N) address-leaf lower bound for explicit B₂ formulas (exact local skeleton factor 5, 21,009 Catalan×B₂ cases verified!) plus a cap-free adaptive wire inequality under address spread (live 66X.adaptkern PORT with joint transcript spread!).",
                  "Breaks 66F's description-length cap d under address spread.", "Uncond. Ω(N²/log N) addr. leaves · cap-free adaptive wire · 66X PORT"),
            Piece("68F", "univ_twothirds:tripod_9_13", "sample wave", 119, 28, "Signed triples!\n9/13k cond. gain",
                  "Signed triples + ordered trimming clear two 67L-F walls → (3−δ)/4·k!", "Keeping triple signs and trimming sample lists in decreasing copy-multiplicity order remove both 67L-F triple_charge and terminal obstructions without new hypotheses, giving log T ≥ m + (3−δ)/4·k − O(√k) (9/13k at δ=3/13, 3/4k at poly degree) under uniform clipped-cell row degree ≤ k^O(1) N^δ (general stays 2/3).",
                  "Pinpoints lowering general clipped-cell approximate row degree below δ=1/3 as the exact path past 2k/3!", "Signed triples + ordered trim · 9/13k at δ=3/13 · 3/4k poly deg", LANDMARK),
        ),
        Gap("F-top", "68F", "Prove every shortcut\nfails on one NP task", "Find a task no small circuit can solve",
            "First make repeated work costly for general formulas. Then show that even circuits that share every intermediate answer cannot solve one explicit, easily checked task with polynomial size.",
            "That last step would separate P from NP. A formula bound alone leaves sharing wide open.", "General KRW → new circuit argument needed · NP ⊄ P/poly would suffice"),
        (
            Gap("F-cost", "68F", "Row deg δ < 1/3\n→ uncond. > 2k/3", "Lower general clipped-cell row degree below δ=1/3 to beat 2k/3 unconditionally",
                "68F cleared two 67L-F obstructions via signed triples & ordered trimming, jumping to (3−δ)/4·k (9/13k at δ=3/13, 3/4k at poly degree). Lowering the general approximate row degree below δ=1/3 immediately breaks 2k/3 unconditionally!",
                "Sharp single-parameter reduction past 66F's 2k/3 summit.", "68F signed triples → lower general row degree below δ=1/3", "ceil_60f"),
            Gap("F-xor", "68F-b2", "Small failure\nbudget → B₂", "Bound average failure budget on 68F cap-free adaptive wire inequality",
                "68F proved an unconditional Ω(N²/log N) address-leaf LB and dropped 66F's description-length cap d on adaptive wire relations under address spread (66X.adaptkern PORT). A small average failure budget now crosses ω(N²/log N)!",
                "Removes the wire-description cap; average failure budget is the remaining B₂ gap.", "68F cap-free adaptive wire → super-Nečiporuk explicit B₂"),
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
            Piece("49N", "sp:range", "core", 168, 11, "Sweep the choices", "Clear away failed choices in batches",
                  "A sweep inspired by Park and Pham lets one of two comparisons be completely free while limiting the range of the other.",
                  "The next proof keeps the sweep and drops that last range limit.", "Stored SP and semantic R(CP) · q^Ω(q) with range cap", PAST),
            Piece("50N", "sp:all", "core vc", 190, 12, "Two tests · exponential", "Two saved comparisons force a huge proof",
                  "A branching proof that stores two comparisons needs exponentially many steps on our examples. It can reuse branches freely and choose any coefficients.",
                  "This settles the two-comparison storage model. Arbitrary deductions based on meaning can still evade it.", "Width-2 stored-context DAG SP · q^Ω(q)", LANDMARK),
            Piece("52N", "sp:width3_up", "play core", 158, 11, "A third test", "Save a third comparison",
                  "The bound survives a third saved test when simple forced choices can expose the contradiction at the end of a path.",
                  "The end-of-path rule replaces the old two-test limit.", "Width-3 stored DAG SP · unit propagation"),
            Piece("53N", "rcp:scc", "core play", 153, 11, "Replay cycles", "Long loops of implications can be replayed",
                  "Trace how each forced choice leads to the next. The method can now follow cycles of any length.",
                  "This resolves a small loop that stopped the earlier replay argument.", "Width-2 semantic R(CP) · SCC replay"),
            Piece("54N", "rcp:sep_reuse", "play", 176, 11, "Split the proof", "Cut a huge proof into manageable halves",
                  "We can handle arbitrarily many paths if each half connects to the other through a small boundary.",
                  "A bound on the boundary replaces a bound on the number of times a step is used.", "Separator width O(q^β) · L > q^((a−2−β−ε)k)"),
            Piece("55N", "rcp:ent_union", "vc play", 168, 10, "Count entry patterns", "Count ways in, even across a wide boundary",
                  "A proof can have many entrances. What matters here is how many different combinations of entrances it can activate.",
                  "This removes the narrow-boundary requirement for two-test semantic proofs.", "Entrance-union VC ≤ q^β · N > q^((a−3−β−ε)k)"),
            Piece("56N-peg", "sp:arb_width", "vc", 96, 10, "Pattern cap", "Per-split limit on forced patterns",
                  "The first arbitrary-width proof limited how many rows could realize every pattern of forced answers at each split.",
                  "59N–60N bypassed original shattering via LP cancellation and pivot-rank bounds.", "Per-split partial shattering h = ⌊q^β⌋", PEG),
            Piece("56N", "sp:arb_width", "vc core", 178, 10, "Any number of tests", "Save as many comparisons as you like",
                  "The branching proof can keep an arbitrarily wide set of tests together and still need exponential size when forced patterns stay simple.",
                  "Width disappeared from the assumptions.", "Stored DAG SP · L > q^((a−4−β−ε)k)"),
            Piece("58N-tern", "tern_full21:excluded", "play core", 166, 10, "7 & 21-sign stalls",
                  "Even a full ternary oracle can stall", "Local ternary support tables hit an exact 7-sign stall; full ternary oracle stalled at 21 (narrowed to 10 in 60N).",
                  "Mapped the exact boundary where local replay needs global reasoning.", "Exact 7-sign local & 21-sign full-ternary oracle stalls", also="58N:tern_sup7:excluded"),
            Piece("58N", "sp:path_pot", "vc core", 174, 10, "Whole-path cap · a−3−β",
                  "One whole-path potential lifts arbitrary width", "A single path-information budget replaced per-split pattern caps and lifted arbitrary-width stored SP to a−3−β.",
                  "59N–60N replaced path shattering with LP multipliers.", "Stored SP L > q^((a−3−β−ε)k) · fresh width-2 slots", also="58N:rcp:fresh_slots"),
            Piece("59N-stall", "tern_full11:excluded", "play core", 166, 10, "11-sign stall & 6n cut",
                  "Full ternary oracle at 11 signs & 6n-vertex cut wall", "Narrowed full ternary-SAT oracle stall to [7, 11] and built a closed 6n-vertex auxiliary-input countermodel.",
                  "60N pushed past aux_6n with collision-only paths and narrowed the stall to [7, 10].", "Full ternary stall [7,11] · 6n-vertex closed countermodel", also="59N:aux_6n:excluded"),
            Piece("59N", "sp:lp_cancel", "rank core", 176, 10, "Shattering-free LP (L+1)N",
                  "LP cancellation drops original path shattering", "Actual LP multipliers forced (L+1)N > q^((a−2−ε)k) for arbitrary-width stored SP with zero original path-shattering cap.",
                  "60N tested the exact branching cost N and found both a 2^n inherited barrier and a proactive/re-expression collapse.", "Arbitrary-width stored SP · (L+1)N > q^((a−2−ε)k)"),
            Piece("60N-path", "rcp:coll_paths", "core play", 168, 10, "Collision paths & 10-sign stall",
                  "Collision-only paths, 10-sign stall, & failed-triple completeness", "Collision-only closure forces long simultaneous high-price paths at one common row (bypassing 59N's aux_6n modes); narrows full ternary oracle to [7, 10] (170 lines), pins exact 3h quaternary threshold, and proves failed-triple learning is complete at width 3.",
                  "Reduces exponential width-2 semantic DAG R(CP) vertices to a constant-step joint probability bound along one row.", "Common-row collision paths · [7,10] stall · 3h quat. · triple complete", also="60N:tern_full10:excluded"),
            Piece("60N", "sp:pivot_rank", "rank core", 174, 10, "Pivot rank & 2^n LP wall",
                  "Depth-free pivot-rank bound & exact 2^n inherited LP barrier", "Low affine rank of queried pivots gives exponential pointer–color SP bounds with zero cancellation depth cap, while a width-4 (12n−1)-vertex SP tree forces 2^n leaves under inherited LP cancellation—collapsed to 2 cases proactively (and 4 leaves under internal re-expression!).",
                  "62L-C formalized this in Lean 4; 63N tested private carriers and semantic reuse.", "Depth-free pivot-rank SP · 2^n inherited wall vs. 2/4-leaf collapse", also="60N:lp_2n:excluded"),
            Piece("63N-path", "rcp:w4_4h", "core play", 166, 10, "Coll. wall & w4 4h",
                  "Collision-only uniform countermodel, antipodal [9,10], & width-4 4h", "O(h) binary inferences create genuinely routed shrinking intervals defeating uniform constant-step joint path estimates; all 90 signed contractions of the 10-sign witness close (antipodal [9,10]); width-4 failed quadruples + 1 quaternary suffice with exact quinary threshold 4h.",
                  "64N bypassed uniform pathwise bounds via adaptive residual-chain extraction.", "unif_coll countermodel · antipodal [9,10] · width-4 4h quinary", also="63N:unif_coll:excluded"),
            Piece("63N", "sp:proactive_tr", "rank core", 172, 10, "Private carriers & rank-0 reuse",
                  "Private-carrier rank-n wall under (1) & proactive tradeoff", "Private carriers force minimum queried rank n and 2^n cells even under arbitrary internal domination (1), while the hostile referee discovered a rank-0, 1-leaf semantic-search-reuse bypass outside (1).",
                  "64N upgraded this to weighted semantic compilation (7a) with zero rank/depth cap.", "Private-carrier wall under (1) · proactive tradeoff · rank-0 reuse", also="63N:priv_carr:excluded"),
            Piece("64N-path", "rcp:bnd_overlap", "core play", 168, 10, "Bounded-overlap exp. R(CP)",
                  "Adaptive residual-chain extraction gives exponential width-2 R(CP)", "Skips adaptively chosen regions at every step to force an s-vertex residual chain costing ≤ V^s choices regardless of length—yielding an exponential width-2 semantic DAG R(CP) bound (21) for arbitrary within-group reuse & bounded between-group overlap.",
                  "65N ported 64W's dyadic pattern partition to remove the overlap cap completely.", "Adaptive residual chains · exponential width-2 R(CP) (21)"),
            Piece("64N", "sp:wt_sem_comp", "rank core", 174, 10, "Rank/depth-free SP (7a)",
                  "Weighted semantic-compilation SP (7a) & Opus 5.5 rank-1 Σ2^j a_j discovery", "Pays for semantic correctness at entire search-routine boundaries with zero pivot-rank or cancellation-depth term, while Opus 5.5's hostile referee proved thresholding the single binary-weighted form Σ2^j a_j collapses 64N's private-pebbling obstruction to rank 1 under (7a).",
                  "65N built an h^Θ(h) stored-SP family surviving even arbitrary affine outer tests in (7a).", "Weighted bound (7a) no rank/depth cap · rank-1 Σ2^j a_j bypass", also="64N:peb_proof:excluded"),
            Piece("65N-path", "rcp:shared_scores", "core sample", 168, 10, "Unbounded overlap · Shared-score",
                  "Porting 64W removes the bounded-overlap cap on width-2 DAG R(CP)", "Ports 64W's dyadic output-pattern partition onto whole cut symbols to prove V > q^(k/s) for width-2 semantic DAG R(CP) with UNRESTRICTED cell overlap under score-prediction hypothesis (11).",
                  "66N ported 65W tube removal to reach 3 transverse layers of dense shared scores.", "Unrestricted overlap · V > q^(k/s) under (11) · 64W PORT"),
            Piece("65N", "sp:aff_obst_hh", "rank core", 174, 11, "h^Θ(h) SP wall · ALL affine outer",
                  "h^(2h) < min W ≤ h^O(h) stored-SP obstruction surviving ALL affine outer tests", "Constructs a constant-width polynomial-size stored-SP family forcing h^(2h) < min W ≤ h^O(h) in 64N (7a) even under arbitrary affine outer tests (4.1×10⁸ site pairs verified by Opus 5.5!).",
                  "66N compiled this unchanged family at polynomial cost via fractional row orders.", "Constant-width stored SP · h^(2h) < min W ≤ h^O(h) · ALL affine outer", also="65N:aff_7a_hh:excluded"),
            Piece("66N-path", "rcp:three_layer", "core sample", 168, 11, "3-layer scores · 65W PORT",
                  "65W tube-removal PORT lifts width-2 R(CP) to 3 dense shared-score layers", "Ports 65W's recursive tube removal onto repair requests to prove V > q^(k/s) for width-2 semantic DAG R(CP) under a linear-score-free conditional cut-law criterion and for THREE transverse layers of dense shared integer scores.",
                  "68N solved the universal L-layer 7/13 recurrence (4 layers at a≥21, 5 at a≥43)!", "3 transverse layers · q^(2k) refinements · 65W PORT"),
            Piece("66N", "sp:frac_row", "rank core", 174, 11, "Fractional orders (Lean 67L-N)",
                  "Fractional row-order SP compiles unchanged 65N family in poly cost!", "A fractional cover by row orders chosen anew at each callable boundary compiles the unchanged 65N family at polynomial cost while preserving the exponential pointer–color compilation lower bound (cemented in Round 67L-N Lean 4.36.0!).",
                  "68N bypassed support-only theta_sandwich via Pelleriti–Pokutta conical surplus & #126 Helstrom PSD splitting!", "Fractional row orders · unchanged 65N poly · exp pointer–color"),
            Piece("68N-path", "rcp:llayer_rcp", "core sample", 119, 24, "Universal L-layer!\nL=4 a≥21 · L=5 a≥43",
                  "Universal closed-form L-layer 7/13 width-2 R(CP) + N ≤ 8 ternary closure", "Solves the 7/13 recurrence in closed form ν_*(L)=84·7^(L−1)/(13^(L+1)−70·7^(L−1)), halving the 4-layer threshold from a=43 to a=21 and unlocking 5 layers at a=43 across 3.1M verified tuples, plus local #379 sunflower theorem vs K_m barrier (Prop 3.5) and unconditional N ≤ 8 pure-guard ternary closure via STS(7) rank 3!",
                  "Verified 0/0/0/0 post-polish by Neon XHigh across 3.1M tuples!", "Universal L-layer 7/13 · L=4 a≥21, L=5 a≥43 · N≤8 ternary", also="68N:rcp:tern_n8"),
            Piece("68N", "sp:conical_psd_sp", "rank core", 119, 28, "Conical & PSD SP!\nPast theta_sandwich",
                  "Conical +1 surplus Ω(n³/log³ n) & #126 Helstrom PSD 2^(cn) escape theta_sandwich!", "Retaining store slacks flips width-2 equality from θ=N_eq to Hamming deficit rank_+ ≤ 2⌈log₂ N_eq⌉ (yielding Ω(n³/log³ n) conical Stored-SP boundaries via Pelleriti–Pokutta +1 surplus & Two-Rate p≤7/9) and exact PSD rank 2 quadratic deficit (yielding r_psd+2q_eq ≥ 2^(cn) on #126 shifted matching A_n(ρ) where θ≡1, via first-principles Helstrom splitting)!",
                  "Completely breaks 67L-N's support-only theta_sandwich & equality_price wall on conical/PSD boundaries.", "Conical Ω(n³/log³ n) · Helstrom PSD 2^(cn) · past theta_sandwich", LANDMARK),
        ),
        Gap("N-top", "68N", "Rule out short proofs\nin every system", "From one proof language to all of them",
            "Handle unrestricted branching and deduction, then find an argument that rules out a polynomial bound for every efficient proof system for tautologies.",
            "The universal statement would give NP ≠ coNP. Even a complete result for one geometric system would leave that leap.", "All Cook–Reckhow systems → NP ≠ coNP ⇒ P ≠ NP"),
        (
            Gap("N-cap", "68N", "Nonlinear merges\npast conical/PSD SP", "Lift 68N conical/PSD deficit-factored SP bounds to nonlinear occurrence-dropping merges",
                "68N escaped support-only theta_sandwich & equality_price on conical and PSD deficit-factored Stored-SP boundaries (Ω(n³/log³ n) & 2^(cn)). Next: lift deficit duality to unrestricted nonlinear occurrence-dropping merges (Family65N)!",
                "Moves Stored SP beyond support covers to value-sensitive slack factorizations.", "68N conical/PSD Stored SP → nonlinear merges", "aff_7a_hh"),
            Gap("N-reuse", "68N-path", "Bypass K_m cycle\nbarrier → R(CP)", "Bypass 68N cross-sunflower K_m cycle barrier (Prop 3.5) past pre-partitioned L-layer R(CP)",
                "68N solved arbitrary-L transverse R(CP) (4 layers at a≥21, 5 at a≥43) and isolated cross-sunflower linear dependence (K_m triangle, Prop 3.5) as the exact obstruction to automatic transversality.",
                "Pinpoints cross-sunflower linear dependence as the remaining non-partitioned R(CP) barrier.", "68N universal L-layer R(CP) → bypass Prop 3.5 cycle barrier", "unif_coll"),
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
            Piece("52S", "frege:all", "play", 188, 15, "Written proofs · all h≥3", "Break through the two-layer limit",
                  "For the first time in this series, even unrestricted mixed-prime proofs at any fixed depth of three or more must write more than a linear amount.",
                  "The result counts every written copy. Proofs can save space by sharing repeated expressions.", "AC⁰[6]-Frege · Ω((n/log n)^(1+2/(2h−3))) · h ≥ 3", LANDMARK),
            Piece("53S", "frege_dag:all", "play", 164, 14, "Count shared work", "Pay for a shared expression just once",
                  "Proofs can now reuse expressions as often as they like. Even counting only distinct gates and incoming wires, the cost still grows faster than linearly.",
                  "The earlier written-size argument could count the same work many times.", "Shared formula DAG · Ω(B^(3/2)) at depth 3", PAST),
            Piece("54S", "frege_replay:all", "sample play", 179, 13, "Beat the old limit", "Replay beats a fixed checklist",
                  "Choosing which parts to revisit as the proof unfolds improves all three measures of proof size.",
                  "A family of examples had blocked strategies that decide everything to inspect in advance.", "Past Davenport · depth-3 written exponent 5/3 → 57/34"),
            Piece("55S", "frege_replay:prop_quota", "play sample", 161, 11, "Pay by group size", "Give larger groups a bigger budget",
                  "Sharing the available checks in proportion to group size raises the cost of even the most economical proofs.",
                  "Written size and shared size both improve at every fixed depth of three or more.", "Depth 3 · written 32/19 · shared 38/25 · edits 19/14"),
            Piece("56S-drop", "lines:pair_drop", "sample core", 162, 11, "Track paired losses", "Two losses can share a cause",
                  "In closed Res(MOD₆), sampling pairs lets a large class of pair-sum steps drop out of the bill entirely.",
                  "58S–60S lifted this to arbitrary coefficients at every fixed & growing arity.", "Res(MOD₆) · N(b^(7/4)√L + R) = Ω(b⁴)"),
            Piece("56S-peg", "frege_replay:pure_lines", "play", 96, 11, "Edit cap", "Nonlocal edits needed a cap",
                  "56S gave pure line counts by capping nonlocal edited children.",
                  "58S–60S moved through overlapping, 2-layer, and split-flow 3-layer dense edits.", "Nonlocal purchase cap · 56S L15–19", PEG),
            Piece("56S", "frege_replay:pure_lines", "play sample", 174, 11, "Count lines alone", "Even short lines have to be numerous",
                  "For three layers, the proof needs superlinearly many lines even when we stop charging for each written symbol, under a nonlocal edit cap.",
                  "Separated step count from written size for the first time in this lane.", "Depth-3 lines or distinct gates · Ω((B/L)^(3/2))"),
            Piece("58S-k", "lines:arity_k", "core sample", 168, 11, "Fixed-arity sums free",
                  "Exempt all fixed-arity sums & use mean dimension", "Weighted-core hypergraph peeling exempted every fixed-arity k unit-coefficient sum in closed Res(MOD₆).",
                  "59S–60S extended this to growing arity and arbitrary coefficients.", "N(b^(2−1/(2k))√L + R) = Ω_k(b⁴) · mean dim r̄", also="58S:lines:mean_dim"),
            Piece("58S", "frege_replay:overlap_vert", "play core", 176, 11, "Overlapping edits · n^(6/5)",
                  "Pure lines with zero matching or component cap", "Routing a hidden expander through 3-link subdivisions let arbitrary overlapping bounded-site vertical edits run free at Ω(n^(6/5)/L^(12/5)).",
                  "59S–60S reached dense 2-layer and split-flow 3-layer edits at n^(3/2).", "Depth-3 pure lines & gates · Ω(n^(6/5)/L^(12/5))"),
            Piece("59S-k", "lines:grow_k", "core sample", 168, 11, "Growing k & arb. pair coeffs",
                  "Unbounded arity k & arbitrary pair coefficients", "Extended unit-coefficient exemption to growing arity k and arbitrary pair coefficients to Ω(B^(2.002)).",
                  "60S generalized arbitrary coefficients to ALL fixed & growing arities and capped common erasures.", "Growing k ≤ L/(100 log L) · arb pair coeffs Ω(B^(2.002))", also="59S:lines:arb_coeff2"),
            Piece("59S", "frege_replay:dense_2l", "play core", 176, 11, "Dense 2-layer · Pure n^(3/2)",
                  "Dense vertical & 2-layer edits hit pure n^(3/2)", "Star-cloud routing removed horizontal spacing and proved pure depth-3 Ω((n/L⁴)^(3/2)) under dense vertical & 2-of-3 horizontal edits.",
                  "60S extended pure n^(3/2) to all three horizontal layers under split-flow folding.", "Pure depth-3 Ω((n/L⁴)^(3/2)) · spacing-free", also="59S:frege_replay:no_spacing"),
            Piece("60S-k", "lines:arb_coeff_k", "core sample", 168, 11, "Any coeffs · all k & erasure cap",
                  "Arbitrary Z/6Z coefficients at all k & common-erasure cap", "Closed Res(MOD₆) arbitrary Z/6Z coefficients now scale to every fixed arity and growing k (Ω(b^(2+1/(1024k⁴))) = ω(n²) with different prime dictionaries), AND a revised witness-dimension bound limits compulsory common erasures to O(b₀^(1−ε)L).",
                  "Neutralizes 59S's common-erasure referee obstruction and breaks the pair-arity cap for arbitrary coefficients.", "Any Z/6Z coeffs at all k · erasure cost O(b₀^(1−ε)L)", also="60S:lines:erasure_cap"),
            Piece("60S", "frege_replay:split_3l", "play core", 174, 11, "All 3 layers dense · Split-flow",
                  "Split-flow routing handles edits dense on all 3 layers", "Simultaneous 3-layer flow splitting yields pure depth-3 Ω((n/L⁴)^(3/2)) lines & distinct gates (all fixed h≥3) even when edits are dense on every horizontal layer and all verticals, paired with a linear-size obstruction to all short split-flow routings.",
                  "63S bypassed affine-prefix flow_lin via nonlinear lifts and sharpened the switch barrier.", "All-3-layer split-flow Ω((n/L⁴)^(3/2)) · linear flow_lin wall", also="60S:flow_lin:excluded"),
            Piece("63S-k", "lines:two_rad_align", "core sample", 168, 11, "Dict-free Res(MOD₆) inner dim",
                  "Dictionary-free inner-dimension criterion for arbitrary mod-6 rows", "Drops 60S's sparse-distance dictionary & uncolored-loss assumptions via a two-radius inner-dimension criterion covering arbitrary dense rows and all tables, adapting 60F's original-draw split.",
                  "64S strengthened pairwise alignment to simultaneous a-subset alignment.", "Arbitrary dense mod-6 rows · all tables · dictionary-free inner dim"),
            Piece("63S", "frege_replay:nonlin_flow", "play core", 174, 11, "Nonlinear lifts & switch wall",
                  "Nonlinear Frege flow lifts past affine flow_lin + unbounded-route switch wall", "Nonlinear edge splitting with triangle corrections and prime pretesting passes affine-prefix obstructions at depth-3 Ω((n/L⁴)^(3/2)), while a stronger linear-size family defeats unbounded locally readable switch routings.",
                  "64S defeated vis_switch with a non-routing saturation game.", "Nonlinear triangle lifts n^(3/2) · unbounded vis_switch barrier", also="63S:vis_switch:excluded"),
            Piece("64S-k", "lines:sim_align", "core sample", 168, 11, "Simultaneous align & avail. wall",
                  "Simultaneous a-demand alignment & sound quadratic availability failure", "Strengthens pairwise alignment in closed Res(MOD₆) to simultaneous alignment across every a=⌊L^(1/4)⌋ demand subset, paired with a sound quadratic input derivation sustaining dense alignment while failing an availability test.",
                  "66S broke the quadratic Res(MOD₆) wall via exact joint subset-sum attainment!", "Simultaneous a-alignment · sound quadratic avail_quad barrier", also="64S:avail_quad:excluded"),
            Piece("64S", "frege_replay:sat_game", "play core", 174, 11, "Non-routing game past vis_switch",
                  "Non-routing saturation game defeats vis_switch at pure depth-3 n^(3/2)", "A game on the original graph for sums of nested modular tests with private additions never places or follows a hidden edge—giving pure depth-3 exponent 3/2 (superlinear at all fixed h≥3) under monitored edges.",
                  "65S removed monitored edges; 66S dropped capped spread under linear literal-part rank.", "Non-routing saturation game · depth-3 n^(3/2) past vis_switch"),
            Piece("65S-k", "lines:alt_hist", "core play", 168, 11, "Ω(n² log n) cond. & alt. history",
                  "Conditional Ω(n² log n) Res(MOD₆) & alternative-history necessary law", "Prescribing a spread-passing joint prime space gives conditional Ω(n² log n) closed Res(MOD₆) lines + alternative-history necessary law.",
                  "66S broke ω(n²) directly for standard Raz–Tzameret syntactic Res(MOD₆)!", "Cond. Ω(n² log n) · alternative-history law · robust suffix"),
            Piece("65S", "frege_replay:unmon_sat", "play core", 174, 11, "Virtual residues · Untagged n^(3/2)",
                  "Untagged virtual-residue saturation defeats matching-only switch cubes", "Keeps all defining equations of virtual residue variables in the game to handle untagged dense prefixes at depth-3 Ω((n/L²)^(3/2)) under capped spread.",
                  "66S dropped capped spread completely under linear physical literal-part rank.", "Virtual-residue game · untagged Ω((n/L²)^(3/2)) · defeats matching cubes"),
            Piece("66S-frege", "frege_replay:lin_rank", "play core", 168, 11, "No spread cap · Linear rank",
                  "Drops capped spread in virtual-residue Frege to Ω(n^(3/2)/log n)", "Holding a basis of physical literal parts eliminates 65S's capped-spread test completely in virtual-residue pure fixed-depth AC⁰[6]-Frege, improving depth-3 lines & gates to Ω(n^(3/2)/log n) under a small linear rank bound, plus live 65X deletion-tree PORT.",
                  "68S dropped the global linear-rank cap via separate endpoint query trees!", "No spread cap · linear literal-part rank · Ω(n^(3/2)/log n) · 65X PORT"),
            Piece("66S", "lines:2,4/21", "rank play", 174, 12, "ω(n²) Res(MOD₆)! (Lean 67L-S)",
                  "BREAKS 21-ROUND QUADRATIC WALL: Ω(n² log^(4/21) n) syntactic Res(MOD₆)!", "Exact binary/ternary joint subset-sum attainment + VC-bounded selection lose only O(δn) edges, breaking the 21-round quadratic wall to Ω(n² log^(4/21) n) = ω(n²) DAG lines for standard Raz–Tzameret syntactic Res(MOD₆) (cemented in Round 67L-S Lean 4.36.0!).",
                  "68S eliminated the external Yu/Keevash dependency completely & pushed clique evaluation to exponential under 1-prime locality!", "Syntactic Res(MOD₆) · Ω(n² log^(4/21) n) = ω(n²) · DUAL-MODEL & LEAN"),
            Piece("68S-frege", "frege_pure:ep_frege", "play core", 119, 24, "Full-rank Frege!\nEndpoint trees",
                  "Separate endpoint query trees drop 66S's global linear-rank cap in AC⁰[6]-Frege!", "Replaces 66S's global physical literal-part rank cap with separate height-≤t endpoint query trees allowing FULL 4|E| physical literal-part ranks at both primes, reaching depth-3 Ω(min{n^(3/2)/L, n²/t²}) lines and gates (plus STOP 66N.fracrow at exact 2^m).",
                  "Breaks the global literal-part rank ceiling on pure fixed-depth AC⁰[6]-Frege.", "Full literal-part rank · endpoint query trees · Ω(min{n^(3/2)/L, n²/t²})"),
            Piece("68S", "lines:clique_exp", "rank play", 119, 28, "Self-contained ω(n²)!\nExp. 1-prime Res(6)",
                  "Self-contained all-dim 4-base permanent + exp. log S = Ω(b^(1/3)/(k log^(3/2) b))!", "Proves a 100% self-contained all-dimension 4-base 𝔽₃ permanent theorem (removing Yu/Keevash from 66S's ω(n²) summit + 3 bases through d≤4!), extends ω(n²) to small-tree semantic weakening (with an executed 6,758-line 1-unary linear-refutation converse), AND uses Xiao q=5 star-cover local evaluation to hit exponential log(S+2) = Ω(D/k) under one-prime locality!",
                  "Makes 66S's ω(n²) Raz–Tzameret summit 100% self-contained and shatters 67L-S's n² log n pebbling ceiling under 1-prime locality!", "Self-contained 4-base perm · exp. 1-prime Res(MOD₆) · small-tree sem.", LANDMARK, also="68S:lines:self_4base"),
        ),
        Gap("S-top", "68S", "Outgrow every\nefficient proof system", "Can any proof language stay short?",
            "First push modular proofs beyond every fixed polynomial. Then find a reason every efficient proof checker must sometimes need a very long proof.",
            "This second step would give NP ≠ coNP. Changing the proof language could still defeat every bound here.", "No polynomially bounded propositional proof system ⇒ NP ≠ coNP"),
        (
            Gap("S-edits", "68S-frege", "Drop query-tree\nheight cap t", "Remove bounded endpoint query-tree height t in 68S full-rank AC⁰[6]-Frege",
                "68S dropped 66S's global linear physical literal-part rank cap via separate height-≤t endpoint query trees (allowing full 4|E| rank!). Dropping the query-tree height cap t yields unrestricted pure fixed-depth AC⁰[6]-Frege!",
                "Removes the global rank restriction completely; height cap t is the remaining pure-Frege gap.", "68S full-rank endpoint-tree Frege → drop height cap t", "vis_switch"),
            Gap("S-drops", "68S", "Drop 1-prime\nlocality → n^(2+ε)", "Drop one-prime locality on 68S clique evaluation to push unconditional Res(MOD₆) past n² log n",
                "68S made 66S's ω(n²) summit 100% self-contained (zero Yu/Keevash) and broke 67L-S's n² log n pebbling ceiling to exponential log(S+2)=Ω(b^(1/3)/(k log^(3/2) b)) under one-prime locality. Dropping 1-prime locality yields unconditional n^(2+ε) / superpoly Res(MOD₆)!",
                "Self-contained ω(n²) cemented + exponential 1-prime breakthrough ready to widen.", "68S self-contained ω(n²) & exp 1-prime → drop 1-prime locality", "avail_quad"),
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
            Piece("52W", "thr:local_pred", "sample rank", 183, 14, "Free final weights", "Choose every final weight freely",
                  "We can count exactly with roughly n²·⁷⁵ dense voters when local predictions pass a check. A separate test reaches n²·⁹ influential middle gates in three layers.",
                  "Both counts go above the 2.5 benchmark in structured cases. Completely arbitrary voters remain open.", "#SAT · n^(11/4) regular LTFs · depth-3 J₂ at n^2.9", PAST),
            Piece("53W", "thr:quad_d3", "rank", 149, 13, "Every move hurts", "Even a tiny move changes many votes",
                  "We found a family in which any change of input flips at least three eighths of the gates.",
                  "This rules out seeking a quick count just by changing a few votes at a time.", "Shifted quadratic gates · M = ⌊n^2.9⌋ · ≥ 3M/8 flips"),
            Piece("54W", "thr:all_move_cnt", "wave", 181, 14, "Count them exactly", "Count the whole unstable family exactly",
                  "Even though every input change flips many votes, a short table of wave patterns gives exact joint counts for the whole family.",
                  "Instability blocks the old shortcut. It does not make counting inherently hard.", "Joint #SAT · n^2.9 all-move bank · O(n) Walsh lookups", LANDMARK),
            Piece("55W", "thr:cert_margin", "wave rank", 168, 11, "Keep only the verdict", "The winner is easier than the score",
                  "A full numerical score can be very hard to compress. A much simpler approximation can still get the final yes or no right most of the time.",
                  "This bypasses the earlier obstacle for raw scores on the same random family of voters.", "Approximate decision rank O(n²) · M = ⌊n^(11/4)⌋"),
            Piece("56W-orders", "thr:priv_ord", "rank", 171, 11, "Read in any order", "Each reader can choose its own order",
                  "We can estimate agreement faster than exhaustive search even when different programs read the inputs in completely different orders.",
                  "58W–59W scaled private-window products to polynomial length and width n^(1/2−ε) with exact counting.", "Logarithmic product length · 2^(n−Ω(n^(7/8)))"),
            Piece("56W-rank", "l2_rank_d3:excluded", "rank", 160, 11, "Depth-3 parity resists splits", "The last bit defeats every balanced split",
                  "Ask whether the vote total is odd. Even a huge low-rank approximation misses almost all the signal across every balanced split.",
                  "Held for three layers; 58W answered the two-layer question directly above.", "Depth 3 · L² error squared ≥ 1−o(1) at rank 2^((1−ε)s)"),
            Piece("56W-peg", "thr:central_ltf", "wave", 96, 11, "Preset weights", "Subspaces before 58W",
                  "56W's fastest central estimate required fixed weights or preselected low-dimensional subspaces.",
                  "Retired by 58W–60W's deterministic arbitrary-weight frames.", "Pre-58W subspace peg · retired by 58W–60W", PEG),
            Piece("56W", "thr:central_ltf", "wave rank", 176, 11, "Fast estimates at a tie", "A fast estimate even at a tie",
                  "For a random collection of dense majority gates, we can estimate agreement at every cutoff, even right in the middle.",
                  "58W–60W removed preset weights, randomness, and the cubic size cap.", "Pair CAPP · θ = Mμ included · subspaces 2^(n^(1/2+o(1)))"),
            Piece("58W-rank", "l2_rank_d2:excluded", "rank wave", 168, 11, "Depth-2 L² rank · 2^(log² n)",
                  "Two layers resist every balanced split", "An explicit two-layer threshold of fewer than n² signed majorities defeats every rank-2^o(log² n/log log n) approximation on EVERY balanced input split.",
                  "Shows quasipolynomial rank cannot compress general depth-2 THR∘MAJ, while 59W–60W compress structured coherent banks.", "Explicit depth-2 THR∘MAJ · tight rank 2^Θ(log² n/log log n)"),
            Piece("58W", "thr:all_rm", "wave rank", 178, 11, "ALL real weights · random",
                  "Fast estimates for EVERY real weight vector", "Peeling degree-1 and full-parity waves gave quasipolynomial certified pair-CAPP simultaneously for every adaptive real weight vector up to n^(3−γ) voters.",
                  "59W–60W derandomized the bank and broke the cubic size ceiling.", "All w ∈ ℝᴹ, M ≤ n^(3−γ) · poly-window 2^(n−Ω(n^(5/8)))", also="58W:thr:poly_win"),
            Piece("59W-win", "thr:exact_win", "rank wave", 168, 11, "Exact n^(1/2−ε) windows",
                  "Exact counting for wide private windows & subexponential rank", "Products of 2⌊n^(1/4)⌋ private-window comparisons up to width n^(1/2−ε) can be counted EXACTLY in 2^(n−Ω(n^(1/4+ε))) time, plus subexponential rank for extended banks.",
                  "Directly transfers to advice-free P ⊆ E^NP average-case hardness.", "Exact count 2^(n−Ω(n^(1/4+ε))) · subexp rank 2^O(n^(γ/100))", also="59W:thr:subexp_rk"),
            Piece("59W", "thr_det:all", "wave rank", 176, 11, "Deterministic banks · n^(3−γ)",
                  "Poly-time deterministic banks + explicit error rate", "Deterministic polynomial-time dense majority banks up to M ≤ n^(3−γ) with quasipolynomial pair-CAPP for all adaptive real weights and error O_γ((log log n)^(−1/200)).",
                  "60W smashed the cubic M=n³ wall to ANY fixed polynomial size M≤n^A and sped up error exponentially to inverse-polylog.", "Poly-time det. M ≤ n^(3−γ) · error O_γ((log log n)^(−1/200))"),
            Piece("60W", "thr_poly:all", "wave rank", 174, 11, "Any poly M = n^A · polylog err",
                  "Any polynomial bank size, mixed magnitudes, varying cutoffs, & polylog error", "Deterministic poly-time coherent block-partition banks of ANY fixed polynomial size M ≤ n^A (including M=n⁴!) with mixed block magnitudes, varying central cutoffs, degree-<r shifts, and ALL adaptive real top weights get quasipolynomial pair-CAPP with explicit inverse-polylog error, a single all-split n^(polylog n) approximant, and advice-free P ⊆ E^NP hardness.",
                  "63W dropped the common magnitude partition completely via lattice nonresonance + rare rows.", "Any poly M ≤ n^A · mixed mags · central cutoffs · error (log n)^(−c)"),
            Piece("63W-fib", "thr:walsh_fib", "wave rank", 168, 11, "Walsh fibers & c√n log n",
                  "Growing depth-2 Walsh fibers + exact c√n log n private windows", "Realizes growing signed Walsh fibers inside a full-support depth-2 circuit with superpolynomial spectral cancellation and pushes exact private-window counting past √n to c√n log n.",
                  "64W moved past product banks via 63X's growing-degree puncture.", "Growing Walsh fibers · exact c√n log n windows", also="63W:thr:win_sqrt_log"),
            Piece("63W", "thr_nonunif:all", "wave rank", 174, 11, "Nonuniform LTF + rare-row CAPP",
                  "No common magnitude partition + arbitrary-weight rare rows", "Poly-time simultaneous lattice nonresonance test gives deterministic quasipolynomial pair-CAPP for arbitrary flat nonuniform magnitude profiles + colored rare rows.",
                  "64W dropped EVERY bottom-bank test completely.", "No common blocks · lattice nonresonance · colored rare rows"),
            Piece("64W-rk", "thr:nonprod_rk", "code rank", 168, 11, "Nonproduct rank · 2^(log² n)",
                  "Nonlinear nonproduct depth-2 rank via 63X growing-degree puncture", "Ports 63X's growing-degree puncture into a cyclic nonlinear permutation to build an explicit nonproduct depth-2 family with all-balanced-split rank 2^Ω(log² n/log log n) (24,310 splits checked) and a matching symmetric-score ceiling.",
                  "65W–66W extended this ceiling to arbitrary integer-mass coupled letters with NO Walsh cap.", "Nonproduct cyclic permutation · rank 2^Ω(log² n/log log n) + ceiling"),
            Piece("64W", "thr_arbbank:all", "sample rank", 176, 11, "ZERO bank test · Arbitrary LTFs",
                  "Deterministic 2^(n−n^Ω(1)) pair-CAPP with ZERO bottom-bank test!", "Measures output-pattern Hamming distances and actual halfspace intersections to get deterministic 2^(n−n^Ω(1)) certified pair-CAPP for n^A simultaneous ARBITRARY halfspaces with high-prob coverage over typical top vectors & EVERY post-draw cutoff.",
                  "65W–66W moved to deterministic signs and prescribed-weight digit decoding.", "ZERO bottom-bank test · 2^(n−n^Ω(1)) · all post-draw cutoffs"),
            Piece("65W-rk", "thr:nonsym_rk", "wave rank", 168, 11, "Nonsym. rank · 2^O(B³) ceiling",
                  "Nonsymmetric cyclic scores still stay inside 2^O(B³) Walsh rank", "Proves a 2^O(B³) approximate-rank ceiling for nonsymmetric cyclic scores of collected Walsh cost 2^B on 64W's coupled inner-product letters.",
                  "66W removed the Walsh-support cap completely!", "Nonsymmetric cyclic scores · 2^O(B³) rank ceiling"),
            Piece("65W", "thr:det_mult", "sample rank", 174, 11, "Det. signs + adv. group mults",
                  "Recursive tube removal gives deterministic arbitrary-bank CAPP with adversarial multipliers", "Recursive tube removal without a tube oracle deterministically constructs top signs supporting adversarial group multipliers, exponentially separated scales, T exceptional weights, and adaptive cutoffs on ANY n^A bottom LTF bank.",
                  "66N already ported recursive tube removal into Geometric Proofs; 66W added prescribed-weight digit decoding.", "Recursive tube removal · det. signs · adv. mults + exp scales"),
            Piece("66W-rk", "thr:walsh_free", "wave rank", 168, 11, "Walsh-free 2^O(log³ nW) (67L-W)",
                  "Walsh-free 2^O(log³(nW)) simultaneous rank ceiling + 2^Ω(n)-Walsh example", "Drops the collected-Walsh-support cap completely to prove simultaneous approximate rank 2^O_ζ(log³(nW)) for integer-mass coupled-letter scores (cemented in Round 67L-W Lean 4.36.0!).",
                  "68W collapsed B³/d² → B²/d & proved unconditional nuclear-margin W ≥ 2^Ω(n^(2/3)) on #112!", "Walsh-free 2^O(log³ nW) · 2^Ω(n)-Walsh poly-mass example"),
            Piece("66W", "thr:digit_dec", "sample rank", 174, 11, "Digit decoder · Prescribed w",
                  "Deterministic digit-decoding CAPP retains prescribed top weights!", "Learns affine predictors on adaptively queried cells of each signed digit, decodes in the residue class, and certifies error by exact counting under certified prediction error.",
                  "68W upgraded to MOD₂-enriched ACC[2]∘THR + Catalan #378 zero-error #SAT!", "Prescribed top weights · det. digit decoder · all moving cutoffs"),
            Piece("68W-rk", "thr:b2_rank_nuc", "wave rank", 119, 24, "B²/d collapse!\nW ≥ 2^Ω(n^(2/3))",
                  "Truncated-entropy B²/d collapse + unconditional nuclear-margin W ≥ 2^Ω(n^(2/3)) & HS² poly rank!", "Refutes O(√(Bm)) sensitivity yet collapses 2^O(B³/d²) → 2^O(B²/d) via tight binomial + m-independent truncated Shannon entropy H_{μ,≤D}; proves unconditional envelope-immune nuclear-margin duality forcing W ≥ 2^Ω(n^(2/3)) on #112 Def 5.1 (+ sharp (17a)/(17b) #126 PSD pinching); and proves unconditionally that Bun–Juvekar's HS ∧ HS has polynomial real L²-rank d^O(ζ⁻³)!",
                  "Verified 0/0/0/4 by Neon XHigh with zero runtime floats!", "B²/d collapse · uncond. W ≥ 2^Ω(n^(2/3)) · uncond. HS² poly L²-rank", also="68W:thr:hs_l2_poly"),
            Piece("68W", "thr:mod2_catalan", "sample rank", 119, 28, "MOD₂ + Catalan!\nZero-error #SAT",
                  "MOD₂-enriched digit decoder + explicit Catalan #378 zero-error #SAT!", "Combines MOD₂-enriched ACC[2]∘THR digit decoding + Shmalo FEI (<8.937) with an unconditional explicit Catalan closed form (Lemma 3.1) for #378 Lemma 5.1 giving zero-error deterministic #SAT on sparse depth-2 THR∘THR (clearing 66W Loop 3's dense quadratic obstruction & yielding E^NP wire-weight LB s_wire > c_* n√(log n); STOP 66F.precolor)!",
                  "Eliminates the prediction-error cap completely on sparse depth-2 THR∘THR banks!", "MOD₂ ACC[2]∘THR + Catalan #378 zero-error #SAT · E^NP transfer", LANDMARK),
        ),
        Gap("W-top", "68W", "Turn counting into\na hard NP problem", "Make fast counting rule out all small circuits",
            "Extend the speedup to much richer circuits and turn it into a task in NP that no polynomial-size circuit can solve.",
            "The current transfers cover particular circuit classes. Getting the right hard problem and removing those limits are both big gaps.", "Beyond TC⁰ and E^NP transfers · target NP ⊄ P/poly"),
        (
            Gap("W-arb", "68W", "Zero-error #SAT\npast sparse banks", "Extend 68W zero-error #SAT beyond sparse bottom banks M = ω(n√(log n))",
                "68W killed 66W Loop 3's quadratic obstruction via MOD₂-enriched ACC[2]∘THR & explicit Catalan #378 zero-error #SAT on sparse depth-2 THR∘THR. Extending beyond sparse banks settles unrestricted arbitrary-weight pair-CAPP!",
                "Closes the sparse-bank regime with zero prediction error.", "68W MOD₂ & Catalan #378 → dense arbitrary-weight banks"),
            Gap("W-exp", "68W-rk", "H_{μ,≤D} at d=2\n& exp top+bot", "Test H_{μ,≤D}(sgn p)=O(B²) at constant d=2 & exp top+bottom non-factorizing rank",
                "68W collapsed B³/d² → B²/d via truncated entropy, proved unconditional W ≥ 2^Ω(n^(2/3)) on #112, and proved HS ∧ HS has poly real L²-rank—isolating simultaneous exponential top-and-bottom weights as the 2^(n^Ω(1)) real L²-rank frontier.",
                "Sharpens the depth-2 rank fork to simultaneous exponential top+bottom weights.", "68W B²/d & nuclear margin → constant d=2 & exp top+bot rank", "l2_rank_d2"),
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
            Piece("53X", "iso:quad_3cnf", "code rank", 180, 14, "Pairs · one in n", "Even looking at pairs barely helps",
                  "On short puzzles made of three-variable clauses, filters using quadratic rejection tests can isolate one solution only about once in n tries in the hardest case.",
                  "This is tight in order even counting the extra variables. A separate result for stronger readers adapts the Mod‑6 shift decoder.", "Linear 3-CNF · quadratic 𝔽ₚ rejection · Θ(1/n)", PAST, also="53X:iso:stronger"),
            Piece("54X", "iso:cubic_3cnf", "code", 155, 13, "Triples · one in n", "Triples do no better",
                  "Even filters that multiply three variables at a time hit the same limit. The proof works for every fixed prime, including two and three.",
                  "A separate test for formulas counts how often changing one input flips the answer. The Formula Towers lane could try that idea.", "Cubic rejection Θ(1/n) · De Morgan n^(4/3−ε)", also="54X:iso:demorgan_43"),
            Piece("55X", "iso_deg_d:all", "code core", 189, 12, "Every fixed degree · 1/n", "One page covers every fixed degree",
                  "One short argument shows that every fixed-degree list of polynomial rejection tests hits the same one-in-n limit on these puzzles.",
                  "The proof covers every fixed prime and degree in one stroke. Reversing which test result counts as rejection changes the problem.", "Punctured phase · Θₚ,ᴰ(1/n) on linear-size 3-CNFs", LANDMARK),
            Piece("56X-code", "iso:subquad_sec", "code", 170, 11, "Hide a solution’s trail", "Keep the hidden choices private",
                  "A code hides a constant fraction of records even from someone who knows a full solution and chooses what to inspect next.",
                  "Dropped clauses from quadratic to t^(1+ε); 59X hit optimal linear O(t) and 64X made it self-contained.", "Schur-square AG codes · O_ε(t^(1+ε)) clauses"),
            Piece("56X-depth", "iso:ac0p_2dm3", "code play", 168, 11, "Three layers · 1/5 → 1/3", "A different filter for every candidate",
                  "Even if each candidate gets its own shallow circuit, the chance of isolating a winner shrinks. For three layers, the exponent improves from a fifth to a third.",
                  "60X–66X lifted uncapped depth-2 to 1/2 across all fixed primes under adaptive kernel containment.", "AC⁰[p] · d ≥ 3 · n^(−1/(2d−3)+o(1))"),
            Piece("56X", "iso:demorgan_2", "wave code", 174, 11, "Bigger filters · near n²", "Much bigger formulas still miss",
                  "Even an AND/OR formula with nearly n² leaves fails with polynomially small success on some puzzles.",
                  "58X–60X broke past n² to n³ DM / n² B₂ and polynomial treewidth.", "De Morgan · n^(2−ε) leaves · polynomially small success"),
            Piece("58X-sec", "iso:log3_sec", "code", 168, 11, "Hide trail · t log³ t",
                  "Near-linear clauses hide a full solution", "Ordinary Reed–Solomon codes plus a rank-1 lift hid a constant fraction of records adaptively in O(t log³ t) clauses.",
                  "59X removed the last log³ t factor to reach optimal linear Θ(t) clauses.", "O(t log³ t) clauses · count-capped AC⁰[p] 1/(2d−4)", also="58X:iso:count_half"),
            Piece("58X", "iso:b2_n2_dm3", "code wave", 174, 11, "n³ DM & n² any gates",
                  "Much bigger formulas—even with XOR—still fail", "Unrestricted n^(3−ε) De Morgan and n^(2−ε) full-basis B₂ formulas achieve at most O_ε(1/log n) isolation.",
                  "59X–60X proved 1/log n holds even on planar 3-component table relaxations while lifting polynomial decay to polynomial treewidth.", "n^(3−ε) DM & n^(2−ε) B₂ at O_ε(1/log n)"),
            Piece("59X-for", "iso:forest_comp", "code wave", 168, 11, "Forest structure · exp counts",
                  "Forest components beat count caps & pushed depth-2 past 1/3", "Permitted exponentially many distinct positive counts with polynomial formula decay and depth-2 exponent > 1/3.",
                  "60X generalized forests to arbitrary polynomial treewidth (separated already at width 3).", "Forest exp counts · depth-2 1/(2+β/2)", also="59X:table_log:excluded"),
            Piece("59X", "iso_lin_sec:all", "code", 178, 11, "Optimal O(t) full-witness privacy",
                  "Linear O(t) clauses hide a full witness adaptively", "Using Li's multiplicative-code theorem (2612.16305v1) achieves optimal linear Θ(t) variables and clauses for adaptive full-witness privacy with bit-for-bit preservation.",
                  "64X made this completely self-contained from scratch.", "Linear Θ(t) clauses & vars · Li Thm 1.3", also="59X:bulk_conj:excluded"),
            Piece("60X-tw", "iso:treewidth", "code wave", 168, 11, "Poly treewidth & planar log wall",
                  "Polynomial-treewidth isolation & planar 3-component table ceiling", "Extends polynomial decay at n^(3−ε) De Morgan and n^(2−ε) full-basis B₂ from forests to graphs of ANY polynomial treewidth (width 3 already separates from forests), while proving planar 3-component graphs already realize the full Θ(1/log n) table countermodel.",
                  "Maps the exact graph boundary of table-moment proofs: poly treewidth passes, planar 3-component fails.", "Any poly treewidth poly decay · planar 3-comp. Θ(1/log n) wall", also="60X:planar_log:excluded"),
            Piece("60X", "iso:priv_mod25", "code play", 182, 11, "Uncapped 2/5 & joint privacy",
                  "Uncapped 2/5 > 1/3 depth-2 regime & simultaneous linear privacy", "Candidate-private modular directions & sparse perturbations achieve exponent 1/(2+2α+β)—including an uncapped 2/5 > 1/3 regime with ZERO output-count cap defeating literal conjunctions even on average—while a selector joins full-witness privacy with uncapped shallow-circuit & formula isolation.",
                  "First genuinely uncapped depth-2 regime strictly past 1/3, plus unified privacy-and-isolation.", "Uncapped 2/5 (>1/3) · joint privacy + uncapped isolation", also="60X:iso:joint_priv"),
            Piece("63X-priv", "iso:self_tlogt", "code play", 168, 11, "t log t privacy & priv coords",
                  "Self-contained O(t log t (log log t)⁴) privacy & transfer countermodels", "Distance-relative-to-data packed selection gave self-contained privacy in O(t log t (log log t)⁴) clauses alongside transfer countermodels.",
                  "64X removed the last polylog factor to reach self-contained Θ(t).", "Self-contained O(t log t (log log t)⁴) · countermodels", also="63X:iso:priv_coord"),
            Piece("63X", "iso_grow_deg:all", "wave code", 174, 11, "Growing deg · d = o(log n)",
                  "Lean-unlocked poly(k) split & diagonal puncture jump o(log log n) → o(log n)", "Polynomial-threshold whole-group field split + diagonal Boolean puncture yield 2^O(d²+(p−1)d+log p) all primes & 2^O(d) at p=2 (d=o(log n) at p=2, o(√log n) odd).",
                  "Already ported directly into 64W's nonproduct depth-2 rank construction!", "2^O(d) at p=2 (d=o(log n)) · 2^O(d²+(p−1)d) odd"),
            Piece("64X-iso", "iso:toeplitz_25", "code wave", 168, 11, "Toeplitz 2/5 & small-cube OR",
                  "Toeplitz 2/5 AC⁰[2] conditioning & reversible formula shrinkage reduction", "Random Toeplitz conditioning gives n^(−2/5+o(1)) at p=2 under joint independence + conditional all-prime cascade, while simultaneous formula shrinkage reduces arbitrary n^(3−ε) DM / n^(2−ε) B₂ isolation reversibly to a single residual OR on a small cube.",
                  "65X–66X moved to chain-intersection mass and adaptive full-kernel observation.", "Toeplitz 2/5 + cascade · reversible small-cube OR reduction", also="64X:iso:shrink_or"),
            Piece("64X", "iso_self_lin:all", "code", 178, 12, "Self-contained Θ(t) privacy!",
                  "Completely self-contained linear Θ(t) full-witness adaptive privacy!", "Two square-zero generators, a binary line-sum code, and an elementary link calculation achieve optimal linear Θ(t) clauses and variables for adaptive full-witness privacy from scratch—already ported into 65F!",
                  "Closes the self-contained linear full-witness privacy moonshot unconditionally.", "Self-contained Θ(t) clauses & vars · two square-zero generators", LANDMARK),
            Piece("65X-or", "iso:cert_or", "code play", 168, 11, "Shared-score OR & sat_only wall",
                  "Global small-cube OR correlation bound & counterexample to saturation alone", "Proves a global small-cube residual OR correlation bound under per-positive shared-score certificates, while refuting short-list saturation alone (sat_only).",
                  "66X separated small residual formula ORs from 65X shared-score certificates by 1/2−o(1)!", "Shared-score small-cube OR bound · sat_only counterexample", also="65X:sat_only:excluded"),
            Piece("65X", "iso:int_mass", "code wave", 174, 11, "Chain-mass 2/5 & 1/2 all primes",
                  "Chain-intersection mass drops joint independence to reach 2/5 & 1/2 all primes", "Guard-charged deletion expansion replaces 64X Loop 3's joint independence with chain-intersection mass (already ported into 66S!).",
                  "66X went further past divergent-frontier families via adaptive full-kernel observation.", "No joint indep. · 2/5 (p=2) & 1/2 (all primes) · zero count cap"),
            Piece("66X-or", "iso:cert_sep", "code play", 168, 11, "1/2−o(1) cert_or_sep wall (67L-X)",
                  "Small residual formula ORs sit at distance 1/2−o(1) from every 65X certified OR", "Proves ORs of ≤ 2^(t−1) small residual formulas can have distance 1/2 − o(1) from every permitted 65X shared-score certified OR, even with 65S virtual-residue defining equations & column distance (cemented in Round 67L-X Lean 4.36.0!).",
                  "68X cracked cert_or_sep directly using 𝔽₃ Walsh–Hadamard rigidity!", "1/2−o(1) shared-score OR separation · cert_or_sep · 65S STOP", also="66X:cert_or_sep:excluded"),
            Piece("66X", "iso:adapt_kern", "code wave", 174, 11, "Adaptive full-kernel · 1/2 (67L-X)",
                  "Adaptive full-kernel observation conquers divergent intersection frontiers", "Reading the entire kernel of an affine matrix adaptively conquers dependent families with divergent intersection frontiers in every order, reaching n^(−1/2+o(1)) for every fixed prime under short subspace containment (cemented in 67L-X Lean!).",
                  "68X removed containment probabilities via #175 screens & 67L-X relaxation!", "Adaptive full-kernel · 1/2 all primes · 2/5 Toeplitz · past 65X Loop 3"),
            Piece("68X-or", "iso:wh_rig_or", "code rank", 119, 24, "𝔽₃ WH rigidity!\nPast cert_or_sep",
                  "𝔽₃ Walsh–Hadamard rigidity breaks right past 66X's cert_or_sep affine-graph ORs!", "Operationalizes Cao–Qi–Wang (2612.21418v1) 𝔽₃ Walsh–Hadamard rigidity + #112 signed width reduction to prove polynomial-decay isolation for common-split low-𝔽₃-rank formula ORs—directly capturing the nonlinear mixed-residue virtPhi affine-graph families at distance 1/2−o(1) from every 65X certificate!",
                  "Zero characteristic mismatch; verified 0/0/3/2 (0 math P2s) by Carbon!", "𝔽₃ WH rigidity + #112 overlay · isolates cert_or_sep affine-graph ORs"),
            Piece("68X", "iso:nocont_kern", "rank sample", 119, 28, "No containment!\n1/(2+β) & 4/11",
                  "Containment-free adaptive kernel sampling (1/(2+β) + 4/11 alternating matrices)!", "Pairs #175 Talagrand screens with 67L-X's single-tier path-averaged relaxation to eliminate containment probabilities completely for isolation n^(−1/(2+β)+o(1)) under representation budget t^(β+o(1)), plus an independent 4/11 bound for correlated alternating matrices via even-layer interpolation (STOP 66S.jointsum via 𝔽₈₁ countermodel)!",
                  "Retires containment probabilities on adaptive kernel representations & clears 32,768 alternating matrices.", "Containment-free 1/(2+β) · 4/11 alt. matrices · 66S STOP", LANDMARK),
        ),
        Gap("X-top", "68X", "Connect picking one\nto solving any puzzle", "Link isolation to solving the puzzle",
            "Extend these limits to general efficient readers, then prove that an efficient solver would give a reader that breaks the limit.",
            "Picking one solution with a weak filter and deciding whether a solution exists are different tasks. The bridge is missing.", "General isolation lower bound + solver transfer needed"),
        (
            Gap("X-poly", "68X-or", "Drop common split\n→ formula ORs", "Lift 68X low-𝔽₃-rank formula-OR rigidity past common split to arbitrary small formulas",
                "68X broke 66X's cert_or_sep wall using 𝔽₃ Walsh–Hadamard rigidity + #112 signed width reduction across a common split. Lifting past a common split settles unrestricted De Morgan / B₂ residual formula ORs!",
                "Cracks cert_or_sep directly; arbitrary-split formula decomposition is the remaining OR gap.", "68X 𝔽₃ rigidity past cert_or_sep → arbitrary-split formulas", "cert_or_sep"),
            Gap("X-two", "68X", "Supply kernel rep.\nfor depth-2 AC⁰[p]", "Construct nullity-and-kernel representation for general private depth-2 AC⁰[p] readers",
                "68X eliminated containment probabilities via #175 screens + 67L-X relaxation (1/(2+β) & 4/11 on alternating matrices). Supplying the nullity-and-kernel-sample representation for arbitrary private depth-2 AC⁰[p] readers completes the >1/3 bound!",
                "Eliminates containment; representation construction for general readers is the remaining gap.", "68X containment-free kernel → general depth-2 AC⁰[p] rep."),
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
    "63F.boxuse": "63F-b2",
    "63S.guards": "63S-k",
    "63W.growq": "63W-fib",
    "63N.growq": "63N-path",
    "64W.growport": "64W-rk",
    "64F.mpcode": "64F-b2",
    "64S.binavail": "64S-k",
    "64X.gameor": "64X-iso",
    "64N.metricov": "64N-path",
    "65F.mpcode": "65F-b2",
    "65F.affb2": "65F-b2",
    "65N.metricov": "65N-path",
    "65N.tubecut": "65N-path",
    "65S.massavail": "65S-k",
    "65X.virteq": "65X-or",
    "66F.kernb2": "66F-b2",
    "66N.tubecut": "66N-path",
    "66N.digitcut": "66N-path",
    "66S.fracfrege": "66S-frege",
    "66S.massavail": "66S-frege",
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
