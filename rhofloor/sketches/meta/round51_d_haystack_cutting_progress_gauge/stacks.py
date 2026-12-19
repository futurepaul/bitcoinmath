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
            Piece("60F-b2", "formula:dense_mask", "wave sample", 168, 13, "Dense masks · N^(9/4)",
                  "Accommodate dense parities & jump to N^(9/4)", "Replaces pure d-juntas by d-juntas XORed with address-degree-≤k/16 polynomials carrying arbitrary full-payload coefficients—absorbing 59F's dense-parity obstruction and pushing freezing-free B₂ to Ω(N^(9/4)/k⁵).",
                  "Directly neutralizes the permutation-invariant dense-parity wall from Round 59.", "B₂ · freezing-free Ω(N^(9/4)/k⁵) with dense payload masks"),
            Piece("60F", "univ_06222:all", "wave sample", 119, 22, "Past 0.621 wall\n+ 0.6222k",
                  "Separate empirical charging breaks the 0.62121 ceiling", "Keeping actual samples through Cauchy and re-pricing singleton averages with distinct row dictionaries breaks 59F's two-threshold wall to 0.6222k for all m ≥ 1, while allowing N^(1/16) disjoint affine subtrees per test.",
                  "62L-D pinned 60F's ceiling at 0.622474; 63F broke past it via direct empirical retention.", "All m ≥ 1 · log T ≥ m + 3111/5000·k − O(√k)", also="60F:univ_06222:affine_sub"),
            Piece("63F-b2", "formula:whole_row", "wave sample", 168, 13, "k/10 whole rows · N^(9/4)",
                  "Row-block coding absorbs k/10 entire rows & half-row blocks", "Extends the freezing-free Ω(N^(9/4)/k⁵) explicit B₂ selector to arbitrary dense additive masks on any sets of up to k/10 entire rows, O(log k) overlapping half-row blocks, and short-description masks.",
                  "Adapts 60W's box-coloring idea directly into explicit full-basis formula lower bounds.", "B₂ · freezing-free Ω(N^(9/4)/k⁵) · k/10 whole rows + blocks"),
            Piece("63F", "univ_062259:all", "wave sample", 119, 22, "Past 62L ceiling\n+ 0.62259k",
                  "Direct empirical retention breaks Lean's 0.622474 ceiling", "Retaining the direct empirical bound breaks 62L-D's Lean-proved 0.622474 ceiling to m + 0.62258970k − O(√k) simultaneously for all m ≥ 1 (new ceiling 0.62258973) and allows ⌊N^(13/200)⌋ overlapping affine forms per test.",
                  "64F shattered this single-tuple ceiling by +0.020k using centered injective-anchor vector Bernstein.", "All m ≥ 1 · log T ≥ m + 0.62258970k − O(√k)", also="63F:univ_062259:overlap_aff"),
            Piece("64F-b2", "formula:mp_priv", "code sample", 119, 22, "Multiparty B₂\ncoded selector",
                  "Redesigned coded B₂ selector forces simultaneous recovery & privacy", "Constructs O(N²/k²) masks escaping 63F under every common payload recoding, defeated by a coded selector forcing any N²·2^√k formula to implement simultaneous cut recovery and adaptive multiparty privacy.",
                  "Sharply isolates the next unrestricted explicit B₂ obstruction beyond whole-row masks.", "Escaping O(N²/k²) masks · simultaneous recovery + privacy selector"),
            Piece("64F", "univ_06426:all", "sample wave", 119, 32, "Vector Bernstein\n+ 0.64263k!",
                  "Centered injective-anchor vector Bernstein leaps +0.020k toward 2k/3!", "Centering signed sums over injective anchor tuples with randomized index separation and vector Bernstein concentration shatters 63F's 0.62259 single-tuple ceiling to log T ≥ m + 0.64262964k − O(√k) simultaneously for all m ≥ 1 with zero row-read restriction (1,705 sides & 36,864 identities independently verified).",
                  "50× Round 63's gain—covering nearly half the remaining distance from 0.6226 to 2k/3 in one moonshot leap.", "All m ≥ 1 · log T ≥ m + 0.64262964k − O(√k) · (4−5v)(1+v)²=8v³", LANDMARK),
        ),
        Gap("F-top", "64F", "Prove every shortcut\nfails on one NP task", "Find a task no small circuit can solve",
            "First make repeated work costly for general formulas. Then show that even circuits that share every intermediate answer cannot solve one explicit, easily checked task with polynomial size.",
            "That last step would separate P from NP. A formula bound alone leaves sharing wide open.", "General KRW → new circuit argument needed · NP ⊄ P/poly would suffice"),
        (
            Gap("F-cost", "64F", "Close gap\nto 2k/3", "Push centered vector Bernstein past 0.64263k to 2k/3",
                "64F jumped +0.020k to 0.64262964k by centering injective anchor tuples and applying vector Bernstein. Next: push past Loop 4's converse to close the remaining 0.024k gap to m + 2k/3.",
                "Only 0.024k remains between 64F and the 2k/3 universal-composition summit.", "Past 64F 0.64263k → m + 2k/3", "ceil_60f"),
            Gap("F-xor", "64F-b2", "Multiparty\nto full B₂", "Turn 64F's multiparty-private selector into unrestricted B₂",
                "64F proved any small formula for its redesigned selector must implement simultaneous cut recovery and adaptive multiparty privacy. Turning that cut-privacy tension into a contradiction beats Nečiporuk.",
                "Replaces whole-row mask caps with a clean cut-privacy target.", "64F multiparty-private selector → unrestricted B₂ > n²/log n"),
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
            Piece("55N", "rcp:ent_union", "vc play", 118, 20, "Count entry\npatterns", "Count ways in, even across a wide boundary",
                  "A proof can have many entrances. What matters here is how many different combinations of entrances it can activate.",
                  "This removes the narrow-boundary requirement for two-test semantic proofs.", "Entrance-union VC ≤ q^β · N > q^((a−3−β−ε)k)"),
            Piece("56N-peg", "sp:arb_width", "vc", 96, 11, "Pattern cap", "Per-split limit on forced patterns",
                  "The first arbitrary-width proof limited how many rows could realize every pattern of forced answers at each split.",
                  "59N–60N bypassed original shattering via LP cancellation and pivot-rank bounds.", "Per-split partial shattering h = ⌊q^β⌋", PEG),
            Piece("56N", "sp:arb_width", "vc core", 178, 12, "Any number of tests", "Save as many comparisons as you like",
                  "The branching proof can keep an arbitrarily wide set of tests together and still need exponential size when forced patterns stay simple.",
                  "Width disappeared from the assumptions.", "Stored DAG SP · L > q^((a−4−β−ε)k)"),
            Piece("58N-tern", "tern_full21:excluded", "play core", 166, 11, "7 & 21-sign stalls",
                  "Even a full ternary oracle can stall", "Local ternary support tables hit an exact 7-sign stall; full ternary oracle stalled at 21 (narrowed to 10 in 60N).",
                  "Mapped the exact boundary where local replay needs global reasoning.", "Exact 7-sign local & 21-sign full-ternary oracle stalls", also="58N:tern_sup7:excluded"),
            Piece("58N", "sp:path_pot", "vc core", 174, 12, "Whole-path cap · a−3−β",
                  "One whole-path potential lifts arbitrary width", "A single path-information budget replaced per-split pattern caps and lifted arbitrary-width stored SP to a−3−β.",
                  "59N–60N replaced path shattering with LP multipliers.", "Stored SP L > q^((a−3−β−ε)k) · fresh width-2 slots", also="58N:rcp:fresh_slots"),
            Piece("59N-stall", "tern_full11:excluded", "play core", 166, 12, "11-sign stall & 6n cut",
                  "Full ternary oracle at 11 signs & 6n-vertex cut wall", "Narrowed full ternary-SAT oracle stall to [7, 11] and built a closed 6n-vertex auxiliary-input countermodel.",
                  "60N pushed past aux_6n with collision-only paths and narrowed the stall to [7, 10].", "Full ternary stall [7,11] · 6n-vertex closed countermodel", also="59N:aux_6n:excluded"),
            Piece("59N", "sp:lp_cancel", "rank core", 176, 12, "Shattering-free LP (L+1)N",
                  "LP cancellation drops original path shattering", "Actual LP multipliers forced (L+1)N > q^((a−2−ε)k) for arbitrary-width stored SP with zero original path-shattering cap.",
                  "60N tested the exact branching cost N and found both a 2^n inherited barrier and a proactive/re-expression collapse.", "Arbitrary-width stored SP · (L+1)N > q^((a−2−ε)k)"),
            Piece("60N-path", "rcp:coll_paths", "core play", 168, 13, "Collision paths & 10-sign stall",
                  "Collision-only paths, 10-sign stall, & failed-triple completeness", "Collision-only closure forces long simultaneous high-price paths at one common row (bypassing 59N's aux_6n modes); narrows full ternary oracle to [7, 10] (170 lines), pins exact 3h quaternary threshold, and proves failed-triple learning is complete at width 3.",
                  "Reduces exponential width-2 semantic DAG R(CP) vertices to a constant-step joint probability bound along one row.", "Common-row collision paths · [7,10] stall · 3h quat. · triple complete", also="60N:tern_full10:excluded"),
            Piece("60N", "sp:pivot_rank", "rank core", 119, 20, "Pivot rank &\n2^n LP wall",
                  "Depth-free pivot-rank bound & exact 2^n inherited LP barrier", "Low affine rank of queried pivots gives exponential pointer–color SP bounds with zero cancellation depth cap, while a width-4 (12n−1)-vertex SP tree forces 2^n leaves under inherited LP cancellation—collapsed to 2 cases proactively (and 4 leaves under internal re-expression!).",
                  "62L-C formalized this in Lean 4; 63N tested private carriers and semantic reuse.", "Depth-free pivot-rank SP · 2^n inherited wall vs. 2/4-leaf collapse", also="60N:lp_2n:excluded"),
            Piece("63N-path", "rcp:w4_4h", "core play", 119, 17, "Coll. wall\n& w4 4h",
                  "Collision-only uniform countermodel, antipodal [9,10], & width-4 4h", "O(h) binary inferences create genuinely routed shrinking intervals defeating uniform constant-step joint path estimates; all 90 signed contractions of the 10-sign witness close (antipodal [9,10]); width-4 failed quadruples + 1 quaternary suffice with exact quinary threshold 4h.",
                  "64N bypassed uniform pathwise bounds via adaptive residual-chain extraction.", "unif_coll countermodel · antipodal [9,10] · width-4 4h quinary", also="63N:unif_coll:excluded"),
            Piece("63N", "sp:proactive_tr", "rank core", 119, 18, "Private carriers &\nrank-0 reuse",
                  "Private-carrier rank-n wall under (1) & proactive tradeoff", "Private carriers force minimum queried rank n and 2^n cells even under arbitrary internal domination (1), while the hostile referee discovered a rank-0, 1-leaf semantic-search-reuse bypass outside (1).",
                  "64N upgraded this to weighted semantic compilation (7a) with zero rank/depth cap.", "Private-carrier wall under (1) · proactive tradeoff · rank-0 reuse", also="63N:priv_carr:excluded"),
            Piece("64N-path", "rcp:bnd_overlap", "core play", 119, 22, "Bounded-overlap\nexp. R(CP)",
                  "Adaptive residual-chain extraction gives exponential width-2 R(CP)", "Skips adaptively chosen regions at every step to force an s-vertex residual chain costing ≤ V^s choices regardless of length—yielding an exponential width-2 semantic DAG R(CP) bound (21) for arbitrary within-group reuse & bounded between-group overlap.",
                  "Moves width-2 DAG R(CP) cleanly past 63N's uniform collision-only countermodel.", "Adaptive residual chains · exponential width-2 R(CP) (21)"),
            Piece("64N", "sp:wt_sem_comp", "rank core", 119, 28, "Rank/depth-free\nSP (7a) + Σ2^j a_j",
                  "Weighted semantic-compilation SP (7a) & Opus 5.5 rank-1 Σ2^j a_j discovery", "Pays for semantic correctness at entire search-routine boundaries with zero pivot-rank or cancellation-depth term, while Opus 5.5's hostile referee proved thresholding the single binary-weighted form Σ2^j a_j collapses 64N's private-pebbling obstruction to rank 1 under (7a)!",
                  "Confirms (7a) is NOT blocked by peb_proof and hands Round 65N a concrete binary-weighted outer-test weapon.", "Weighted bound (7a) no rank/depth cap · rank-1 Σ2^j a_j bypass", LANDMARK, also="64N:peb_proof:excluded"),
        ),
        Gap("N-top", "64N", "Rule out short proofs\nin every system", "From one proof language to all of them",
            "Handle unrestricted branching and deduction, then find an argument that rules out a polynomial bound for every efficient proof system for tautologies.",
            "The universal statement would give NP ≠ coNP. Even a complete result for one geometric system would leave that leap.", "All Cook–Reckhow systems → NP ≠ coNP ⇒ P ≠ NP"),
        (
            Gap("N-cap", "64N", "Binary-weighted\nΣ2^j a_j in (7a)", "Deploy binary-weighted affine outer tests inside (7a)",
                "Opus 5.5's referee showed thresholding Σ2^j a_j collapses 64N's proof-test pebbling obstruction to rank 1 inside (7a). Harness full affine outer tests to push arbitrary-width stored SP past peb_proof.",
                "Direct live breakthrough weapon from Round 64N's cross-model Opus 5.5 audit.", "64N (7a) + Σ2^j a_j → unrestricted stored SP", "peb_proof"),
            Gap("N-reuse", "64N-path", "Drop overlap\ncap on (21)", "Remove bounded-overlap cap on adaptive residual chains",
                "64N bypassed 63N's uniform collision-only wall with adaptive residual-chain extraction (21) for bounded-overlap groups. Drop the overlap cap (or port 64W's pattern metric) for unrestricted width-2 R(CP).",
                "Single remaining cap between 64N's exponential (21) and unrestricted width-2 R(CP).", "64N adaptive residual chains → drop between-group overlap cap", "unif_coll"),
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
            Piece("55S", "frege_replay:prop_quota", "play sample", 161, 14, "Pay by group size", "Give larger groups a bigger budget",
                  "Sharing the available checks in proportion to group size raises the cost of even the most economical proofs.",
                  "Written size and shared size both improve at every fixed depth of three or more.", "Depth 3 · written 32/19 · shared 38/25 · edits 19/14"),
            Piece("56S-drop", "lines:pair_drop", "sample core", 162, 13, "Track paired losses", "Two losses can share a cause",
                  "In closed Res(MOD₆), sampling pairs lets a large class of pair-sum steps drop out of the bill entirely.",
                  "58S–60S lifted this to arbitrary coefficients at every fixed & growing arity.", "Res(MOD₆) · N(b^(7/4)√L + R) = Ω(b⁴)"),
            Piece("56S-peg", "frege_replay:pure_lines", "play", 96, 13, "Edit cap", "Nonlocal edits needed a cap",
                  "56S gave pure line counts by capping nonlocal edited children.",
                  "58S–60S moved through overlapping, 2-layer, and split-flow 3-layer dense edits.", "Nonlocal purchase cap · 56S L15–19", PEG),
            Piece("56S", "frege_replay:pure_lines", "play sample", 174, 14, "Count lines alone", "Even short lines have to be numerous",
                  "For three layers, the proof needs superlinearly many lines even when we stop charging for each written symbol, under a nonlocal edit cap.",
                  "Separated step count from written size for the first time in this lane.", "Depth-3 lines or distinct gates · Ω((B/L)^(3/2))"),
            Piece("58S-k", "lines:arity_k", "core sample", 168, 14, "Fixed-arity sums free",
                  "Exempt all fixed-arity sums & use mean dimension", "Weighted-core hypergraph peeling exempted every fixed-arity k unit-coefficient sum in closed Res(MOD₆).",
                  "59S–60S extended this to growing arity and arbitrary coefficients.", "N(b^(2−1/(2k))√L + R) = Ω_k(b⁴) · mean dim r̄", also="58S:lines:mean_dim"),
            Piece("58S", "frege_replay:overlap_vert", "play core", 176, 14, "Overlapping edits · n^(6/5)",
                  "Pure lines with zero matching or component cap", "Routing a hidden expander through 3-link subdivisions let arbitrary overlapping bounded-site vertical edits run free at Ω(n^(6/5)/L^(12/5)).",
                  "59S–60S reached dense 2-layer and split-flow 3-layer edits at n^(3/2).", "Depth-3 pure lines & gates · Ω(n^(6/5)/L^(12/5))"),
            Piece("59S-k", "lines:grow_k", "core sample", 168, 15, "Growing k & arb. pair coeffs",
                  "Unbounded arity k & arbitrary pair coefficients", "Extended unit-coefficient exemption to growing arity k and arbitrary pair coefficients to Ω(B^(2.002)).",
                  "60S generalized arbitrary coefficients to ALL fixed & growing arities and capped common erasures.", "Growing k ≤ L/(100 log L) · arb pair coeffs Ω(B^(2.002))", also="59S:lines:arb_coeff2"),
            Piece("59S", "frege_replay:dense_2l", "play core", 176, 15, "Dense 2-layer · Pure n^(3/2)",
                  "Dense vertical & 2-layer edits hit pure n^(3/2)", "Star-cloud routing removed horizontal spacing and proved pure depth-3 Ω((n/L⁴)^(3/2)) under dense vertical & 2-of-3 horizontal edits.",
                  "60S extended pure n^(3/2) to all three horizontal layers under split-flow folding.", "Pure depth-3 Ω((n/L⁴)^(3/2)) · spacing-free", also="59S:frege_replay:no_spacing"),
            Piece("60S-k", "lines:arb_coeff_k", "core sample", 119, 26, "Any coeffs · all k\n& erasure cap",
                  "Arbitrary Z/6Z coefficients at all k & common-erasure cap", "Closed Res(MOD₆) arbitrary Z/6Z coefficients now scale to every fixed arity and growing k (Ω(b^(2+1/(1024k⁴))) = ω(n²) with different prime dictionaries), AND a revised witness-dimension bound limits compulsory common erasures to O(b₀^(1−ε)L).",
                  "Neutralizes 59S's common-erasure referee obstruction and breaks the pair-arity cap for arbitrary coefficients.", "Any Z/6Z coeffs at all k · erasure cost O(b₀^(1−ε)L)", also="60S:lines:erasure_cap"),
            Piece("60S", "frege_replay:split_3l", "play core", 119, 26, "All 3 layers dense\nSplit-flow n^(3/2)",
                  "Split-flow routing handles edits dense on all 3 layers", "Simultaneous 3-layer flow splitting yields pure depth-3 Ω((n/L⁴)^(3/2)) lines & distinct gates (all fixed h≥3) even when edits are dense on every horizontal layer and all verticals, paired with a linear-size obstruction to all short split-flow routings.",
                  "63S bypassed affine-prefix flow_lin via nonlinear lifts and sharpened the switch barrier.", "All-3-layer split-flow Ω((n/L⁴)^(3/2)) · linear flow_lin wall", also="60S:flow_lin:excluded"),
            Piece("63S-k", "lines:two_rad_align", "core sample", 119, 18, "Dict-free Res(MOD₆)\ninner-dim test",
                  "Dictionary-free inner-dimension criterion for arbitrary mod-6 rows", "Drops 60S's sparse-distance dictionary & uncolored-loss assumptions via a two-radius inner-dimension criterion covering arbitrary dense rows and all tables, adapting 60F's original-draw split.",
                  "64S strengthened pairwise alignment to simultaneous a-subset alignment.", "Arbitrary dense mod-6 rows · all tables · dictionary-free inner dim"),
            Piece("63S", "frege_replay:nonlin_flow", "play core", 119, 20, "Nonlinear lifts &\nswitch wall",
                  "Nonlinear Frege flow lifts past affine flow_lin + unbounded-route switch wall", "Nonlinear edge splitting with triangle corrections and prime pretesting passes affine-prefix obstructions at depth-3 Ω((n/L⁴)^(3/2)), while a stronger linear-size family defeats unbounded locally readable switch routings.",
                  "64S defeated vis_switch with a non-routing saturation game.", "Nonlinear triangle lifts n^(3/2) · unbounded vis_switch barrier", also="63S:vis_switch:excluded"),
            Piece("64S-k", "lines:sim_align", "core sample", 119, 22, "Simultaneous align\n& avail. barrier",
                  "Simultaneous a-demand alignment & sound quadratic availability failure", "Strengthens pairwise alignment in closed Res(MOD₆) to simultaneous alignment across every a=⌊L^(1/4)⌋ demand subset, paired with a sound quadratic input derivation sustaining dense alignment while failing an availability test.",
                  "Pinpoints the availability test as the exact separator between sound derivations and refutations.", "Simultaneous a-alignment · sound quadratic avail_quad barrier", also="64S:avail_quad:excluded"),
            Piece("64S", "frege_replay:sat_game", "play core", 119, 32, "Non-routing game\npast vis_switch",
                  "Non-routing saturation game defeats vis_switch at pure depth-3 n^(3/2)", "A game on the original graph for sums of nested modular tests with private additions never places or follows a hidden edge—giving pure depth-3 exponent 3/2 (superlinear at all fixed h≥3) for linear-size edited prefixes defeating even unbounded visible-switch representations under monitored edges.",
                  "First genuinely non-routing pure-line Frege mechanism breaking past vis_switch.", "Non-routing saturation game · depth-3 n^(3/2) past vis_switch", LANDMARK),
        ),
        Gap("S-top", "64S", "Outgrow every\nefficient proof system", "Can any proof language stay short?",
            "First push modular proofs beyond every fixed polynomial. Then find a reason every efficient proof checker must sometimes need a very long proof.",
            "This second step would give NP ≠ coNP. Changing the proof language could still defeat every bound here.", "No polynomially bounded propositional proof system ⇒ NP ≠ coNP"),
        (
            Gap("S-edits", "64S", "Drop monitored\nedge cap", "Extend 64S's saturation game past monitored edges",
                "64S defeated unbounded visible-switch routings via a non-routing saturation game under monitored edges (referee noted a 5-row matching-only switch cube outside monitored edges). Drop the monitored-edge restriction for unrestricted dense Frege lines.",
                "Only the monitored-edge hypothesis separates 64S's non-routing game from general edits.", "64S saturation game → bypass 5-row matching-only cube", "vis_switch"),
            Gap("S-drops", "64S-k", "Turn avail. fail\ninto refutation LB", "Exclude aligned derivations in sound closed Res(MOD₆) refutations",
                "64S constructed a sound quadratic derivation sustaining dense alignment while failing a specific availability test. Proving full closed refutations cannot evade that availability test closes unrestricted ω(n²) Res(MOD₆).",
                "Sharpens the exact gap between local soundness and refutation availability.", "64S avail_quad → sound refutation impossibility", "avail_quad"),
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
            Piece("55W", "thr:cert_margin", "wave rank", 168, 14, "Keep only the verdict", "The winner is easier than the score",
                  "A full numerical score can be very hard to compress. A much simpler approximation can still get the final yes or no right most of the time.",
                  "This bypasses the earlier obstacle for raw scores on the same random family of voters.", "Approximate decision rank O(n²) · M = ⌊n^(11/4)⌋"),
            Piece("56W-orders", "thr:priv_ord", "rank", 171, 13, "Read in any order", "Each reader can choose its own order",
                  "We can estimate agreement faster than exhaustive search even when different programs read the inputs in completely different orders.",
                  "58W–59W scaled private-window products to polynomial length and width n^(1/2−ε) with exact counting.", "Logarithmic product length · 2^(n−Ω(n^(7/8)))"),
            Piece("56W-rank", "l2_rank_d3:excluded", "rank", 160, 14, "Depth-3 parity resists splits", "The last bit defeats every balanced split",
                  "Ask whether the vote total is odd. Even a huge low-rank approximation misses almost all the signal across every balanced split.",
                  "Held for three layers; 58W answered the two-layer question directly above.", "Depth 3 · L² error squared ≥ 1−o(1) at rank 2^((1−ε)s)"),
            Piece("56W-peg", "thr:central_ltf", "wave", 96, 13, "Preset weights", "Subspaces before 58W",
                  "56W's fastest central estimate required fixed weights or preselected low-dimensional subspaces.",
                  "Retired by 58W–60W's deterministic arbitrary-weight frames.", "Pre-58W subspace peg · retired by 58W–60W", PEG),
            Piece("56W", "thr:central_ltf", "wave rank", 176, 14, "Fast estimates at a tie", "A fast estimate even at a tie",
                  "For a random collection of dense majority gates, we can estimate agreement at every cutoff, even right in the middle.",
                  "58W–60W removed preset weights, randomness, and the cubic size cap.", "Pair CAPP · θ = Mμ included · subspaces 2^(n^(1/2+o(1)))"),
            Piece("58W-rank", "l2_rank_d2:excluded", "rank wave", 119, 24, "Depth-2 L² rank\n2^(log² n)",
                  "Two layers resist every balanced split", "An explicit two-layer threshold of fewer than n² signed majorities defeats every rank-2^o(log² n/log log n) approximation on EVERY balanced input split.",
                  "Shows quasipolynomial rank cannot compress general depth-2 THR∘MAJ, while 59W–60W compress structured coherent banks.", "Explicit depth-2 THR∘MAJ · tight rank 2^Θ(log² n/log log n)"),
            Piece("58W", "thr:all_rm", "wave rank", 178, 15, "ALL real weights · random",
                  "Fast estimates for EVERY real weight vector", "Peeling degree-1 and full-parity waves gave quasipolynomial certified pair-CAPP simultaneously for every adaptive real weight vector up to n^(3−γ) voters.",
                  "59W–60W derandomized the bank and broke the cubic size ceiling.", "All w ∈ ℝᴹ, M ≤ n^(3−γ) · poly-window 2^(n−Ω(n^(5/8)))", also="58W:thr:poly_win"),
            Piece("59W-win", "thr:exact_win", "rank wave", 168, 16, "Exact n^(1/2−ε) windows",
                  "Exact counting for wide private windows & subexponential rank", "Products of 2⌊n^(1/4)⌋ private-window comparisons up to width n^(1/2−ε) can be counted EXACTLY in 2^(n−Ω(n^(1/4+ε))) time, plus subexponential rank for extended banks.",
                  "Directly transfers to advice-free P ⊆ E^NP average-case hardness.", "Exact count 2^(n−Ω(n^(1/4+ε))) · subexp rank 2^O(n^(γ/100))", also="59W:thr:subexp_rk"),
            Piece("59W", "thr_det:all", "wave rank", 176, 17, "Deterministic banks · n^(3−γ)",
                  "Poly-time deterministic banks + explicit error rate", "Deterministic polynomial-time dense majority banks up to M ≤ n^(3−γ) with quasipolynomial pair-CAPP for all adaptive real weights and error O_γ((log log n)^(−1/200)).",
                  "60W smashed the cubic M=n³ wall to ANY fixed polynomial size M≤n^A and sped up error exponentially to inverse-polylog.", "Poly-time det. M ≤ n^(3−γ) · error O_γ((log log n)^(−1/200))"),
            Piece("60W", "thr_poly:all", "wave rank", 119, 28, "Any poly M = n^A\nMixed · polylog err",
                  "Any polynomial bank size, mixed magnitudes, varying cutoffs, & polylog error", "Deterministic poly-time coherent block-partition banks of ANY fixed polynomial size M ≤ n^A (including M=n⁴!) with mixed block magnitudes, varying central cutoffs, degree-<r shifts, and ALL adaptive real top weights get quasipolynomial pair-CAPP with explicit inverse-polylog error, a single all-split n^(polylog n) approximant, and advice-free P ⊆ E^NP hardness.",
                  "63W dropped the common magnitude partition completely via lattice nonresonance + rare rows.", "Any poly M ≤ n^A · mixed mags · central cutoffs · error (log n)^(−c)"),
            Piece("63W-fib", "thr:walsh_fib", "wave rank", 119, 18, "Walsh fibers\nc√n log n",
                  "Growing depth-2 Walsh fibers + exact c√n log n private windows", "Realizes growing signed Walsh fibers inside a full-support depth-2 circuit with superpolynomial spectral cancellation and pushes exact private-window counting past √n to c√n log n.",
                  "64W moved past product banks via 63X's growing-degree puncture.", "Growing Walsh fibers · exact c√n log n windows", also="63W:thr:win_sqrt_log"),
            Piece("63W", "thr_nonunif:all", "wave rank", 119, 20, "Nonuniform LTF\n+ rare-row CAPP",
                  "No common magnitude partition + arbitrary-weight rare rows", "Poly-time simultaneous lattice nonresonance test gives deterministic quasipolynomial pair-CAPP for arbitrary flat nonuniform magnitude profiles + colored rare rows.",
                  "64W dropped EVERY bottom-bank test completely.", "No common blocks · lattice nonresonance · colored rare rows"),
            Piece("64W-rk", "thr:nonprod_rk", "code rank", 119, 24, "Nonproduct rank\n2^(log² n)",
                  "Nonlinear nonproduct depth-2 rank via 63X growing-degree puncture", "Ports 63X's growing-degree puncture into a cyclic nonlinear permutation to build an explicit nonproduct depth-2 family with all-balanced-split rank 2^Ω(log² n/log log n) (24,310 splits checked) and a matching symmetric-score ceiling.",
                  "First live port of 63X's growing-degree puncture into Threshold Circuits.", "Nonproduct cyclic permutation · rank 2^Ω(log² n/log log n) + ceiling"),
            Piece("64W", "thr_arbbank:all", "sample rank", 119, 34, "ZERO bank test!\nArbitrary LTFs",
                  "Deterministic 2^(n−n^Ω(1)) pair-CAPP with ZERO bottom-bank test!", "Measures output-pattern Hamming distances and actual halfspace intersections to get deterministic 2^(n−n^Ω(1)) certified pair-CAPP for n^A simultaneous ARBITRARY halfspaces (repeated, sparse, resonant, lattice, or rare!) with high-prob coverage over typical top vectors & EVERY post-draw cutoff (659,552 pairs checked).",
                  "Eliminates every bottom-bank restriction—only the worst-case top-weight quantifier remains.", "ZERO bottom-bank test · 2^(n−n^Ω(1)) · all post-draw cutoffs", LANDMARK),
        ),
        Gap("W-top", "64W", "Turn counting into\na hard NP problem", "Make fast counting rule out all small circuits",
            "Extend the speedup to much richer circuits and turn it into a task in NP that no polynomial-size circuit can solve.",
            "The current transfers cover particular circuit classes. Getting the right hard problem and removing those limits are both big gaps.", "Beyond TC⁰ and E^NP transfers · target NP ⊄ P/poly"),
        (
            Gap("W-arb", "64W", "Worst-case\ntop weights", "Lift 64W's zero-bank-test CAPP to worst-case top weights",
                "64W eliminated EVERY restriction on the bottom LTF bank (n^A arbitrary halfspaces, all post-draw cutoffs) for typical top vectors. Upgrading typical top weights to worst-case top vectors settles general depth-2 THR∘THR pair-CAPP!",
                "Single quantifier remaining for completely unrestricted depth-2 THR∘THR pair-CAPP.", "Typical top weights → worst-case top weights"),
            Gap("W-exp", "64W-rk", "Past symmetric\nscores?", "Move beyond symmetric scores for depth-2 L² rank fork",
                "64W ported 63X's growing-degree puncture into a nonproduct depth-2 circuit yet proved a matching 2^(log² n/log log n) ceiling for all coupled symmetric scores. Break symmetric scoring to test 2^(n^Ω(1)).",
                "Decides whether low-rank compression can crack general two-layer threshold circuits.", "Non-symmetric depth-2 THR∘THR · 2^(log² n/log log n) vs. 2^(n^Ω(1))", "l2_rank_d2"),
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
            Piece("55X", "iso_deg_d:all", "code core", 189, 16, "Every fixed degree · 1/n", "One page covers every fixed degree",
                  "One short argument shows that every fixed-degree list of polynomial rejection tests hits the same one-in-n limit on these puzzles.",
                  "The proof covers every fixed prime and degree in one stroke. Reversing which test result counts as rejection changes the problem.", "Punctured phase · Θₚ,ᴰ(1/n) on linear-size 3-CNFs", LANDMARK),
            Piece("56X-code", "iso:subquad_sec", "code", 170, 14, "Hide a solution’s trail", "Keep the hidden choices private",
                  "A code hides a constant fraction of records even from someone who knows a full solution and chooses what to inspect next.",
                  "Dropped clauses from quadratic to t^(1+ε); 59X hit optimal linear O(t) and 60X joined it with uncapped isolation.", "Schur-square AG codes · O_ε(t^(1+ε)) clauses"),
            Piece("56X-depth", "iso:ac0p_2dm3", "code play", 119, 24, "Three layers\n1/5 → 1/3", "A different filter for every candidate",
                  "Even if each candidate gets its own shallow circuit, the chance of isolating a winner shrinks. For three layers, the exponent improves from a fifth to a third.",
                  "60X reached an uncapped 2/5 > 1/3 regime for private modular directions; unrestricted depth-2 still sits at 1/3.", "AC⁰[p] · d ≥ 3 · n^(−1/(2d−3)+o(1))"),
            Piece("56X", "iso:demorgan_2", "wave code", 174, 15, "Bigger filters · near n²", "Much bigger formulas still miss",
                  "Even an AND/OR formula with nearly n² leaves fails with polynomially small success on some puzzles.",
                  "58X–60X broke past n² to n³ DM / n² B₂ and polynomial treewidth.", "De Morgan · n^(2−ε) leaves · polynomially small success"),
            Piece("58X-sec", "iso:log3_sec", "code", 168, 14, "Hide trail · t log³ t",
                  "Near-linear clauses hide a full solution", "Ordinary Reed–Solomon codes plus a rank-1 lift hid a constant fraction of records adaptively in O(t log³ t) clauses.",
                  "59X removed the last log³ t factor to reach optimal linear Θ(t) clauses.", "O(t log³ t) clauses · count-capped AC⁰[p] 1/(2d−4)", also="58X:iso:count_half"),
            Piece("58X", "iso:b2_n2_dm3", "code wave", 174, 15, "n³ DM & n² any gates",
                  "Much bigger formulas—even with XOR—still fail", "Unrestricted n^(3−ε) De Morgan and n^(2−ε) full-basis B₂ formulas achieve at most O_ε(1/log n) isolation.",
                  "59X–60X proved 1/log n holds even on planar 3-component table relaxations while lifting polynomial decay to polynomial treewidth.", "n^(3−ε) DM & n^(2−ε) B₂ at O_ε(1/log n)"),
            Piece("59X-for", "iso:forest_comp", "code wave", 168, 15, "Forest structure · exp counts",
                  "Forest components beat count caps & pushed depth-2 past 1/3", "Permitted exponentially many distinct positive counts with polynomial formula decay and depth-2 exponent > 1/3.",
                  "60X generalized forests to arbitrary polynomial treewidth (separated already at width 3).", "Forest exp counts · depth-2 1/(2+β/2)", also="59X:table_log:excluded"),
            Piece("59X", "iso_lin_sec:all", "code", 178, 16, "Optimal O(t) full-witness privacy",
                  "Linear O(t) clauses hide a full witness adaptively", "Using Li's multiplicative-code theorem (2612.16305v1) achieves optimal linear Θ(t) variables and clauses for adaptive full-witness privacy with bit-for-bit preservation.",
                  "60X combines this directly with uncapped shallow-circuit/formula isolation plus a self-contained near-linear option.", "Linear Θ(t) clauses & vars · Li Thm 1.3", LANDMARK, also="59X:bulk_conj:excluded"),
            Piece("60X-tw", "iso:treewidth", "code wave", 119, 26, "Poly treewidth\n& planar log wall",
                  "Polynomial-treewidth isolation & planar 3-component table ceiling", "Extends polynomial decay at n^(3−ε) De Morgan and n^(2−ε) full-basis B₂ from forests to graphs of ANY polynomial treewidth (width 3 already separates from forests), while proving planar 3-component graphs already realize the full Θ(1/log n) table countermodel.",
                  "Maps the exact graph boundary of table-moment proofs: poly treewidth passes, planar 3-component fails.", "Any poly treewidth poly decay · planar 3-comp. Θ(1/log n) wall", also="60X:planar_log:excluded"),
            Piece("60X", "iso:priv_mod25", "code play", 182, 18, "Uncapped 2/5 & joint privacy",
                  "Uncapped 2/5 > 1/3 depth-2 regime & simultaneous linear privacy", "Candidate-private modular directions & sparse perturbations achieve exponent 1/(2+2α+β)—including an uncapped 2/5 > 1/3 regime with ZERO output-count cap defeating literal conjunctions even on average—while a selector joins full-witness privacy with uncapped shallow-circuit & formula isolation.",
                  "First genuinely uncapped depth-2 regime strictly past 1/3, plus unified privacy-and-isolation.", "Uncapped 2/5 (>1/3) · joint privacy + uncapped isolation", also="60X:iso:joint_priv"),
            Piece("63X-priv", "iso:self_tlogt", "code play", 119, 18, "t log t privacy\n& priv coords",
                  "Self-contained O(t log t (log log t)⁴) privacy & transfer countermodels", "Distance-relative-to-data packed selection gave self-contained privacy in O(t log t (log log t)⁴) clauses alongside transfer countermodels.",
                  "64X removed the last polylog factor to reach self-contained Θ(t).", "Self-contained O(t log t (log log t)⁴) · countermodels", also="63X:iso:priv_coord"),
            Piece("63X", "iso_grow_deg:all", "wave code", 119, 22, "Growing deg\nd = o(log n)!",
                  "Lean-unlocked poly(k) split & diagonal puncture jump o(log log n) → o(log n)", "Polynomial-threshold whole-group field split + diagonal Boolean puncture yield 2^O(d²+(p−1)d+log p) all primes & 2^O(d) at p=2 (d=o(log n) at p=2, o(√log n) odd).",
                  "Already ported directly into 64W's nonproduct depth-2 rank construction!", "2^O(d) at p=2 (d=o(log n)) · 2^O(d²+(p−1)d) odd", LANDMARK),
            Piece("64X-iso", "iso:toeplitz_25", "code wave", 119, 24, "Toeplitz 2/5 &\nsmall-cube OR",
                  "Toeplitz 2/5 AC⁰[2] conditioning & reversible formula shrinkage reduction", "Random Toeplitz conditioning gives n^(−2/5+o(1)) at p=2 with exponentially many private parity-test groups under joint independence + conditional all-prime depth cascade (9b), while simultaneous formula shrinkage reduces arbitrary n^(3−ε) DM / n^(2−ε) B₂ isolation reversibly to a single residual OR on a small cube.",
                  "Compresses unrestricted superquadratic formula isolation down to one clean small-cube OR target.", "Toeplitz 2/5 + cascade · reversible small-cube OR reduction", also="64X:iso:shrink_or"),
            Piece("64X", "iso_self_lin:all", "code", 119, 34, "Self-contained\nΘ(t) privacy!",
                  "Completely self-contained linear Θ(t) full-witness adaptive privacy!", "Two square-zero generators, a binary line-sum code, and an elementary link calculation achieve optimal linear Θ(t) clauses and variables for adaptive full-witness privacy with unique traces and simultaneous upgrades—removing BOTH Li's external theorem (59X) and 63X's polylog overhead from scratch!",
                  "Closes the self-contained linear full-witness privacy moonshot unconditionally.", "Self-contained Θ(t) clauses & vars · two square-zero generators", LANDMARK),
        ),
        Gap("X-top", "64X", "Connect picking one\nto solving any puzzle", "Link isolation to solving the puzzle",
            "Extend these limits to general efficient readers, then prove that an efficient solver would give a reader that breaks the limit.",
            "Picking one solution with a weak filter and deciding whether a solution exists are different tasks. The bridge is missing.", "General isolation lower bound + solver transfer needed"),
        (
            Gap("X-poly", "64X-iso", "Crack residual\nsmall-cube OR", "Prove the residual small-cube OR lower bound from 64X",
                "64X reduced arbitrary n^(3−ε) De Morgan and n^(2−ε) B₂ formula isolation reversibly to a single residual OR of 2^O(t) sublinear formulas on a small cube. Proving that residual OR lower bound breaks planar_log!",
                "Sharpens unrestricted superquadratic formula isolation to one concrete small-cube OR.", "64X reversible shrinkage → small-cube residual OR", "planar_log"),
            Gap("X-two", "64X-iso", "Drop Loop 3\nindep. cap", "Remove joint-independence cap in 64X Toeplitz conditioning",
                "64X Toeplitz conditioning achieves n^(−2/5+o(1)) with exponentially many private parity-test groups + conditional all-prime cascade (9b) under Loop 3's joint independence test. Dropping Loop 3 yields unrestricted depth-2 AC⁰[p] > 1/3.",
                "Single missing condition between 64X Toeplitz conditioning and unrestricted depth-2 > 1/3.", "64X Toeplitz 2/5 → drop Loop 3 joint independence"),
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
