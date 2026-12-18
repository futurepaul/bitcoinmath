"""Referee-owned comparisons. A key fixes the question before a hunt."""
from dataclasses import dataclass
from itertools import product

# Two rows in binary order, three columns in ternary order.
TABLES = frozenset(product(("00", "01", "10", "11"), repeat=3))
MIXED = frozenset(t for t in TABLES if {"01", "10"} <= set(t))
CHAIN = TABLES - MIXED
CONSTANT = frozenset(t for t in TABLES if len(set("".join(t))) == 1)


@dataclass(frozen=True)
class Goal:
    title: str
    next: str
    # Each admitted result covers named cases of this question only.
    # Empty tuples are real results outside the comparison.
    cases: dict
    mode: str = "model"


def target(title, pivot, success, *outside):
    return Goal(title, pivot, {success: ("yes",), **dict.fromkeys(outside, ())})


def stop(title, pivot):
    return Goal(title, pivot, {"excluded": ("yes",)}, "method")


GOALS = {
    "ip": Goal("IP₅ depth 3 · 2^Ω(√N) distinct ANDs, arbitrary tests, uniform error ≤ 1/100",
               "Charge actual ANDs on both switch orientations. One term can encode Disjointness.",
               {"chain.cqw": CHAIN, "chain.geometry": CHAIN, "mixed": MIXED, "all": TABLES,
                "rank": (), "tensor": (), "equality": (), "tradeoff": ()}, "tables"),
    "eq": target("IP₅ · 18 mixed tables, equality-type binary terms, error ≤ N⁻ᵃ",
                 "Remove the equality promise and retain a superlinear term count.", "superlinear"),
    "rank": target("IP₅ XOR · both polynomial native ranks Ω(N log N), error 1/100",
                   "Obtain a power gain at constant error or charge gates.", "constant", "exact"),
    "sp": target("Pointer–color · width-2 stored-context DAG SP, q^Ω(q), all coefficients",
                 "General SP still needs joint certificates using more than two signs.", "all", "range", "width3_up"),
    "rcp": target("Pointer–color · unrestricted Boolean-semantic width-2 DAG R(CP), q^Ω(q)",
                  "Close deep independent matching trees and large-VC entrance unions uniformly.",
                  "all", "diagonals", "records", "edges", "treewidth", "profiles", "range", "routing", "up", "contract",
                  "scc", "match_charge", "sep_reuse", "strahler", "superpoly_mc", "ent_union", "cond_match"),
    "lines": Goal("Mod-5 expander · syntactic Res(MOD₆) DAG lines, ω(n²)",
                  "Charge deriving companion deleting sides when distinct low-overlap demands share a near-quadratic drop set.",
                  {"thin": (), "closed4": (), "wide_vol": (), "sim_death": ()}, "bound"),
    "nodes": Goal("Mod-5 expander · depth-2 AC⁰[6]-Frege written nodes, ω(n²)",
                  "At depth 3 a computed child can defeat the affine query reduction.", {}, "bound"),
    "frege": target("Mod-5 expander · unrestricted depth-h (h≥3) AC⁰[6]-Frege superlinear written tree size",
                    "Push depth-h exponent past n² or remove written-tree charge toward line count.", "all"),
    "frege_dag": target("Mod-5 expander · unrestricted depth-h (h≥3) AC⁰[6]-Frege shared formula-DAG size, superlinear",
                        "Eliminate temporary center affordability to move toward pure line count.", "all",
                        "lines_edits"),
    "frege_replay": target("Mod-5 expander · unrestricted depth-h (h≥3) AC⁰[6]-Frege strictly past Davenport preprocessing rates",
                           "Maintain retractable comparisons on long append chains without triggering 55S's relative-certificate wall.", "all", "prop_quota"),
    "space": Goal("All fan-in-two circuits · o(B) ordinary space by depth window",
                  "Remove the bounded-near-degree promise at D=o(Bu).",
                  {"Bv": ("Bv",), "Bu/v": ("Bv", "Bu/v"), "Bu": ("Bv", "Bu/v", "Bu"),
                   "bank": (), "near": ()}),
    "formula": target("Explicit unrestricted B₂ formulas · ω(n²/log n)",
                      "Force a cheap simultaneous statistic leaving certifiable pieces in an arbitrary full-basis tree.", "explicit",
                      "variation", "hardwired", "overlap", "masks", "arcsine_few", "no_i_no_h2"),
    "xor": target("Random G · unrestricted two-copy XOR composition, Ω(d·2ᵏ/log k)",
                  "Replace translation dimension d by a genuine outer-size multiplier.", "dimension", "universal"),
    "univ": target("Random G · unrestricted U_m ⋄ KW_g at ALL m≥1, raw-leaf gain k/2−O(√k)",
                   "Push unrestricted all-m surplus well above 0.502k by keeping more than absolute mixed differences on pairs.", "all", "walsh_tilt"),
    "univ_gt_half": target("Random G · unrestricted U_m ⋄ KW_g at ALL m≥1 strictly past m+k/2 (breaking partition-count wall)",
                           "Improve repeated-pair comparison beyond 0.502k toward m+k−O(√k).", "all"),
    "thr": target("Arbitrary-weight depth-2 THR · pair CAPP past n^(5/2)",
                  "Handle correlated zero-cut LTF moments at the standard-deviation scale or prove bounded-L² rank hardness.", "pair", "activity", "mass",
                  "local_pred", "multiscale", "depth3_j2", "joint_sum", "quad_d3", "all_move_cnt", "k_sparse", "cert_margin", "mod6_d3"),
    "iso": target("Circuit-reading witness isolation · O(1/n) on linear-size 3-CNFs counting all auxiliary variables",
                  "Cut quadratic witness-secrecy overhead and break unrestricted 1/(2d−1) AC⁰[p] / B₂ formulas.", "all",
                  "ac0p_unate", "cnf3", "quad_3cnf", "shared_bank", "stronger", "cubic_3cnf", "ac0p_2dm1", "demorgan_43", "wit_sec", "demorgan_32"),
    "iso_deg_d": target("Linear-size 3-CNFs (n=t+1) · sharp Θ(1/n) witness isolation for arbitrary fixed-degree D F_p rejection lists (every prime p)",
                        "Extend from disjunctions of nonzero tests to conjunctions of zero tests / AC⁰[p] filters.", "all"),
    "ips": target("Restricted nonlinear/linear IPS · superpolynomial via local rank ≤ 2 (Alderliefste HC^Q)",
                  "Control the third direction vanishing at both Boolean endpoints (rank 3 escapes explicitly).", "rank2",
                  "defect_filter"),
    "neg": target("Scalar NP · feasible F−2 superpolynomial size at all large lengths",
                  "Check f2-all before promoting the quantifier.", "all", "dense"),
    "semantic": stop("Superlinear semantic degree-⌈B/2⌉ proofs on 44Q mod-3 Tseitin",
                     "Change the semantic degree or proof system. 44Q has linear refutations."),
    "mod3": stop("Superpolynomial log-depth Frege on 45Q abelian mod-3 Tseitin",
                 "Change contradictions. A radius improvement cannot defeat the short proofs."),
    "a5": stop("Superpoly log-depth Frege on bounded-degree ordered A₅ with nonempty conjugacy-invariant allowed sets",
               "Change the predicates. Nonabelian labels alone leave short proofs."),
    "recode": stop("Diverging stage gain by overlapping monotone recoding of 45R’s two laws",
                   "Change the source law. Overlap is already allowed."),
    "php": stop("Functional tree PHP · local evaluation beyond ⌈n/2⌉ at D≥3",
                "Ordinary PHP lacks row exclusions. Examine growth there separately."),
    "growth": stop("Ordinary PHP · bounded growth at a ≫ √n under 47Q §3 budgets",
                   "Test a below √n and state the spare query budget."),
    "add": stop("Linear storage for 48P §2 additive histories at a fixed modulus",
                "Change interface or let the modulus grow. The general simulation is open."),
    "sink": stop("Force a fixed power above B² from 49S §4 designated-sink graph tests",
                 "Demand nonempty wide ancestry at every blocked target."),
    "keys": stop("Polynomial all-target decoys with the independent keys of 50S §3",
                 "Break joint prescribability. Input constraints already correlate real scores."),
    "measure": stop("Beat n²/log n using only 50F (10) calibrated vector aggregation",
                    "Use the arrangement of strings or leave vector subadditivity."),
    "pairs": stop("Recover every semantic width-2 merge from pair exclusions on its signs",
                  "Carry a genuine ternary exclusion or prove an affordable guard reduction."),
    "marginals": stop("Exclude the 18 mixed tables by native marginals alone",
                      "Condition on a joint event. Separate marginals permit perfect couplings."),
    "oracle": stop("41M §6 black-box boundary recovery below its adaptive answer budget",
                   "Use verifier syntax or change the oracle interface."),
    "window": stop("Force ω(B² log B) DAG Res(MOD₆) from the two synchronized tree tests alone",
                   "Charge derivability at every blocked target; 52S exhibits an O(B² log B) width-3 open DAG."),
    "up_bin": stop("Close every width-2 semantic DAG R(CP) proof by zero-guard UP + binary subproblem",
                   "Handle the 3-sign, 5-word no-backbone cycle (8) or charge simultaneous matching cost."),
    "cut_pin": stop("Beat 1/r cut extraction or decode from r−1 of r black-box cut outputs",
                    "Charge repeated mask computations across different cuts; 52F defeats single-cut decoders."),
    "rank3": stop("Force superpolynomial IPS from local formal rank ≤ 3 or pivot degree 5 alone",
                  "52X constructs explicit polynomial-size formal escapes at rank 3 and at pivot degree 5."),
    "quad_aff": stop("Defeat varying quadratic masks by a common affine restriction above 1/r",
                     "53F proves sharp ≤1/r success for H(P)=A·P ⊕ (B·P)(C·P) under every common flat."),
    "scc_trial": stop("Close every width-2 semantic DAG R(CP) proof by iterated 2-SAT SCC substitution + single-trial 2-SAT",
                      "53N constructs an exact 5-sign, 9-word closed 43-line saturated stall (≥6 with repeated trial backbone)."),
    "davenport": stop("Beat written/wire Frege preprocessing power rates by a fixed-list local interpretation alone",
                      "53S Davenport inner-product hierarchy matches both preprocessing power rates at linear gate/line count."),
    "short_blk": stop("Achieve n^(−1+o(1)) unrestricted AC⁰[p] isolation using short independent product blocks",
                      "53X certified-sampling attack achieves Ω_p(1/(√(tg) log t)) even under random free sets."),
    "all_move": stop("Achieve sublinear raw-gate movement across arbitrary adaptive moves on all n^(2.9) shifted quadratic banks",
                     "53W explicit bank forces ≥3/8 of gates to change between every distinct pair of inputs."),
    "part_cnt": stop("Push U_m ⋄ KW_g past m+k/2 using row/cell/partition-count arguments ignoring formula cost",
                     "54F constructs a single table-independent block-collision partition with K=(1−o(1))l for every balanced table."),
    "trial6": stop("Close every width-2 semantic DAG R(CP) proof by repeated single-trial binary-backbone import",
                   "54N constructs an exact 6-sign, 12-word, 57-line closed saturated stall (and 6j+14 surviving j parallel pair rounds)."),
    "local_adv": stop("Obtain a superpolynomial charge from the uniform local pool-advice test alone at log V = Θ(qH)",
                      "54N constructs a matching Θ(m/(q²H)) actual-collision barrier (also with fixed global exact cuts or fixed pairs)."),
    "coset_rep": stop("Extend dependent-key formal repairs to long blockers under bidirectional local transfer",
                      "54S proves a (5/6)^l coset-law impossibility on dependent formal score spaces and a distinct-key width counterexample."),
    "real_rank": stop("Compress arbitrary-weight zero-cut LTF numerical scores via o(M) real rank or 2-local additive planes",
                      "54W proves exact (s−11)M real rank, Ω_η(M) MSE stability at rank o(M), and Ω(√M) 4-corner Walsh plane error."),
    "w3_pair": stop("Close every width-3 Boolean-semantic DAG R(CP) proof by repeated two-literal trials with full binary-backbone import",
                    "55N constructs a closed arity-5 saturated 9-sign, 26-word, 117-line width-3 proof stalling permanently (closed by width-4 resolution)."),
    "local_asm": stop("Rule out clean-block pool obstructions or force small entrance-union VC dimension from local binary affine continuations alone",
                      "55N constructs an O(mq) Boolean-sound fixed continuation family realizing 54N's clean-block map and shattering m/q rows."),
    "chain_rel": stop("Certify relative values across long connected append chains in o(M) adaptive readings per intact length-M interval",
                      "55S Davenport zero-sum orthogonality proves even nondeterministic adaptive one-sided relative certificates cost Ω(M) readings."),
    "sr_split": stop("Compress arbitrary depth-2 THR∘THR functions to subexponential exact sign-rank on some balanced variable split",
                     "55W lifts Chattopadhyay–Mande to one O(n^(3/4))-LTF depth-2 function with exact sign-rank 2^Ω(n^(1/4)) on EVERY balanced split."),
    "aff_proj": stop("Reduce additive linear degree uniformly for arbitrary 2^t-term affine ORs while keeping rank ≥t/4 binary affine projections",
                     "55X counting barrier proves Ω(t) probabilistic polynomial degree persists over every fixed prime under every rank-≥t/4 projection."),
}

# Entries here are implications or conditional warnings, never achieved results.
QUESTIONS = {
    "f2-all": "Feasible scalar NP at F−2, finite superpolynomial bound for all large N",
    "f2-power": "Scalar NP · feasible F−2 superpolynomial bound at all large powers of two",
    "f2-dense": "Scalar NP · feasible F−2 superpolynomial bound on density-one lengths",
    "f1": "Some feasible scalar NP family at F−1 lacks a polynomial size bound",
    "nonuniform": "NP ⊄ P/poly",
    "clay": "P ≠ NP",
    "natural": "Table-poly constructive, large, P/poly-useful property AND matching strong PRF security",
}

# Missing transfer obligations. These are debt, never impossibility theorems.
GAPS = {
    ("ip", "eq"): "binary equalities → arbitrary tests, N⁻ᵃ → 1/100, N log log N → 2^Ω(√N)",
    ("ip", "rank"): "native ranks → distinct AND count, linear-log → stretched exponential",
    ("rcp", "sp"): "stored signs → Boolean-semantic merges. Test pairs first",
    ("lines", "nodes"): "written nodes → distinct DAG lines. Reuse can change the charge",
    ("formula", "xor"): "random shared G → explicit family, translation dimension → repeated outer cost",
}
