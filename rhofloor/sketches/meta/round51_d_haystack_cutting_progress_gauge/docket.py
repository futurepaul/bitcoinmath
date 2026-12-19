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
                 "Use internal LP re-expression / proactive cancellation past 60N's 2^n wall without pivot-rank caps.", "all", "range", "width3_up", "arb_width", "path_pot", "lp_cancel", "pivot_rank"),
    "rcp": target("Pointer–color · unrestricted Boolean-semantic width-2 DAG R(CP), q^Ω(q)",
                  "Prove a constant-step joint probability bound along 60N's common-row collision paths.",
                  "all", "diagonals", "records", "edges", "treewidth", "profiles", "range", "routing", "up", "contract",
                  "scc", "match_charge", "sep_reuse", "strahler", "superpoly_mc", "ent_union", "cond_match", "width_d", "fresh_slots", "coll_paths"),
    "lines": Goal("Mod-5 expander · syntactic Res(MOD₆) DAG lines, ω(n²)",
                  "Drop sparse-distance dictionaries & control inner witness alignment past 60S to cross ω(n²).",
                  {"thin": (), "closed4": (), "wide_vol": (), "sim_death": (), "pair_drop": (), "arity_k": (), "mean_dim": (),
                   "grow_k": (), "arb_coeff2": (), "quot_dim": (), "arb_coeff_k": (), "erasure_cap": ()}, "bound"),
    "nodes": Goal("Mod-5 expander · depth-2 AC⁰[6]-Frege written nodes, ω(n²)",
                  "At depth 3 a computed child can defeat the affine query reduction.", {}, "bound"),
    "frege": target("Mod-5 expander · unrestricted depth-h (h≥3) AC⁰[6]-Frege superlinear written tree size",
                    "Push depth-h exponent past n² or remove written-tree charge toward line count.", "all"),
    "frege_dag": target("Mod-5 expander · unrestricted depth-h (h≥3) AC⁰[6]-Frege shared formula-DAG size, superlinear",
                        "Eliminate temporary center affordability to move toward pure line count.", "all",
                        "lines_edits"),
    "frege_replay": target("Mod-5 expander · unrestricted depth-h (h≥3) AC⁰[6]-Frege strictly past Davenport preprocessing rates",
                           "Move past short split-flow routings (60S flow_lin) for unrestricted dense pure Frege lines.", "all", "prop_quota", "pure_lines", "overlap_vert", "dense_2l", "no_spacing", "split_3l"),
    "space": Goal("All fan-in-two circuits · o(B) ordinary space by depth window",
                  "Remove the bounded-near-degree promise at D=o(Bu).",
                  {"Bv": ("Bv",), "Bu/v": ("Bv", "Bu/v"), "Bu": ("Bv", "Bu/v", "Bu"),
                   "bank": (), "near": ()}),
    "formula": target("Explicit unrestricted B₂ formulas · ω(n²/log n)",
                      "Drop 60F's low-address-degree residual approximation cap for unrestricted explicit B₂.", "explicit",
                      "variation", "hardwired", "overlap", "masks", "arcsine_few", "no_i_no_h2", "read_h", "avg_inf", "avg_read", "no_inf_cap", "avg_approx", "dense_mask"),
    "xor": target("Random G · unrestricted two-copy XOR composition, Ω(d·2ᵏ/log k)",
                  "Replace translation dimension d by a genuine outer-size multiplier.", "dimension", "universal"),
    "univ": target("Random G · unrestricted U_m ⋄ KW_g at ALL m≥1, raw-leaf gain k/2−O(√k)",
                   "Climb past 0.6222k toward 2k/3.", "all", "walsh_tilt"),
    "univ_gt_half": target("Random G · unrestricted U_m ⋄ KW_g at ALL m≥1 strictly past m+k/2 (breaking partition-count wall)",
                           "Climb past 0.6222k toward 2k/3.", "all"),
    "univ_3fifths": target("Random G · unrestricted U_m ⋄ KW_g at ALL m≥1 reaching m + 3k/5 − O(√k)",
                           "Climb past 0.6222k toward 2k/3.", "all"),
    "univ_gt_3fifths": target("Random G · unrestricted U_m ⋄ KW_g at ALL m≥1 breaking 3k/5 to (11−√13)/12·k ≈ 0.6162k",
                              "Push past 0.6222k & N^(1/16) affine subtrees.", "all"),
    "univ_06212": target("Random G · unrestricted U_m ⋄ KW_g at ALL m≥1 reaching m + 0.6212k − O(√k)",
                         "Surpassed by 60F (0.6222k); aim for 2k/3.", "all", "poly_xor"),
    "univ_06222": target("Random G · unrestricted U_m ⋄ KW_g at ALL m≥1 breaking 59F ceiling to m + 0.6222k − O(√k)",
                         "Scale separate empirical repricing toward 2k/3 & unrestricted B₂ addresses.", "all", "affine_sub"),
    "thr": target("Arbitrary-weight depth-2 THR · pair CAPP past n^(5/2)",
                  "Drop coherence / block-magnitude limits in 60W for arbitrary bottom LTFs & resolve depth-2 L² rank.", "pair", "activity", "mass",
                  "local_pred", "multiscale", "depth3_j2", "joint_sum", "quad_d3", "all_move_cnt", "k_sparse", "cert_margin", "mod6_d3", "central_ltf", "priv_ord",
                  "all_rm", "poly_win", "subexp_rk", "exact_win"),
    "thr_det": target("Deterministic poly-time dense majority banks (M≤n^(3−γ)) · all adaptive real weights & explicit error",
                      "Superseded in size & rate by 60W (any poly M≤n^A, inverse-polylog error).", "all"),
    "thr_poly": target("Deterministic poly-time coherent banks (any poly M≤n^A) · mixed magnitudes, central cutoffs, & polylog error",
                       "Allow unrestricted coordinate weights and arbitrary intermediate/rare cutoffs.", "all"),
    "iso": target("Circuit-reading witness isolation · O(1/n) on linear-size 3-CNFs counting all auxiliary variables",
                  "Use formula syntax past planar/table walls & drop private-dim cap for uncapped depth-2 >1/3.", "all",
                  "ac0p_unate", "cnf3", "quad_3cnf", "shared_bank", "stronger", "cubic_3cnf", "ac0p_2dm1", "demorgan_43", "wit_sec", "demorgan_32",
                  "ac0p_2dm3", "subquad_sec", "demorgan_2", "log3_sec", "b2_n2_dm3", "count_half", "forest_comp",
                  "treewidth", "priv_mod25", "joint_priv"),
    "iso_lin_sec": target("Linear Θ(t)-clause 3-CNFs · constant-fraction adaptive full-witness privacy preserving old witnesses",
                          "Make optimal linear privacy self-contained without Li's external multiplicative-code theorem.", "all"),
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
    "branch_cnt": stop("Force superlinear size for width-2 semantic DAG R(CP) solely from matching-tree leaf count or high entrance VC",
                       "56N builds an O(t)-vertex width-2 semantic DAG realizing (T+1)^t matching leaves and shattering h+1 rows on a fixed cut."),
    "trial_d3": stop("Close every width-d (d≥3) semantic DAG R(CP) proof by repeated (d−1)-literal trials with binary-backbone import",
                     "56N proves the exact minimum is d+3 live signs (6 live signs, 26 words, 117 lines at width 3; 139.27M candidates checked)."),
    "retract_1p": stop("Avoid Ω(t) revisions in a single pass on 55S's append chain with o(tM) affine readings",
                       "56S proves any single-pass state with ≤10⁻⁹ tM readings incurs ≥t/32 revisions even with arbitrary forgetting and scratch."),
    "l2_rank_d3": stop("Approximate depth-3 threshold circuits in L² by subexponential real rank on some balanced split",
                       "56W proves parity of 54W's majority count has squared distance ≥1−o(1) from every rank-2^((1−ε)s) matrix on EVERY balanced split."),
    "tern_sup7": stop("Close every width-3 semantic DAG R(CP) proof by pair trials + local ternary support-table export",
                      "58N proves the exact minimum is d+4 live signs (7 live signs, 26 words, 123 lines at width 3; 152.09M candidates checked)."),
    "tern_full21": stop("Close every width-d (d≥3) semantic DAG R(CP) proof by pair/(d−1)-trials with a full exact ternary-SAT backbone oracle",
                        "58N constructs a 21-sign, 179-line closed saturated width-3 stall (O(d²) general) surviving an exact whole-residual ternary solver."),
    "l2_rank_d2": stop("Approximate depth-2 THR∘MAJ in L² by quasipolynomial/2^o(log² n/log log n) real rank on some balanced split",
                       "58W constructs an explicit <n²-gate depth-2 THR∘MAJ (plus homogeneous zero-cut variant) requiring rank 2^Θ(log² n/log log n) on EVERY balanced split."),
    "two_thresh": stop("Push all-m universal composition past 0.62121k using 59F's two-threshold variational inequalities alone",
                       "59F pins the exact two-threshold continuum optimum inside [0.62120, 0.62121) (verified to 19 digits)."),
    "aux_6n": stop("Force superpolynomial width-2 semantic DAG R(CP) vertices from rounded-cut / fresh-zero conditioning alone on general closures",
                   "59N builds a closed auxiliary-input width-2 DAG realizing exponentially many incompatible patterns with only 6n private vertices."),
    "tern_full11": stop("Close every width-3 semantic DAG R(CP) proof by pair trials with a full exact ternary-SAT backbone oracle below 12 signs",
                        "59N narrows the full ternary-oracle stall minimum to [7, 11] via an explicit 11-sign, 163-line closed saturated proof (quaternary threshold 1)."),
    "table_log": stop("Prove o(1/log n) uncapped formula isolation solely from small-intersection relaxations of 58X's table distributions",
                      "59X proves the small-intersection relaxation has exact value Θ(1/log n) across all levels simultaneously."),
    "bulk_conj": stop("Push unrestricted depth-2 AC⁰[p] isolation past 1/3 on the shortened 56X ordered XOR-of-majorities bulk distribution",
                      "59X shows literal conjunctions alone already isolate with inverse-polylogarithmic probability at every bulk level."),
    "lp_2n": stop("Bound 59N's inherited-coefficient LP cancellation tree subexponentially for all width-4 stored SP trees",
                  "60N builds a width-4 (12n−1)-vertex SP tree forcing exactly 2^n leaves (referee notes internal re-expression collapses it to 4 leaves)."),
    "tern_full10": stop("Close every width-3 semantic DAG R(CP) proof by pair trials with a full exact ternary-SAT backbone oracle below 11 signs",
                        "60N narrows the full ternary-oracle stall minimum to [7, 10] via a verified 170-line proof (plus exact 3h quaternary threshold)."),
    "flow_lin": stop("Force superlinear pure depth-3 AC⁰[6]-Frege lines via short 3-layer split-flow routings on arbitrary dense edits",
                     "60S constructs a linear-line, linear-gate obstruction defeating all short split-flow routings even with all inner recurrences supplied."),
    "planar_log": stop("Beat Θ(1/log n) isolation on planar 3-component graphs from small-intersection table relaxations alone",
                       "60X shows planar graphs with just three components already realize the full Θ(1/log n) table countermodel."),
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


@dataclass(frozen=True)
class Lane:
    name: str
    # In reading order, starting with the target featured on the board.
    targets: dict
    walls: dict


ACTIVE = ("F", "N", "S", "W", "X")
# Short labels are for triage. The full scope and pivot remain in GOALS.
LANES = {
    "F": Lane("Formulas", {
        "formula": "explicit B₂",
        "univ_06222": "all-m 0.622k",
        "univ_06212": "all-m 0.621k",
        "univ_gt_3fifths": "all-m 0.616k",
        "univ_3fifths": "all-m 3k/5",
        "univ_gt_half": "all-m >k/2",
        "univ": "all-m k/2",
        "xor": "random G",
    }, {
        "measure": "vector aggregation alone",
        "cut_pin": "single-cut >1/r or r−1 outputs",
        "quad_aff": "common flat >1/r on quad masks",
        "part_cnt": "partition count past k/2",
        "two_thresh": "two-threshold ceiling 0.62121",
    }),
    "N": Lane("Semantic proofs", {
        "rcp": "width-2 DAG R(CP)",
        "sp": "width-2 stored SP",
    }, {
        "pairs": "pair exclusions at merges",
        "up_bin": "zero-guard UP + binary",
        "scc_trial": "SCC + single-trial 2-SAT",
        "trial6": "single-trial backbone (6 signs)",
        "local_adv": "local pool advice alone",
        "w3_pair": "w3 pair trials + binary",
        "local_asm": "local affine entrance VC",
        "branch_cnt": "leaf count / VC alone",
        "trial_d3": "w-d (d−1)-trials (d+3)",
        "tern_sup7": "local ternary table (7)",
        "tern_full21": "full ternary oracle (21)",
        "aux_6n": "6n auxiliary-input cut wall",
        "tern_full11": "full ternary oracle (11)",
        "lp_2n": "inherited LP cancel (2^n)",
        "tern_full10": "full ternary oracle (10)",
    }),
    "S": Lane("Frege & resolution", {
        "frege_replay": "past Davenport",
        "lines": "Res(MOD₆)",
        "frege": "Frege trees",
        "frege_dag": "shared DAG",
        "nodes": "depth-2 nodes",
    }, {
        "sink": "designated-sink tests",
        "keys": "poly indep.-key decoys",
        "window": "two sync tree tests",
        "davenport": "fixed-list local interp.",
        "coset_rep": "dependent-key bidir. repairs",
        "chain_rel": "sublinear chain certs",
        "retract_1p": "single-pass retraction",
        "flow_lin": "short 3-layer split-flow routings",
    }),
    "W": Lane("Threshold circuits", {
        "thr": "arbitrary-weight pair CAPP",
        "thr_poly": "det. any-poly M≤n^A + polylog err",
        "thr_det": "det. M≤n^(3−γ) all-R^M",
    }, {
        "all_move": "sublinear movement on shifted quad banks",
        "real_rank": "o(M) score rank or 2-local planes",
        "sr_split": "low exact sign-rank at depth 2",
        "l2_rank_d3": "low L² approx rank at depth 3",
        "l2_rank_d2": "2^o(log² n/log log n) L² rank at depth 2",
    }),
    "X": Lane("Witness isolation", {
        "iso": "O(1/n) on linear 3-CNFs",
        "iso_lin_sec": "linear Θ(t) full-witness privacy",
        "iso_deg_d": "degree-D lists",
        "ips": "rank-2 IPS (conditional)",
    }, {
        "rank3": "IPS from rank 3 or pivot degree 5",
        "short_blk": "near-1/n AC⁰[p] via short blocks",
        "aff_proj": "uniform degree drop by affine proj.",
        "table_log": "o(1/log n) from table moments alone",
        "bulk_conj": "depth-2 >1/3 on shortened 56X bulk",
        "planar_log": "o(1/log n) on planar 3-comp. table relax.",
    }),
    "I": Lane("IP₅ tables", {
        "ip": "arbitrary tests",
        "eq": "binary equality",
        "rank": "native ranks",
    }, {"marginals": "separate marginals on mixed tables"}),
    "P": Lane("Ordinary space", {"space": "depth window"},
              {"add": "linear storage for fixed-modulus additive histories"}),
    "Q": Lane("Tseitin & PHP", {}, {
        "semantic": "superlinear semantic proofs at the 44Q degree ceiling",
        "mod3": "superpoly log-depth Frege on 45Q abelian mod-3",
        "a5": "superpoly log-depth Frege on invariant ordered A₅",
        "php": "functional tree PHP beyond half at D≥3",
        "growth": "bounded ordinary PHP growth above √n under 47Q budgets",
    }),
    "R": Lane("Negation", {"neg": "feasible F−2"},
              {"recode": "stage gain from overlapping monotone recoding"}),
    "M": Lane("Oracle access", {}, {"oracle": "black-box recovery below the answer budget"}),
}
