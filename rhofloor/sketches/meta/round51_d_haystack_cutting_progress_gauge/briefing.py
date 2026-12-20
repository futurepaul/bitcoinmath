"""Shared, evidence-gated summaries for the terminal and the board."""
from docket import GAPS, GOALS, LANES

# A caption is attached to an observation, never to a round number. A step
# appears only after replay sees that observation. Tracks keep units separate.
STEPS = {
    ("univ", "all"): ("All-m surplus", "k/2"),
    ("univ_gt_half", "all"): ("All-m surplus", "0.502k"),
    ("univ_3fifths", "all"): ("All-m surplus", "3k/5"),
    ("univ_gt_3fifths", "all"): ("All-m surplus", "0.616k"),
    ("univ_06212", "all"): ("All-m surplus", "0.6212k"),
    ("univ_06222", "all"): ("All-m surplus", "0.6222k"),
    ("univ_062259", "all"): ("All-m surplus", "0.62259k"),
    ("univ_06426", "all"): ("All-m surplus", "0.64263k"),
    ("univ_06521", "all"): ("All-m surplus", "0.6521k"),
    ("univ_twothirds", "all"): ("All-m SUMMIT", "2k/3!"),
    ("univ_twothirds", "tripod_9_13"): ("Signed triples · cond.", "(3−δ)/4·k · 9/13k at δ=3/13"),
    ("univ_twothirds", "parity_synd"): ("Signed triples · cond.", "n² eq. · 2^O(√k) parities & syndromes"),
    ("univ_twothirds", "qchannel"): ("Quantum-channel Efron–Stein", "kills prod-ANDs & D₄/S₅ · Tribes/MAJ left"),
    ("univ_twothirds", "tribes_ltf_34"): ("All-tilt Efron–Stein", "PORT 70W · Tribes/LTFs → 3/4"),
    ("univ_twothirds", "maj3_helling"): ("All-tilt Efron–Stein", "RO AC⁰ 3/4 · MAJ₃^t 0.6771 (#119)"),
    ("univ_twothirds", "maj3_07056"): ("All-tilt Efron–Stein", "MAJ₃^t 0.7056 · RO I₀₁ ≤ s¹⁄³⁄4"),
    ("univ_twothirds", "ro_beta13_913"): ("All-tilt SUMMIT", "ALL read-once β=1/3 → 9/13 & 18/25!"),
    ("univ_twothirds", "ite_beta13"): ("All-tilt SUMMIT", "unbounded-read ITE (400,401; 75,278 boxes)!"),
    ("formula", "read_h"): ("B₂ selector", "read-h"),
    ("formula", "avg_inf"): ("B₂ selector", "avg. influence ≤ √N"),
    ("formula", "no_inf_cap"): ("B₂ selector", "no influence cap"),
    ("formula", "avg_approx"): ("B₂ selector", "no freeze · N^(2+1/8)"),
    ("formula", "dense_mask"): ("B₂ selector", "dense masks · N^(9/4)"),
    ("formula", "whole_row"): ("B₂ selector", "k/10 whole rows · N^(9/4)"),
    ("formula", "mp_priv"): ("B₂ selector", "multiparty-private cut"),
    ("formula", "mp_0618"): ("B₂ selector", "0.618√k probes + o(N) adv."),
    ("formula", "wire_rel"): ("B₂ selector", "wire-relation LB"),
    ("formula", "addr_n2_log"): ("B₂ selector", "uncond. Ω(N²/log N) addr."),
    ("formula", "cover_id"): ("B₂ selector", "exact cover (1+o(1))2^(−bt)"),
    ("formula", "joint_b2"): ("B₂ selector", "2^Ω(√k) multi-flip · cond. ω(N²/log N)"),
    ("formula", "pay_mono_b2"): ("B₂ selector", "PORT 70X · uncond. N^(9/4) payload-mono."),
    ("formula", "nonmono_b2"): ("B₂ selector", "uncond. non-monotone N^(9/4)/κ^(1/4)"),
    ("formula", "tblock_jk_b2"): ("B₂ selector", "t-block JK freezes sym. XOR subtrees"),
    ("formula", "venn_crt_b2"): ("B₂ selector", "Venn JK + 3 CRT–Paley evasion"),
    ("formula", "null_banded_b2"): ("B₂ selector", "Nullspace/Banded Venn · 74X PORT"),
    ("sp", "all"): ("Stored SP", "w2"),
    ("sp", "width3_up"): ("Stored SP", "w3 UP"),
    ("sp", "arb_width"): ("Stored SP", "any width, h cap"),
    ("sp", "path_pot"): ("Stored SP", "any width, a−3−β"),
    ("sp", "lp_cancel"): ("Stored SP", "LP (L+1)N, no cap"),
    ("sp", "pivot_rank"): ("Stored SP", "pivot rank, no depth cap"),
    ("sp", "proactive_tr"): ("Stored SP", "proactive rank–leaf tradeoff"),
    ("sp", "wt_sem_comp"): ("Stored SP", "weighted sem. comp., no rank/depth cap"),
    ("sp", "aff_obst_hh"): ("Stored SP", "h^Θ(h) all-affine outer wall"),
    ("sp", "frac_row"): ("Stored SP", "frac. row-order past 65N"),
    ("sp", "conical_psd_sp"): ("Stored SP", "conical Ω(n³/log³ n) · PSD 2^cn"),
    ("sp", "dom_rect"): ("Stored SP", "dom+eq rect · 2^Ω(N/(w+1))"),
    ("sp", "med_tree_sp"): ("Stored SP SUMMIT", "exp-2 median tree · w₁=Ω(r/log r)!"),
    ("sp", "cov_conic_sp"): ("Stored SP", "subrect. poly-rank conical · w₁=n/log n"),
    ("sp", "lin_subrect_psd"): ("Stored SP SUMMIT", "linear-rank subrect. PSD · w₁=n/log n!"),
    ("sp", "rs_seed_psd"): ("Stored SP", "poly-seed RS PSD + classical collapses"),
    ("sp", "dual_auer_psd"): ("Stored SP SUMMIT", "Dual-Auerbach Max-LIN-2 · 39-orbit LCD"),
    ("sp", "zseed_gkk_psd"): ("Stored SP", "zero-seed subexp GKK · 74W MPO PORT"),
    ("rcp", "ent_union"): ("DAG R(CP)", "w2 VC cap"),
    ("rcp", "coll_paths"): ("DAG R(CP)", "common-row coll. paths"),
    ("rcp", "w4_4h"): ("Width-4 replay", "antipodal [9,10] · 4h quinary"),
    ("rcp", "bnd_overlap"): ("DAG R(CP)", "bounded-overlap exp."),
    ("rcp", "shared_scores"): ("DAG R(CP)", "unbounded-overlap shared scores"),
    ("rcp", "three_layer"): ("DAG R(CP)", "3-layer scores · 65W PORT"),
    ("rcp", "llayer_rcp"): ("DAG R(CP)", "universal L-layer (L=4 a≥21, L=5 a≥43)"),
    ("rcp", "tern_n8"): ("Ternary oracle", "N≤8 pure-guard closed · STS(7)"),
    ("rcp", "rado_rcp"): ("DAG R(CP)", "Rado–Edmonds non-part. · K₅ N=10"),
    ("rcp", "abel_rcp"): ("DAG R(CP) SUMMIT", "girth-free fixed-L (L=3 a=21, L=4 a=39)"),
    ("rcp", "xor4_n9"): ("Ternary oracle", "Pass-1 N'≤9 4-XOR closed (N'=10 sharp)"),
    ("rcp", "crit_unb_rcp"): ("DAG R(CP)", "PORT 70W · L_wt=ω(1) + N'≤9 mixed XOR"),
    ("rcp", "lyap_minimax"): ("DAG R(CP)", "exact minimax ν≤2q⁻ᴸ · N'=10 shielding"),
    ("rcp", "inc_kstrip_rcp"): ("DAG R(CP)", "ν≥1/L inc. & ν>2/5 k-strip past 2⁻ᴸ"),
    ("rcp", "unb_lprec_rcp"): ("DAG R(CP) SUMMIT", "unbounded L_prec=o(√q) · a=9L/13L"),
    ("rcp", "lin_lprec_a16"): ("DAG R(CP)", "linear L_prec=Ω(q) & const. a*=16!"),
    ("w3_pair", "excluded"): ("DAG R(CP)", "w3 pair stall"),
    ("trial_d3", "excluded"): ("Trial stall · d ≥ 3", "d+3 live signs"),
    ("tern_sup7", "excluded"): ("Ternary table stall", "7 live signs"),
    ("tern_full21", "excluded"): ("Full ternary oracle", "21 live signs"),
    ("tern_full11", "excluded"): ("Full ternary oracle", "11 signs ([7,11])"),
    ("tern_full10", "excluded"): ("Full ternary oracle", "10 signs ([7,10])"),
    ("frege", "all"): ("Depth-3 written Frege", "5/3"),
    ("frege_replay", "all"): ("Depth-3 written Frege", "57/34"),
    ("frege_replay", "prop_quota"): ("Depth-3 written Frege", "32/19"),
    ("frege_replay", "pure_lines"): ("Pure lines · purchase cap", "(B/L)³⁄²"),
    ("frege_replay", "overlap_vert"): ("Pure lines · overlap edits", "n⁶⁄⁵"),
    ("frege_replay", "dense_2l"): ("Pure lines · dense 2-layer", "n³⁄²"),
    ("frege_replay", "split_3l"): ("Pure lines · split 3-layer", "all-3-layer n³⁄²"),
    ("frege_replay", "nonlin_flow"): ("Pure lines · nonlinear lifts", "past affine flow_lin"),
    ("frege_replay", "sat_game"): ("Pure lines · saturation game", "past vis_switch · n³⁄²"),
    ("frege_replay", "unmon_sat"): ("Pure lines · virtual residues", "untagged · defeats matching cubes"),
    ("frege_replay", "lin_rank"): ("Pure lines · no spread cap", "linear rank · n³⁄²/log n"),
    ("frege_pure", "lin_rank"): ("Pure Frege · no spread cap", "linear rank · n³⁄²/log n"),
    ("frege_replay", "ep_frege"): ("Pure lines · full rank", "endpoint query trees · min(n³⁄²/L, n²/t²)"),
    ("frege_pure", "ep_frege"): ("Pure Frege · full rank", "endpoint query trees · min(n³⁄²/L, n²/t²)"),
    ("frege_replay", "grouped_ep"): ("Pure lines · grouped queries", "3-layer tables · min(n³⁄²/L, n²/t²)"),
    ("frege_pure", "grouped_ep"): ("Pure Frege · grouped queries", "3-layer tables · min(n³⁄²/L, n²/t²)"),
    ("frege_pure", "tall_frege"): ("Pure Frege · tall banks", "PORT 70X · Ω_s(n³⁄²/√L)"),
    ("lines", "sim_death"): ("Closed Res(MOD₆)", "joint drops"),
    ("lines", "pair_drop"): ("Closed Res(MOD₆)", "pair-drop"),
    ("lines", "arity_k"): ("Closed Res(MOD₆)", "arity-k sums"),
    ("lines", "grow_k"): ("Closed Res(MOD₆)", "growing k"),
    ("lines", "arb_coeff2"): ("Closed Res(MOD₆)", "any pair coeffs"),
    ("lines", "arb_coeff_k"): ("Closed Res(MOD₆)", "any coeffs · all k"),
    ("lines", "two_rad_align"): ("Closed Res(MOD₆)", "dict-free inner dim"),
    ("lines", "sim_align"): ("Closed Res(MOD₆)", "simultaneous a-align"),
    ("lines", "alt_hist"): ("Closed Res(MOD₆)", "cond. Ω(n² log n) + alt. history"),
    ("lines", "2,4/21"): ("Syntactic Res(MOD₆)", "ω(n²) · n² log⁴⁄²¹ n!"),
    ("lines", "clique_exp"): ("Res(MOD₆) · 1-prime loc.", "exp. log S=Ω(b¹⁄³/(k log³⁄² b))"),
    ("lines", "self_4base"): ("Syntactic Res(MOD₆)", "self-contained 4-base perm (no Yu/K)"),
    ("lines", "sem_small"): ("Res(MOD₆) · semantic", "small-tree ω(n²) + 1-unary O(m)"),
    ("lines", "2,3/10"): ("Syntactic Res(MOD₆)", "κ=3 SUMMIT: n² (log n/(log log n)²)^(1/3)!"),
    ("lines", "perm3_d5"): ("3-base 𝔽₃ permanent", "computer-free d≤5 + dense clique"),
    ("lines", "spine_k3"): ("Syntactic Res(MOD₆)", "distinct-loss κ=2 vs tight spine κ=3"),
    ("lines", "cutout_exp"): ("Res(MOD₆) cut-out", "linear-n rank · exp(Ω(n)) past ceiling"),
    ("lines", "perm3_d6"): ("3-base 𝔽₃ permanent", "d=6 three-doubled H₂³ resolved"),
    ("lines", "dyadic_peel"): ("Syntactic Res(MOD₆)", "J_*-dyadic peeling · non-heavy κ=2"),
    ("lines", "perm3_d6_pinch"): ("3-base 𝔽₃ permanent", "d=6 pinched to dim P₄ ∈ {2,3}"),
    ("lines", "perm3_d6_closed"): ("3-base 𝔽₃ SUMMIT", "COMPLETE d=6 ALM Conj. 2 closure!"),
    ("lines", "peel_dual_k3"): ("Syntactic Res(MOD₆)", "W_antichain & W_ladder κ=3 barriers"),
    ("lines", "perm3_all2k"): ("3-base 𝔽₃ permanent", "all-2k H₂ᵏ · weight-1 · d=7 pinch"),
    ("lines", "hybrid_k52"): ("Syntactic Res(MOD₆)", "hybrid C_hyb κ=2 vs W_bypass κ=5/2"),
    ("lines", "cap5_ladder_k3"): ("Syntactic Res(MOD₆)", "Cap-5 kills flat bypass · k-ary κ→3"),
    ("lines", "perm3_d7_rk2"): ("3-base 𝔽₃ permanent", "ALL d=7 rank(B^∘²)≤2 eliminated!"),
    ("lines", "cap4v_hub_k2"): ("Syntactic Res(MOD₆)", "4V-cap κ<5/2 · split-chain hub κ=2"),
    ("lines", "perm3_d7_rk3"): ("3-base 𝔽₃ permanent", "d=7 (1,1,5) & 6/7-atom closed!"),
    ("thr", "activity"): ("Pair CAPP · powers − ε", "n⁵⁄²"),
    ("thr", "multiscale"): ("Pair CAPP · powers − ε", "n¹¹⁄⁴"),
    ("thr", "central_ltf"): ("Pair CAPP · powers − ε", "central quasipoly"),
    ("thr", "all_rm"): ("Pair CAPP · powers − ε", "all ℝᴹ weights"),
    ("thr_det", "all"): ("Pair CAPP · powers − ε", "det. poly-time all-ℝᴹ"),
    ("thr_poly", "all"): ("Pair CAPP · powers − ε", "any poly M≤n^A · polylog err"),
    ("thr_nonunif", "all"): ("Pair CAPP · powers − ε", "nonuniform + rare · polylog err"),
    ("thr_arbbank", "all"): ("Pair CAPP · zero bank test", "2^(n−n^Ω(1)) · all cuts"),
    ("thr", "det_mult"): ("Pair CAPP · zero bank test", "det. signs · adv. group mults"),
    ("thr", "nonsym_rk"): ("Depth-2 nonsym. rank", "2^O(B³) Walsh ceiling"),
    ("thr", "digit_dec"): ("Pair CAPP · prescribed w", "det. digit decoder"),
    ("thr", "walsh_free"): ("Depth-2 integer mass", "Walsh-free 2^O(log³ nW)"),
    ("thr", "mod2_catalan"): ("Pair CAPP / #SAT", "MOD₂ digit + Catalan #378 zero-err"),
    ("thr", "b2_rank_nuc"): ("Depth-2 rank & margin", "B²/d collapse · W≥2^Ω(n²⁄³) on #112"),
    ("thr", "hs_l2_poly"): ("HS ∧ HS L²-rank", "uncond. poly d^O(ζ⁻³) collapse"),
    ("thr", "consol_capp"): ("Pair CAPP / #SAT", "consolidated #378 E^NP (M≤2^(n^(1/3)))"),
    ("thr", "constd_ent"): ("Depth-2 rank & margin", "const-d=2 O(B²/d) · Boppana 15/16"),
    ("thr", "right_quant"): ("Depth-2 L²-rank", "right-endpoint quant. · FEQ/FSLAB poly"),
    ("thr", "block_l2"): ("Depth-2 L²-rank", "uncond. poly block-indep. · 2^O(log³ n) XOR"),
    ("thr", "hyper_ent"): ("Depth-2 rank & margin", "dense overlapping hypergraph O(B²/d)"),
    ("thr", "mod2m_capp"): ("Pair CAPP / #SAT", "THR∘(THR∪MOD₂ᵐ∪SubXOR∪Quad) #378"),
    ("thr", "gatefree_l2"): ("Depth-2 L² SUMMIT", "PORT 70N · gate-count-free THR∘THR!"),
    ("thr", "systole_ent"): ("Depth-2 rank & margin", "high-systole exp-nullity O(B²/d)"),
    ("thr", "multireg_motif"): ("Depth-2 rank & margin", "d=Θ(√n) shells · short-cycle motif"),
    ("thr", "unitary_mpo"): ("Depth-2 MPO", "SPLIT PORT 71X · Unitary-Fiber MPO"),
    ("thr", "dense_core_mpo"): ("Depth-2 L²-rank", "dense-core collapse · Schatten-1×MPO"),
    ("thr", "shearer_2hop"): ("Depth-2 rank & margin", "2-hop Shearer simplicial/#177 O(B²/d)"),
    ("thr", "bilat_mpo_shell"): ("Depth-2 MPO", "PORT 73X · 2× MAJ∘THR L²-rank LB"),
    ("thr", "ellip_paley"): ("Depth-2 rank & margin", "ellipsoid collapse · Paley wall"),
    ("thr", "hyp_frob_mpo"): ("Depth-2 MPO", "hyperbolic shells · deg-3 Frob. 3/4"),
    ("thr", "paley_cracked_ro"): ("Depth-2 rank & margin", "Paley cracked! · 74F THR∘RO PORT"),
    ("thr", "exact_win"): ("Private windows", "exact n^(1/2−ε)"),
    ("thr", "win_sqrt_log"): ("Private windows", "exact c√n log n"),
    ("thr", "walsh_fib"): ("Depth-2 Walsh fibers", "superpoly spectral cancel"),
    ("thr", "nonprod_rk"): ("Depth-2 nonproduct", "2^Ω(log² n/log log n) rank"),
    ("thr", "depth3_j2"): ("Depth 3", "n^2.9 J₂"),
    ("thr", "mod6_d3"): ("Depth 3", "n^2.9 mod-6"),
    ("l2_rank_d3", "excluded"): ("All balanced splits", "L² rank barrier"),
    ("l2_rank_d2", "excluded"): ("Depth-2 balanced splits", "2^(log² n) rank"),
    ("iso", "shared_bank"): ("AC⁰[p] · d ≥ 3", "1/(2d+1)"),
    ("iso", "ac0p_2dm1"): ("AC⁰[p] · d ≥ 3", "1/(2d−1)"),
    ("iso", "ac0p_2dm3"): ("AC⁰[p] · d ≥ 3", "1/(2d−3)"),
    ("iso", "forest_comp"): ("Forest structure", "poly decay & >1/3"),
    ("iso", "treewidth"): ("Poly treewidth", "poly decay past forests"),
    ("iso_grow_deg", "all"): ("Growing-deg phase", "d=o(log n) p=2 · o(√log n) odd"),
    ("iso", "self_tlogt"): ("Full-witness privacy", "self-contained O(t log t (log log t)⁴)"),
    ("iso", "priv_mod25"): ("Private mod · uncapped", "2/5 (>1/3)"),
    ("iso", "demorgan_43"): ("De Morgan · exponent − ε", "4/3"),
    ("iso", "demorgan_32"): ("De Morgan · exponent − ε", "3/2"),
    ("iso", "demorgan_2"): ("De Morgan · exponent − ε", "2"),
    ("iso", "b2_n2_dm3"): ("Formulas · 1/log n", "n³ DM / n² B₂"),
    ("iso", "wit_sec"): ("Secrecy · clauses", "t²"),
    ("iso", "subquad_sec"): ("Secrecy · clauses", "t^(1+ε)"),
    ("iso", "log3_sec"): ("Secrecy · clauses", "t log³ t"),
    ("iso_lin_sec", "all"): ("Secrecy · clauses", "linear Θ(t)"),
    ("iso_self_lin", "all"): ("Secrecy · self-contained", "linear Θ(t) from scratch"),
    ("iso", "toeplitz_25"): ("AC⁰[2] Toeplitz · uncapped", "2/5 (>1/3) + cascade"),
    ("iso", "shrink_or"): ("Formula shrinkage", "reversible small-cube OR"),
    ("iso", "int_mass"): ("AC⁰[p] intersection mass", "2/5 (p=2) · 1/2 (all primes)"),
    ("iso", "cert_or"): ("Small-cube OR", "shared-score cert. bound"),
    ("iso", "adapt_kern"): ("AC⁰[p] adaptive kernel", "1/2 all primes · 2/5 Toep."),
    ("iso", "cert_sep"): ("Residual OR vs. 65X", "1/2−o(1) separation"),
    ("iso", "nocont_kern"): ("AC⁰[p] no containment", "1/(2+β) · 4/11 alt. matrices"),
    ("iso", "wh_rig_or"): ("Formula OR · 𝔽₃ rigidity", "past cert_or_sep · #112 overlay"),
    ("iso", "cap_nonlin"): ("AC⁰[p] whole kernel", "2⁻ᵅ−1/2 capacity · 16/43 nonlin. alt."),
    ("iso", "twocut_wh"): ("Formula OR · 𝔽₃ rigidity", "any 2 bisections · 1/4 cut barrier"),
    ("iso", "bns_kcut"): ("Formula OR · k-bisection", "4× BNS ε/(100+3ε) · NOF3 reduction"),
    ("iso", "tall_kern"): ("AC⁰[p] tall-surplus", "uniform cutoff → 1/2 at poly depth!"),
    ("iso", "medtree_bns"): ("Formula OR · BNS", "PORT 70N · w₁=O(t log m/log r) & #382"),
    ("iso", "rank1_qchan"): ("AC⁰[p] non-abelian", "SPLIT PORT 70F · rank-1 exp-1/2"),
    ("iso", "nof3_refute"): ("Formula OR · NOF3", "refutes γ>1/2 trilinear · Peirce rk 7"),
    ("iso", "dualbch_alt12"): ("AC⁰[p] non-abelian", "SPLIT PORT 71F · alt kernels → 1/2"),
    ("iso", "goldilocks_rm2"): ("Formula OR · RM(2,h)", "Goldilocks shift breaks CV (D=Ω(h))"),
    ("iso", "bilat_mpo_25"): ("AC⁰[p] non-abelian", "PORT 72W bilat MPO · exact Δ=0 2/5"),
    ("iso", "kurt9_veronese"): ("Formula OR · RM(2,h)", "kurtosis-9 F_Ver k-block escape"),
    ("iso", "smooth_curve_thorp"): ("AC⁰[p] subexp menu", "tight 2/(4+α) · 73F Thorp PORT"),
    ("iso", "nonblk_rm2"): ("Formula OR · RM(2,h)", "Pf/Sym non-block collapse past kurt-9"),
    ("iso", "phase_toep_47"): ("AC⁰[p] subexp menu", "θ=α/2 → 1/2 · Toeplitz 4/7 > 1/2!"),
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
    "rcp": ("rcp", "coll_paths", "Handle ternary and quaternary exclusions at merges."),
    "sp": ("sp", "pivot_rank", "Extend to joint leaf certificates with more than two signs."),
    "lines": ("lines", "arb_coeff_k", "Keep arbitrary reuse. Force volume beyond n² using dependent marks."),
    "frege_replay": ("frege_replay", "split_3l", "Avoid paying a whole center even temporarily."),
    "formula": ("formula", "dense_mask", "Charge repeated outer uses with the table on input."),
    "univ": ("univ_06222", "all", "Price how often each observed row is read."),
    "univ_gt_half": ("univ_06222", "all", "Improve repeated-pair comparison beyond 0.502k."),
    "univ_3fifths": ("univ_06222", "all", "Eliminate the √H supremum-parity penalty in 56F (3)."),
    "univ_gt_3fifths": ("univ_06222", "all", "Eliminate D/H and first-square H losses toward m+2k/3."),
    "univ_06212": ("univ_06222", "all", "Escape the two-threshold 0.62121 wall toward 2k/3."),
    "thr": ("thr_poly", "all", "Keep both queries and arbitrary independent top weights."),
    "thr_det": ("thr_poly", "all", "Allow arbitrary bottom weights/cutoffs and break M=n³."),
    "iso": ("iso", "priv_mod25", "Share verification work across blocks without exposing inactive witnesses."),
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
