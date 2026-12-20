# Round 67L S · Seam 66S: joint subset sums, linear budgets and the closed marked calculus

Lean 4.36.0 with Mathlib, base `bbf4f5d`. The [single module](../../RhoFloor/Frontier/Round67L/Lane66SJointSumResMod6.lean) has **2,403 lines, 151 theorems and 68 definitions/structures** in `RhoFloor.Frontier.Round67L.Lane66S`. It imports only `Mathlib`. The clean check on CPU core 5 exited 0 in **77.2 s** wall time (63.9 s user). The only messages were the 47 `#print axioms` infos: no errors, no warnings and no linter output. About 60 s of the wall time is the single `d = 2` kernel enumeration `normalized_two_enumeration`. Without it the module checks in about 16 s. The source SHA-256 is `91752e0bfc330c10fe1f4e4a8756c10faab01486367111abc1de57c39362f921`.

```sh
cd rhofloor && time taskset -c 5 lake env lean RhoFloor/Frontier/Round67L/Lane66SJointSumResMod6.lean
```

The source is the [66S seam report](../blueprints/seam_66s_uncapped_spread_frege_and_alt_history_resmod6/SEAM_REPORT.md), Loops 1–6. The scope follows both 66S referee reports, which both rated it SOUND WITH MINOR FIXES. `lake build` was never run, and no other file was edited.

## Round 68 discovery

**1. The forward-ball route stops at \(n^2\log n/\log\log n\), and its exponent is exactly \(1/\kappa\).** In `price_bound_lt` the only term that fixes the exponent is the compressed-edge term \(A\,b\,f^\kappa/\ell\). Making it at most \(b/100\) requires \(f^\kappa\le\varepsilon\ell\), so \(e=1/\kappa\). That gives \(1/6\) for \(\kappa=6\) in `wide_graph_one_sixth`, and \(4/21\) for the 50S value \(\kappa=21/4\) in `wide_graph_four_21`. Improving the graph lemma lowers \(\kappa\) but cannot pass a second ceiling. `price_method_ceiling` proves that for **every** \(\kappa\), the \(D\)-term \(b f(1+\log\ell)/\ell\) alone already reaches \(b/4\) once

\[
 f\;\ge\;\frac{\ell}{4C_0(1+\log\ell)} .
\]

Even with \(\kappa\to1\), no graph price bound of this shape can contradict \(p>b/4\) beyond \(f\asymp\ell/\log\ell\). With \(\ell=\Theta(\log n)\) and \(b=\Theta(n)\), this route ends at \(n^2\log n/\log\log n\). Reaching \(n^{2+\varepsilon}\) would need either a polynomial radius or a superlinear budget.

The linear rank accounting rules out a superlinear budget. In `selection_cascade`, `m3_explicit` and `m2_explicit`, the budget \(r\) enters **only** through the ternary charge \(m_3\le 4K^2(4r+\lambda n)/\rho\). This forces \(r\le\rho\delta n/(64K^2)\). The binary deletion count \(m_2\le 8K\lambda n/(3\rho)\) does not depend on \(r\). The binary rank enters only the union-bound exponent through \(k\le\alpha n\) (`predicate_count_linear`, `union_bound_tail`). For Round 68, the \(D\)-term (the \(\log\ell\) loss from forward-ball name retention) matters more than the \(f^\kappa\) cut exponent.

**2. Loop 1 uses Yu/Keevash only as one nonzero doubled minor, and that minor is basis-free.** `doubledMinor_lmul_invariant` proves \(\operatorname{per}(\mathrm{dbl}(QB)_e)=\operatorname{per}(\mathrm{dbl}(B)_e)\) for every invertible \(Q\in GL(d,\mathbb F_3)\). The proof compares the isolated top Fourier coefficients of two equal ternary indicators (`terInd_lmul`). It uses no multilinearity of the permanent. `yuKeevash_of_normalized` therefore reduces `YuKeevashPermHyp d` to a first block equal to \(I\). `yuKeevash_two` then closes \(d=2\) unconditionally, by a kernel enumeration over all \(48^2\) pairs \((R,S)\) that uses only the blocks \([I\,R\,S]\). As a result, Loop 1 is kernel-unconditional for \(d\le2\) (`jointlyAttains_dim_le_two`).

**\(d=3\) is a concrete Round 68 kernel target.** This is a scratch computation, not part of this module. Column permutation and nonzero scaling inside each block preserve nonvanishing, and the left monomial action fixes the block \(I\). Together these cut the normalized pairs to 18 double cosets \(\mathrm{Mon}\backslash GL(3,\mathbb F_3)/\mathrm{Mon}\) times 234 cosets, i.e. **4,212 pairs**, against \(11232^2\) unreduced. In every one of them, three blocks already suffice. The witness is always among the first six lexicographic choices of 6 of the 9 columns, so it always contains all three identity columns. A certificate table of about 4,212 entries of \(6\times6\) permanents, plus the orbit-covering lemma, would give `YuKeevashPermHyp 3`.

## What the module checks

### Part I · Loop 1, the simultaneous subset-sum certificate

* **The algebra.** Fourier analysis on \((\mathbb Z/2)^m\) with \(\mathbb F_3\) values: the sign character `sg`, characters `chi`, and orthogonality `sum_chi`/`sum_chi_mul`. The degree classes `DegLt` are explicit character expansions and are closed under `add/smul/mul/sum/prod`. `phi_eq_zero_of_degLt` is the vanishing below the top weight. `phi_top` identifies the top coefficient with the doubled-row permanent, using Mathlib's `Matrix.permanent`.
* **The certificate.** `binInd_expand` expands the binary fiber through dual functionals. The strict condition (1) isolates the top shift (`wt_shift_gt`, \(|T\triangle C|>2d\)). `certSum_eq` evaluates the certificate exactly as \(2^k(-1)^d2^{|\iota|}\operatorname{per}\). `jointlyAttains_of_certificate` proves that one nonzero doubled minor on \(S\) gives simultaneous attainment of all of \(\mathbb F_2^k\times\mathbb F_3^d\) by the **same** switches.
* **Yu/Keevash as a parameter.** `YuKeevashPermHyp d : Prop` states: four nonsingular \(d\times d\) blocks over \(\mathbb F_3\) have some \(2d\) labelled columns with nonzero doubled-row permanent. The docstring cites Yu arXiv:2510.01300v2, Thm 3, and Keevash arXiv:2612.28575, Cor. 1.3 at \(p=3\). It is a parameter of `jointlyAttains_of_yuKeevash`, never an axiom. Proved instances: `yuKeevash_zero`, `yuKeevash_one`, `yuKeevash_two` (full), `yuKeevash_two_diagonal`, `yuKeevash_two_identity`.
* **Basis invariance.** `permanent_rowScale_doubled` (\(\lambda^2=1\) in characteristic 3), `permanent_rowPerm_doubled` and `doubledMinor_monomial_invariant`, then the full `doubledMinor_lmul_invariant` and the normalization `yuKeevash_of_normalized`.
* **Sharpness of (1).** `marginal_not_joint`: both marginals are attained, but the joint target is not. `ties_break_attainment` is an explicit equality counterexample: the weak (tie-allowing) form of (1) holds and the four bases exist, yet attainment fails. `tie_cancels_certificate` gives a tie instance on 6 switches with a nonzero doubled minor. There the certificate is nonzero at \(z=0\) and **cancels identically** at \(z=1\), while attainment still holds, so the tie defeats the proof method and not the conclusion. The tie failures found in the Python search all had degenerate binary span, as the referees predicted.

### Part II · Loops 2–3, linear-budget selection

* `binary_first_touch`, `ternary_first_touch`, `deletion_ledger`, `m2_explicit` and `m3_explicit` are the first-touch accounting. `selection_cascade` uses \(\rho=\delta/4\), \(\sigma=\rho/(4K)\), \(\lambda=\rho\delta/(16K^2)\) and \(c=\rho\delta/(64K^2)\). It proves \(m_2+m_3\le\delta n\) and \((\rho+\sigma+\lambda)n\le\delta n\) for \(B=\lfloor cn\rfloor\).
* **No hidden \(\log n\).** `sum_choose_le_exp_pow` proves \(\sum_{j\le k}\binom Nj\le(eN/k)^k\). `predicate_count_linear` proves \(\log\sum\le\alpha(1+\log(\beta/\alpha))\,n\) for \(k\le\alpha n\) and \(N=\beta n\), and `union_bound_tail` gives the resulting tail. `entropy_coeff_small` shows that \(c\ln(1/c)\le\lambda^2\) for small \(c\). `traces_le_exp` applies Mathlib's Sauer–Shelah (`card_le_card_shatterer`, `card_shatterer_le_sum_vcDim`). The exponent is \(O(c\log(1/c))\,n\), with no \(\log n\) factor.
* **Edge-deletion accounting.** `cubic_edge_neighbors` and `selected_neighbors_le` give at most 4 new neighbors per selected edge in a cubic graph. `linear_budget_loss` bounds the total loss by \(31D\), which is \(O(\delta n)\). `cap48_forces_log_budget` is the contrast with 48S: the cap \(64H_0F\le\delta n\) with \(H_0\ge CL\) forces \(F\le\delta n/(64CL)\), so the 48S route loses the \(\log\) factor that the linear route keeps.
* **Prism annihilator.** `unary_vanishes` covers any field with \(5\ne0\). `unary_vanishes_mod2` and `unary_vanishes_mod3` give the mod-2 and mod-3 cases, and `unary_survives_mod5` shows the mod-5 exception.

### Part III · Loop 6, the typed closed marked calculus

* **Syntax.** `AffScore` is an affine mod-6 score and `Disj` is an **arbitrary residue table** on a score. A `Line` is a disjunction. A `MarkedStep` carries its premises as (marked part, context), plus a marked conclusion and a context.
* **Validity.** `MarkedStep.Valid` requires at most **2 premises**, at most **256 marked occurrences** (outputs included), context inclusion, and semantic implication of the marked parts over the whole Boolean cube. `MarkedStep.sound` proves soundness, and `semantic_local_step` shows that any semantic implication with \(|P|+|Q|\le256\) is one valid step.
* **The Raz–Tzameret rules, each with at most 2 premises and at most 4 marks.** These are `rtLinComb_valid` (3 marks), `rtWeaken_valid`, `rtSimplify_valid`, `rtBool_valid` (the Boolean input rule) and `rtContract_valid`. For Res(⊕) inside mod 6, `parity_row_op` and `rowOp_valid` give exactly 4 marks per row operation. `Chain.sound` and `identification_chain` show that \(j\) added parity disjuncts cost \(j\) row operations.
* **The \(1/w\) transfer.** `transfer_scaling` turns a simulation with at most \(w\) marked lines per step and a lower bound \(X\) into \(X/w\). **Typing against arbitrary-disjunct semantic weakening:** a semantic weakening that adds \(w\) arbitrary disjuncts is not one marked step once \(w\) exceeds the mark budget. It is charged up to \(w-1\) identification row operations, so lower bounds transfer only as \(X/w\), as both referees noted. Syntactic RT-style Res(MOD₆) is covered at 4 marks per rule.

### Part IV · Loop 6, forward-ball hitting and the superquadratic algebra

* `names_lost_along_path`, `half_retained` (at most 256 names lost per edge, \(\ell\le B/4096\)), `exists_name_hits_half` (pigeonhole), `rounds_bound` (\(R\cdot M_R+2W_R\le 2W_0\)), `price_budget`, `query_slack` and `radius_loss`.
* `cover_count`, `compressed_edges` (the origin of \(f^6\)) and `second_cut_count` form the \(1/6\) counting algebra.
* The graph-pebbling estimates enter as named **`Prop` hypotheses**: `GraphPriceBound C₀ A κ b ℓ a f p` and `GraphPriceBound50S`, with `.toGraphPriceBound`. `price_bound_lt` and `wide_graph_large` close the contradiction. `wide_graph_one_sixth` gives the self-contained \(\Omega(b^2\ell^{1/6})\), i.e. \(\Omega(n^2\log^{1/6}n\)), and `wide_graph_four_21` gives the conditional 50S bridge \(\Omega(b^2\ell^{4/21})\). `price_method_ceiling` is the ceiling described above.

### Part V · Loop 5, the 65X signed inclusion–exclusion (over ℚ)

* `avoid_eq` is the first-hit identity (9). `bracket` gives the signed depth-\(H\) bracket \(0\le(-1)^H(\mathrm{avoid}-D_H)\le b_H\) behind (10). The remaining Loop 5 lemmas are `guard_charge`, `stage_sum_le`, `avoid_dup`, `avoid_absorbed`, `hazard_factor` and `hazard_sum_le` (\(\sum p_i\le\log(1/q)\)).
* **The exact dependent test** on two fair bits. `dependent_test_first_guard` checks the guard value \(3/4\), \(D_3=1/4\), frontier \(0\), and duplicate removal. `dependent_test_second_guard` checks \(1/2\), and `dependent_test_charge` checks the combined charge.

### Supplements

`zmod6_crt`, `packing_union_needed` (single packings are insufficient), and the Loop 4 exponent bookkeeping: `loop4_g_rec`, `loop4_stage_exponent`, `loop4_walk_exponent`, and `loop4_depth_three` (\(n(n/L^2)^{1/2}=n^{3/2}/L\)).

## What is proved and what is a hypothesis

| Item | Status |
|---|---|
| Fourier/permanent certificate, simultaneous attainment from (1) and a nonzero doubled minor | proved |
| `YuKeevashPermHyp d` | `Prop` parameter. **Proved** for \(d\le2\). Open in the kernel for \(d\ge3\) (cited theorem) |
| Full \(GL(d,\mathbb F_3)\) invariance and the \(P=I\) reduction | proved |
| Sharpness of (1): equality counterexample, tie cancellation | proved (explicit instances) |
| Loop 2/3 cascade, deletion ledger, \(31D\) loss, linear predicate count, Sauer–Shelah trace bound | proved |
| VC dimension at most \(2D+1\) for the predicate family, giant-component expansion, concentration of the random selection | **not formalized**. They enter as the numerical hypotheses of the cascade and count lemmas |
| Closed marked calculus, soundness, RT rules, row operations and chains, \(1/w\) transfer | proved |
| Graph price estimates (\(\kappa=6\), 50S \(\kappa=21/4\)) | `Prop` hypotheses `GraphPriceBound`, `GraphPriceBound50S` |
| Price contradiction, \(1/6\) and \(4/21\) exponents, method ceiling | proved from those hypotheses |
| Loop 5 identity (9), bracket (10), hazard bound, dependent test | proved |
| Loop 4 replay internals | not formalized beyond the exponent algebra |

## Kernel audit

Every headline theorem is followed by `#print axioms`. The 47 outputs are below, verbatim except that the namespace prefix `RhoFloor.Frontier.Round67L.Lane66S.` has been removed. Each uses a subset of `[propext, Classical.choice, Quot.sound]`. `rounds_bound` uses only `[propext, Quot.sound]`.

```text
'jointlyAttains_of_yuKeevash' depends on axioms: [propext, Classical.choice, Quot.sound]
'jointlyAttains_of_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'certSum_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'phi_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'yuKeevash_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'yuKeevash_two_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
'doubledMinor_lmul_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'yuKeevash_of_normalized' depends on axioms: [propext, Classical.choice, Quot.sound]
'normalized_two_enumeration' depends on axioms: [propext, Classical.choice, Quot.sound]
'yuKeevash_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'jointlyAttains_dim_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'doubledMinor_monomial_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'marginal_not_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
'ties_break_attainment' depends on axioms: [propext, Classical.choice, Quot.sound]
'tie_cancels_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'selection_cascade' depends on axioms: [propext, Classical.choice, Quot.sound]
'predicate_count_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
'union_bound_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'entropy_coeff_small' depends on axioms: [propext, Classical.choice, Quot.sound]
'traces_le_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
'linear_budget_loss' depends on axioms: [propext, Classical.choice, Quot.sound]
'selected_neighbors_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'cap48_forces_log_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'unary_vanishes' depends on axioms: [propext, Classical.choice, Quot.sound]
'MarkedStep.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'rtLinComb_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'rtBool_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'rowOp_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'identification_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
'transfer_scaling' depends on axioms: [propext, Classical.choice, Quot.sound]
'half_retained' depends on axioms: [propext, Classical.choice, Quot.sound]
'exists_name_hits_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'rounds_bound' depends on axioms: [propext, Quot.sound]
'cover_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'compressed_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
'second_cut_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'price_bound_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'wide_graph_one_sixth' depends on axioms: [propext, Classical.choice, Quot.sound]
'wide_graph_four_21' depends on axioms: [propext, Classical.choice, Quot.sound]
'price_method_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
'bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
'guard_charge' depends on axioms: [propext, Classical.choice, Quot.sound]
'stage_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'hazard_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'dependent_test_first_guard' depends on axioms: [propext, Classical.choice, Quot.sound]
'packing_union_needed' depends on axioms: [propext, Classical.choice, Quot.sound]
'loop4_depth_three' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Hygiene checks on both files:

* A whole-word, case-insensitive scan for every banned token in the `scripts/Axioms.lean` list finds nothing in the module outside the `#print axioms` commands. There is no custom axiom declaration.
* Finite checks use `decide` or `decide +kernel`. Neither adds axioms.
* There is no `set_option`.
* Neither file contains an absolute personal path or a file URL. All links are relative.
* The only files written are the module and this report.
