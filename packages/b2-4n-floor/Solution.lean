module

public import B2FourNFloor

/-!
# Palomar Solution Module (`Solution`)

Exports complete, foundation-clean proofs of all 16 headline theorems declared in `Challenge.lean`
inside `namespace B2FourNFloor`:
* `affineDisperser_b2_size_ge_3n` (Demenkov–Kulikov `3n - 4d`)
* `mishra_santhanam_4n_minus_10d` (Mishra–Santhanam `4n - 10d`)
* `affineDisperser_b2_size_ge_4n_minus_8d` (tightened LP-optimal `4n - 8d`)
* `exists_func_b2_size_ge_4n_sub_log` (existential `4n - O(log n)`)
* `walsh_parseval_barrier` (Walsh–Hadamard Parseval barrier)
* `bskFnBits_b2_size_ge_4n_minus_8d` (computable bit-vector BSK variant `4N - 8D`)
* `exists_irred_monicPolyOfBits` (existence of irreducible degree-`n` modulus over `𝔽_2`)
* `explicit_bsk_milestone_gt_3n` (concrete computable `> 3N` at `N = 162,090`)
* `explicit_bsk_milestone_gt_3_5n` (concrete computable `> 3.5N` at `N = 6,740,262`)
* `explicit_computable_bskBits_asymptotic_4n_sub_4_5` (asymptotic `(4 - 1/K)N` for existentially certified `(n, r, t, pLow)`)
* `explicit_computable_bskBits_4n_sub_n45` (explicit `4N - 2^15 N^(4/5)` deficit for existentially certified `(n, r, t, pLow)`)
* `universal_pair_farkas_le_4` (universal `c`-invariant `γ ≤ 4` rational LP Farkas barrier)
* `universal_pair_farkas_alpha_ge_4` (universal `c`-invariant `α ≥ 4`, `Γ ≥ 8` floor at `γ = 4`)
* `triplet_pure_and_chain_5n_tight` (exact rational LP optimum `γ = 5, α = 5, β₃ = 8` for `PureANDChainTripletPotential`)
* `full_b2_hybrid_triplet_barrier_4n` (exact rational LP barrier `γ ≤ 4` for `FullB2HybridPairTripletPotential`)
* `extended_local_potential_barrier_4n` (exact rational LP barrier `γ ≤ 4` for `ExtendedLocalPotential`)

All proofs depend strictly on Lean's three standard foundations
`[propext, Classical.choice, Quot.sound]`, with zero admitted goals, zero custom postulates,
and zero kernel-bypassing reduction tactics.
-/
