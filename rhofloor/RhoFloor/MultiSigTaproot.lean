module

public import RhoFloor.ProtocolBIP340
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Top Edge (Bitcoin Multi-Party Taproot Layer): Composed BIP-340 ZK-AGM Reduction, Rogue-Key Attack & `MuSig2` (`BIP-327`)

This module extends `RhoFloor.ProtocolBIP340` in two directions:

1. **Unified Standalone Composed BIP-340 ZK-ROM AGM Reduction (Closing Phase-2 Audit Finding #1):**
   * Defines a single standalone ECDLP reduction `bip340StandaloneExtractor` taking **only** the
     challenge public key `P = x • gen` (no secret key `x`, no real signing transcripts),
     simulator coins `simCoins : Fin qS → ZMod n × ZMod n`, and random-oracle challenges
     `cs : Fin qH → ZMod n`. It synthesizes `qS` simulated BIP-340 transcripts via
     `bip340SimVec (evenYRep P) simCoins` (aborting and outputting `0` if any simulated commitment
     hits infinity `R_i = 0`), then feeds them directly to `A.extract`.
   * Proves the single composed end-to-end theorem `secp256k1_bip340_composed_zk_agm_reduction`
     linking real-world forgery probability (over `(x ≠ 0, realValidSigs, cs)`) directly to
     `bip340StandaloneExtractor`'s actual ECDLP extraction rate (over `(x ≠ 0, simCoins, cs)`):
     $$\Pr_{\text{real}}[\text{forge}] \le \Pr_{\text{sim}}[\text{standalone extractor solves } x]
       + \frac{q_H}{n} + \frac{q_S}{n},$$
     together with exact multiplication-only `ℕ` counting and the companion RO-programming
     collision bound `≤ 2 q_S q_H / n` (`secp256k1_bip340_composed_zk_agm_with_ro_collision`).
   * *Model scope:* Covers the upfront-`qS`-transcript / adaptive-`qH`-hash BIP-340 AGM model
     (`Bip340EufCmaAlgAdversary`). Fully interactive interleaved signing-oracle queries require
     dynamic random-oracle programming, whose collision slack is bounded alongside for any static
     `qH`-tuple of `X`-coordinates `rs`.

2. **Naive Multi-Signature Rogue-Key Cancellation Attack on `Secp256k1`:**
   * Formalizes naive additive key aggregation `naiveKeyAgg P₁ P₂ := P₁ + P₂`.
   * Proves `secp256k1_naive_multisig_rogue_key_forgery`: for **every** honest victim public key
     `P₁`, **every** attacker secret `x₂ ≠ 0`, **every** nonce `k ≠ 0`, and **every** BIP-340
     challenge `c`, setting `P₂ := x₂ • gen - P₁` cancels `P₁` completely (`naiveKeyAgg P₁ P₂ =
     x₂ • gen`) and produces a 100% valid BIP-340 Taproot signature under
     `evenYRep (naiveKeyAgg P₁ P₂)` with zero victim interaction and zero knowledge of `dlog(P₁)`.

3. **Exact `BIP-327` (`MuSig2`) Key Aggregation, Two-Round Completeness & AGM Rogue-Key Reduction:**
   * Formalizes `m`-party key aggregation `keyAggPoint` and BIP-327's `SecondKey` optimization
     (`bip327SecondKey`, `bip327Coeffs`), proving that the first key always receives its hashed
     coefficient (`bip327Coeffs_first`) while the second distinct key receives coefficient `1`
     (`bip327Coeffs_secondKey_eq_one`).
   * Proves exact two-round honest `MuSig2` completeness (`musig2_completeness`,
     `musig2_completeness_bip327`): aggregating two-nonce partial signatures `s_i` yields a
     standard BIP-340 signature verifying under `Bip340Verify (evenYRep P_agg) r s c` — completely
     indistinguishable on-chain from a single-signer Taproot spend!
   * Proves a tight zero-rewinding AGM rogue-key reduction (`MuSig2KeyAggAlgAdversary`,
     `secp256k1_musig2_keyagg_extract`, `secp256k1_musig2_keyagg_counting_at`,
     `secp256k1_musig2_keyagg_agm_bound`) for `m` adversarial co-signers alongside honest target
     key `P₀ = x • gen`, making `qAgg` adaptive `KeyAgg` queries and `qH` adaptive BIP-340 hash
     queries:
     $$\Pr[\text{MuSig2 KeyAgg forge}] \le \Pr[\text{extract } x] + \frac{q_{\text{agg}} + q_H}{n},$$
     where `MuSig2KeyAggAlgAdversary` models honest target `P₀` in hashed slot `0` across `qAgg`
     fresh-coefficient queries (distinct key-lists, covering both full hashed coefficients and
     BIP-327's `SecondKey` optimization when `P₀` is hashed via `bip327Coeffs_cons_eq`); the
     complementary `SecondKey` Case B (where `P₀` itself receives fixed coefficient `1`) is proved
     separately via the standalone single-vector bound `bip327_secondKey_honest_bad_coeff_bound`
     and 2-party lemma `bip327_secondKey_pair_both_orderings`.
   * *Model scope:* `secp256k1_musig2_keyagg_agm_bound` models key-only (`qS = 0`) rogue-key
     forgeries against `KeyAgg` + BIP-340 signing challenges in the AGM + ROM. Proving full
     concurrent interactive multi-session signing security of `MuSig2` (defeating Wagner/ROS
     concurrent-session attacks) additionally requires two-nonce binding under the Algebraic
     One-More Discrete Logarithm (AOMDL) assumption (Nick–Ruffing–Seurin, CRYPTO 2021).

4. **Concrete `Secp256k1.n` Security Instantiation (`secp256k1_multisig_concrete_bounds`):**
   * Composed BIP-340 standalone ZK-AGM slack `(qH + qS) / n < 2⁻¹²⁶` (even `< 2⁻¹²⁷`) for
     `qH, qS ≤ 2¹²⁷`, and `MuSig2` KeyAgg AGM slack `(qAgg + qH) / n < 2⁻¹²⁶` for
     `qAgg, qH ≤ 2¹²⁷`.
-/

@[expose] public section

namespace RhoFloor.MultiSigTaproot

open RhoFloor.Secp256k1
open RhoFloor.AlgebraicGroupModel
open RhoFloor.ProtocolBIP340

/-! ## Private Arithmetic, Fintype & Causality-Counting Helpers -/

private theorem two_lt_n : 2 < n := by decide
private theorem pow255_lt_n : 2 ^ 255 < n := by decide

private theorem card_ne_zero_general {α : Type*} [Zero α] [Fintype α] [DecidableEq α] :
    Fintype.card {x : α // x ≠ 0} = Fintype.card α - 1 := by
  have h0 : Fintype.card {x : α // x = 0} = 1 := Fintype.card_unique
  rw [Fintype.card_subtype_compl, h0]

private theorem card_nonzero_zmod_n_of {inst : Fintype {x : ZMod n // x ≠ 0}} :
    @Fintype.card {x : ZMod n // x ≠ 0} inst = n - 1 := by
  have h : inst = @Subtype.fintype (ZMod n) (fun x => x ≠ 0) _ _ := Subsingleton.elim _ _
  rw [h]
  simpa only [ZMod.card] using card_ne_zero_general (α := ZMod n)

private theorem card_filter_prod_eq_sum {α β : Type*} [Fintype α] [Fintype β]
    (P : α × β → Prop)
    {d₁ : DecidablePred P} {d₂ : ∀ a : α, DecidablePred fun b : β => P (a, b)} :
    (@Finset.filter (α × β) P d₁ Finset.univ).card =
      ∑ a : α, (@Finset.filter β (fun b => P (a, b)) (d₂ a) Finset.univ).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : P (a, b) <;> simp [h]

private theorem card_causal_hit_le {q : ℕ} (j : Fin q)
    (target : (Fin q → ZMod n) → ZMod n)
    (hcausal : ∀ (v₁ v₂ : Fin q → ZMod n),
      (∀ i : Fin q, i.val < j.val → v₁ i = v₂ i) → target v₁ = target v₂) :
    n * (open Classical in
      (Finset.univ.filter fun v : Fin q → ZMod n => v j = target v).card) ≤ n ^ q := by
  classical
  set hit : Finset (Fin q → ZMod n) :=
    Finset.univ.filter fun v : Fin q → ZMod n => v j = target v
  let drop : (Fin q → ZMod n) → ({i : Fin q // i ≠ j} → ZMod n) :=
    fun v i => v i.1
  have hinj : Set.InjOn drop (hit : Set (Fin q → ZMod n)) := by
    intro v₁ h₁ v₂ h₂ hdrop
    simp only [Finset.mem_coe, hit, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    have hne_eq : ∀ i : Fin q, i ≠ j → v₁ i = v₂ i := fun i hij =>
      congrFun hdrop ⟨i, hij⟩
    have hlt_eq : ∀ i : Fin q, i.val < j.val → v₁ i = v₂ i := fun i hlt =>
      hne_eq i (fun h => by subst h; omega)
    have htgt : target v₁ = target v₂ := hcausal v₁ v₂ hlt_eq
    funext i
    by_cases hij : i = j
    · subst hij
      rw [h₁, h₂, htgt]
    · exact hne_eq i hij
  have hle_drop : hit.card ≤ Fintype.card ({i : Fin q // i ≠ j} → ZMod n) := by
    calc hit.card
        = (hit.image drop).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset ({i : Fin q // i ≠ j} → ZMod n)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card ({i : Fin q // i ≠ j} → ZMod n) := Finset.card_univ
  have hsub_card : Fintype.card {i : Fin q // i ≠ j} = q - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hpi_card : Fintype.card ({i : Fin q // i ≠ j} → ZMod n) = n ^ (q - 1) := by
    rw [Fintype.card_fun, ZMod.card, hsub_card]
  have hq_pos : 1 ≤ q := by have := j.isLt; omega
  calc n * hit.card
      ≤ n * n ^ (q - 1) := Nat.mul_le_mul_left n (hle_drop.trans_eq hpi_card)
    _ = n ^ (q - 1 + 1) := by rw [pow_succ, mul_comm]
    _ = n ^ q := by rw [Nat.sub_add_cancel hq_pos]

private theorem rat_div_le_of_mul_le {a b c d e : ℚ}
    (ha : 0 < a) (hb : 0 < b)
    (h : a * c ≤ a * d + e * b) :
    c / b ≤ d / b + e / a := by
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hdiv := div_le_div_of_nonneg_right h (le_of_lt (mul_pos ha hb))
  have hlhs : a * c / (a * b) = c / b := mul_div_mul_left c b ha_ne
  have hrhs : (a * d + e * b) / (a * b) = d / b + e / a := by
    rw [add_div, mul_div_mul_left d b ha_ne, mul_div_mul_right e a hb_ne]
  rwa [hlhs, hrhs] at hdiv

private theorem rat_div_le_of_cross_mul_le {a r s f e c₁ c₂ : ℚ}
    (ha : 0 < a) (hr : 0 < r) (hs : 0 < s)
    (h : a * f * s ≤ a * e * r + (c₁ + c₂) * r * s) :
    f / r ≤ e / s + c₁ / a + c₂ / a := by
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hs_ne : s ≠ 0 := ne_of_gt hs
  have hden_pos : 0 < a * r * s := mul_pos (mul_pos ha hr) hs
  have hdiv := div_le_div_of_nonneg_right h (le_of_lt hden_pos)
  have hlhs : a * f * s / (a * r * s) = f / r := by field_simp [ha_ne, hr_ne, hs_ne]
  have hrhs : (a * e * r + (c₁ + c₂) * r * s) / (a * r * s) = e / s + c₁ / a + c₂ / a := by
    field_simp [ha_ne, hr_ne, hs_ne]
    ring
  rwa [hlhs, hrhs] at hdiv

private theorem evenYSign_ne_zero (P : Subgroup) : evenYSign P ≠ 0 := by
  intro h0
  have h1 := evenYSign_mul_self P
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

private theorem pointX_isSome_iff_ne_zero (R : Subgroup) :
    (pointX R).isSome = true ↔ R ≠ 0 := by
  constructor
  · intro h
    cases hX : pointX R with
    | none => rw [hX] at h; simp at h
    | some r => exact ne_zero_of_pointX_eq_some hX
  · intro hne
    rcases exists_pointX_of_ne_zero hne with ⟨r, hr⟩
    rw [hr]
    rfl

/-! ## 1. Unified Standalone Composed BIP-340 ZK-ROM AGM Reduction -/

/-- **Standalone Composed BIP-340 ZK-AGM ECDLP Reduction:**
Takes **only** the public ECDLP challenge `P = x • gen` (no secret key `x`, no real signing
transcripts), simulator randomness `simCoins : Fin qS → ZMod n × ZMod n`, and hash challenges
`cs : Fin qH → ZMod n`.
1. Checks that none of the `qS` simulated BIP-340 commitments `R_i = s_i • gen - c_i • evenYRep P`
   hits infinity (`R_i = 0`), aborting (returning `0`) if any aborts.
2. Otherwise synthesizes `qS` simulated transcripts via `bip340SimVec (evenYRep P) simCoins` and
   invokes `A.extract P` to output a candidate discrete logarithm `x̂ : ZMod n`. -/
def bip340StandaloneExtractor {qS qH : ℕ}
    (A : Bip340EufCmaAlgAdversary qS qH) (P : Subgroup)
    (simCoins : Fin qS → ZMod n × ZMod n) (cs : Fin qH → ZMod n) : ZMod n :=
  let P_even := evenYRep P
  if ∀ i : Fin qS, (pointX ((simCoins i).2 • gen - (simCoins i).1 • P_even)).isSome = true then
    A.extract P (bip340SimVec P_even simCoins) cs
  else
    0

/-- For any non-aborting simulator coin vector `simCoins ∈ goodSimVecSet (evenYRep P) qS`,
`bip340StandaloneExtractor` reduces identically to `A.extract` on `bip340SimVec (evenYRep P) simCoins`. -/
theorem bip340StandaloneExtractor_of_mem_good {qS qH : ℕ}
    (A : Bip340EufCmaAlgAdversary qS qH) (P : Subgroup)
    {simCoins : Fin qS → ZMod n × ZMod n} (cs : Fin qH → ZMod n)
    (hgood : simCoins ∈ goodSimVecSet (evenYRep P) qS) :
    bip340StandaloneExtractor A P simCoins cs =
      A.extract P (bip340SimVec (evenYRep P) simCoins) cs := by
  have hne : ∀ i : Fin qS, (simCoins i).2 • gen - (simCoins i).1 • evenYRep P ≠ 0 := by
    classical
    unfold goodSimVecSet at hgood
    exact (Finset.mem_filter.mp hgood).2
  have hcond : ∀ i : Fin qS,
      (pointX ((simCoins i).2 • gen - (simCoins i).1 • evenYRep P)).isSome = true :=
    fun i => (pointX_isSome_iff_ne_zero _).mpr (hne i)
  unfold bip340StandaloneExtractor
  dsimp only
  split_ifs with h
  · rfl
  · exact absurd hcond h

/-- For any aborting simulator coin vector `simCoins ∉ goodSimVecSet (evenYRep P) qS`,
`bip340StandaloneExtractor` cleanly aborts and outputs `0`. -/
theorem bip340StandaloneExtractor_of_not_mem_good {qS qH : ℕ}
    (A : Bip340EufCmaAlgAdversary qS qH) (P : Subgroup)
    {simCoins : Fin qS → ZMod n × ZMod n} (cs : Fin qH → ZMod n)
    (hbad : simCoins ∉ goodSimVecSet (evenYRep P) qS) :
    bip340StandaloneExtractor A P simCoins cs = 0 := by
  have hnot : ¬ ∀ i : Fin qS,
      (pointX ((simCoins i).2 • gen - (simCoins i).1 • evenYRep P)).isSome = true := by
    intro hcond
    apply hbad
    classical
    unfold goodSimVecSet
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i =>
      (pointX_isSome_iff_ne_zero _).mp (hcond i)⟩
  unfold bip340StandaloneExtractor
  dsimp only
  split_ifs with h
  · exact absurd h hnot
  · rfl

/-- Per-key set of `(simCoins, cs)` pairs on which `bip340StandaloneExtractor` recovers `x`. -/
noncomputable def bip340StandaloneExtractSetAt {qS qH : ℕ}
    (A : Bip340EufCmaAlgAdversary qS qH) (x : ZMod n) :
    Finset ((Fin qS → ZMod n × ZMod n) × (Fin qH → ZMod n)) :=
  open Classical in
  Finset.univ.filter fun vcs =>
    bip340StandaloneExtractor A (x • gen) vcs.1 vcs.2 = x

/-- Full sample-space set of `(x ≠ 0, simCoins, cs)` triples on which `bip340StandaloneExtractor`
solves the `secp256k1` ECDLP challenge `P = x • gen`. -/
noncomputable def bip340StandaloneExtractSet {qS qH : ℕ}
    (A : Bip340EufCmaAlgAdversary qS qH) :
    Finset ({x : ZMod n // x ≠ 0} × ((Fin qS → ZMod n × ZMod n) × (Fin qH → ZMod n))) :=
  open Classical in
  Finset.univ.filter fun xvcs =>
    bip340StandaloneExtractor A (xvcs.1.1 • gen) xvcs.2.1 xvcs.2.2 = xvcs.1.1

/-- Exact cardinality of the standalone reduction's full sample space
`{x ≠ 0} × ((ZMod n × ZMod n) ^ qS × (ZMod n) ^ qH)`. -/
theorem card_bip340StandaloneSpace (qS qH : ℕ) :
    Fintype.card ({x : ZMod n // x ≠ 0} × ((Fin qS → ZMod n × ZMod n) × (Fin qH → ZMod n))) =
      (n - 1) * (n ^ 2) ^ qS * n ^ qH := by
  rw [Fintype.card_prod, Fintype.card_prod, card_nonzero_zmod_n_of, Fintype.card_fun,
    Fintype.card_prod, ZMod.card, Fintype.card_fin, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    ← sq, mul_assoc]

/-- Exact `2 ^ qS`-to-1 correspondence between `bip340StandaloneExtractor`'s per-key ECDLP success
count and `A`'s real-transcript extraction count (for every nonzero secret key `x ≠ 0`). -/
theorem card_bip340StandaloneExtractSetAt {qS qH : ℕ}
    (A : Bip340EufCmaAlgAdversary qS qH) {x : ZMod n} (hx : x ≠ 0) :
    (bip340StandaloneExtractSetAt A x).card =
      2 ^ qS * ∑ sigT ∈ validSigVecSet (evenYRep (x • gen)) qS,
        (A.extractSetAt x sigT).card := by
  classical
  set P : Subgroup := x • gen
  set P_even : Subgroup := evenYRep P
  have hsum :
      (bip340StandaloneExtractSetAt A x).card =
        ∑ v : Fin qS → ZMod n × ZMod n,
          (Finset.univ.filter fun cs : Fin qH → ZMod n =>
            bip340StandaloneExtractor A P v cs = x).card := by
    unfold bip340StandaloneExtractSetAt
    exact card_filter_prod_eq_sum
      (fun vcs : (Fin qS → ZMod n × ZMod n) × (Fin qH → ZMod n) =>
        bip340StandaloneExtractor A P vcs.1 vcs.2 = x)
  rw [hsum]
  have hrestrict :
      ∑ v : Fin qS → ZMod n × ZMod n,
          (Finset.univ.filter fun cs : Fin qH → ZMod n =>
            bip340StandaloneExtractor A P v cs = x).card =
        ∑ v ∈ goodSimVecSet P_even qS,
          (A.extractSetAt x (bip340SimVec P_even v)).card := by
    rw [← Finset.sum_subset (Finset.subset_univ (goodSimVecSet P_even qS))]
    · refine Finset.sum_congr rfl fun v hv => ?_
      unfold Bip340EufCmaAlgAdversary.extractSetAt
      congr 1
      ext cs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [bip340StandaloneExtractor_of_mem_good A P cs hv]
    · intro v _ hv
      have hemp :
          (Finset.univ.filter fun cs : Fin qH → ZMod n =>
            bip340StandaloneExtractor A P v cs = x) = ∅ := by
        ext cs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rw [bip340StandaloneExtractor_of_not_mem_good A P cs hv]
        exact hx.symm
      rw [hemp, Finset.card_empty]
  rw [hrestrict]
  exact bip340_sim_sum_eq P_even (fun sigT => (A.extractSetAt x sigT).card)

/-- Exact full-space `2 ^ qS`-to-1 correspondence:
`(bip340StandaloneExtractSet A).card = 2 ^ qS * A.totalExtractCount`. -/
theorem card_bip340StandaloneExtractSet {qS qH : ℕ}
    (A : Bip340EufCmaAlgAdversary qS qH) :
    (bip340StandaloneExtractSet A).card = 2 ^ qS * A.totalExtractCount := by
  classical
  have hsum :
      (bip340StandaloneExtractSet A).card =
        ∑ x : {x : ZMod n // x ≠ 0}, (bip340StandaloneExtractSetAt A x.1).card := by
    unfold bip340StandaloneExtractSet bip340StandaloneExtractSetAt
    exact card_filter_prod_eq_sum
      (fun xvcs : {x : ZMod n // x ≠ 0} × ((Fin qS → ZMod n × ZMod n) × (Fin qH → ZMod n)) =>
        bip340StandaloneExtractor A (xvcs.1.1 • gen) xvcs.2.1 xvcs.2.2 = xvcs.1.1)
  rw [hsum]
  unfold Bip340EufCmaAlgAdversary.totalExtractCount
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact card_bip340StandaloneExtractSetAt A x.2

/-- Partition identity for simulator randomness vectors: non-aborting (`2 ^ qS * |validSigVecSet|`)
plus aborting (`|simBadVecSet|`) equals `(n ^ 2) ^ qS`. -/
theorem card_goodSimVecSet_add_bad (P : Subgroup) (qS : ℕ) :
    2 ^ qS * (n * ((n - 1) / 2)) ^ qS + (simBadVecSet P qS).card = (n ^ 2) ^ qS := by
  classical
  have hgood : (goodSimVecSet P qS).card = 2 ^ qS * (n * ((n - 1) / 2)) ^ qS := by
    have hsum := bip340_sim_sum_eq P (qS := qS) (fun _ => 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one, card_validSigVecSet] at hsum
    exact hsum
  have hdisj : Disjoint (goodSimVecSet P qS) (simBadVecSet P qS) := by
    rw [Finset.disjoint_left]
    intro v hvg hvb
    simp only [goodSimVecSet, simBadVecSet, Finset.mem_filter, Finset.mem_univ, true_and] at hvg hvb
    rcases hvb with ⟨i, hi⟩
    exact hvg i hi
  have hunion : goodSimVecSet P qS ∪ simBadVecSet P qS = Finset.univ := by
    ext v
    simp only [Finset.mem_union, goodSimVecSet, simBadVecSet, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    by_cases h : ∀ i : Fin qS, (v i).2 • gen - (v i).1 • P ≠ 0
    · left; exact h
    · right
      push Not at h
      exact h
  have hcard_all : Fintype.card (Fin qS → ZMod n × ZMod n) = (n ^ 2) ^ qS := by
    rw [Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_fin, ← sq]
  calc 2 ^ qS * (n * ((n - 1) / 2)) ^ qS + (simBadVecSet P qS).card
      = (goodSimVecSet P qS).card + (simBadVecSet P qS).card := by rw [hgood]
    _ = (goodSimVecSet P qS ∪ simBadVecSet P qS).card := (Finset.card_union_of_disjoint hdisj).symm
    _ = (Finset.univ : Finset (Fin qS → ZMod n × ZMod n)).card := by rw [hunion]
    _ = (n ^ 2) ^ qS := by rw [Finset.card_univ, hcard_all]

private theorem totalExtractCount_le_realSpace {qS qH : ℕ}
    (A : Bip340EufCmaAlgAdversary qS qH) :
    A.totalExtractCount ≤ (n - 1) * (n * ((n - 1) / 2)) ^ qS * n ^ qH := by
  unfold Bip340EufCmaAlgAdversary.totalExtractCount
  have hcs_card : Fintype.card (Fin qH → ZMod n) = n ^ qH := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hinner : ∀ x : {x : ZMod n // x ≠ 0},
      ∑ sigT ∈ validSigVecSet (evenYRep (x.1 • gen)) qS, (A.extractSetAt x.1 sigT).card ≤
        (n * ((n - 1) / 2)) ^ qS * n ^ qH := by
    intro x
    calc ∑ sigT ∈ validSigVecSet (evenYRep (x.1 • gen)) qS, (A.extractSetAt x.1 sigT).card
        ≤ ∑ _sigT ∈ validSigVecSet (evenYRep (x.1 • gen)) qS, n ^ qH := by
          refine Finset.sum_le_sum fun sigT _ => ?_
          calc (A.extractSetAt x.1 sigT).card
              ≤ Fintype.card (Fin qH → ZMod n) := Finset.card_le_univ _
            _ = n ^ qH := hcs_card
      _ = (n * ((n - 1) / 2)) ^ qS * n ^ qH := by
          rw [Finset.sum_const, card_validSigVecSet, smul_eq_mul]
  calc ∑ x : {x : ZMod n // x ≠ 0},
          ∑ sigT ∈ validSigVecSet (evenYRep (x.1 • gen)) qS, (A.extractSetAt x.1 sigT).card
      ≤ ∑ _x : {x : ZMod n // x ≠ 0}, (n * ((n - 1) / 2)) ^ qS * n ^ qH :=
        Finset.sum_le_sum fun x _ => hinner x
    _ = (n - 1) * ((n * ((n - 1) / 2)) ^ qS * n ^ qH) := by
        rw [Finset.sum_const, Finset.card_univ, card_nonzero_zmod_n_of, smul_eq_mul]
    _ = (n - 1) * (n * ((n - 1) / 2)) ^ qS * n ^ qH := by ring

/-- **Unified Standalone Composed BIP-340 ZK-ROM AGM Reduction (`Secp256k1`):**
Directly bounds the real-world forgery probability of ANY upfront-`qS`-transcript / adaptive-`qH`-hash
algebraic BIP-340 adversary `A` by the actual ECDLP success rate of the single standalone reduction
`bip340StandaloneExtractor A` (which takes ONLY `P = x • gen` and simulated coins, with zero access
to `x` or real signing transcripts):
1. Exact multiplication-only `ℕ` inequality (valid for all `qS, qH ≥ 0`):
   `n * totalForgeCount * simSpace ≤ n * standaloneExtractCount * realSpace + (qH + qS) * realSpace * simSpace`.
2. Exact `ℚ` probability bound:
   $$\Pr_{\text{real}}[\text{forge}] \le \Pr_{\text{sim}}[\text{bip340StandaloneExtractor solves } x]
     + \frac{q_H}{n} + \frac{q_S}{n}.$$ -/
theorem secp256k1_bip340_composed_zk_agm_reduction {qS qH : ℕ}
    (A : Bip340EufCmaAlgAdversary qS qH) :
    let realSpace : ℕ := (n - 1) * (n * ((n - 1) / 2)) ^ qS * n ^ qH
    let simSpace : ℕ := (n - 1) * (n ^ 2) ^ qS * n ^ qH
    n * A.totalForgeCount * simSpace ≤
      n * (bip340StandaloneExtractSet A).card * realSpace +
        (qH + qS) * realSpace * simSpace ∧
    (A.totalForgeCount : ℚ) / (realSpace : ℚ) ≤
      ((bip340StandaloneExtractSet A).card : ℚ) / (simSpace : ℚ) +
        (qH : ℚ) / (n : ℚ) + (qS : ℚ) / (n : ℚ) := by
  intro realSpace simSpace
  set B : ℕ := (simBadVecSet gen qS).card
  have hpart : 2 ^ qS * (n * ((n - 1) / 2)) ^ qS + B = (n ^ 2) ^ qS :=
    card_goodSimVecSet_add_bad gen qS
  have hsim_split : simSpace = 2 ^ qS * realSpace + (n - 1) * B * n ^ qH := by
    dsimp only [simSpace, realSpace]
    calc (n - 1) * (n ^ 2) ^ qS * n ^ qH
        = (n - 1) * (2 ^ qS * (n * ((n - 1) / 2)) ^ qS + B) * n ^ qH := by rw [hpart]
      _ = 2 ^ qS * ((n - 1) * (n * ((n - 1) / 2)) ^ qS * n ^ qH) +
            (n - 1) * B * n ^ qH := by ring
  have hB_le : n * B ≤ qS * (n ^ 2) ^ qS := (bip340_sim_abort_bound gen qS).1
  have hE_le : A.totalExtractCount ≤ realSpace := totalExtractCount_le_realSpace A
  have hE_sim : (bip340StandaloneExtractSet A).card = 2 ^ qS * A.totalExtractCount :=
    card_bip340StandaloneExtractSet A
  have hforge_real : n * A.totalForgeCount ≤ n * A.totalExtractCount + qH * realSpace :=
    (secp256k1_agm_bip340_euf_cma_total_advantage_bound A).1
  have hstep_sim :
      n * A.totalExtractCount * simSpace ≤
        n * (bip340StandaloneExtractSet A).card * realSpace + qS * realSpace * simSpace := by
    have hmul_B :
        A.totalExtractCount * ((n - 1) * (n * B) * n ^ qH) ≤
          realSpace * ((n - 1) * (qS * (n ^ 2) ^ qS) * n ^ qH) := by
      refine Nat.mul_le_mul hE_le ?_
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hB_le)
    calc n * A.totalExtractCount * simSpace
        = n * A.totalExtractCount * (2 ^ qS * realSpace + (n - 1) * B * n ^ qH) := by
          rw [hsim_split]
      _ = n * (2 ^ qS * A.totalExtractCount) * realSpace +
            A.totalExtractCount * ((n - 1) * (n * B) * n ^ qH) := by ring
      _ ≤ n * (2 ^ qS * A.totalExtractCount) * realSpace +
            realSpace * ((n - 1) * (qS * (n ^ 2) ^ qS) * n ^ qH) :=
          Nat.add_le_add_left hmul_B _
      _ = n * (bip340StandaloneExtractSet A).card * realSpace +
            qS * realSpace * simSpace := by
          rw [hE_sim]
          dsimp only [simSpace]
          ring
  have hnat :
      n * A.totalForgeCount * simSpace ≤
        n * (bip340StandaloneExtractSet A).card * realSpace +
          (qH + qS) * realSpace * simSpace := by
    calc n * A.totalForgeCount * simSpace
        ≤ (n * A.totalExtractCount + qH * realSpace) * simSpace :=
          Nat.mul_le_mul_right simSpace hforge_real
      _ = n * A.totalExtractCount * simSpace + qH * realSpace * simSpace := by ring
      _ ≤ (n * (bip340StandaloneExtractSet A).card * realSpace +
            qS * realSpace * simSpace) + qH * realSpace * simSpace :=
          Nat.add_le_add_right hstep_sim _
      _ = n * (bip340StandaloneExtractSet A).card * realSpace +
            (qH + qS) * realSpace * simSpace := by ring
  refine ⟨hnat, ?_⟩
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr n_prime.pos
  have hgt := two_lt_n
  have hnm1_pos : 0 < n - 1 := by omega
  have hhalf_pos : 0 < (n - 1) / 2 := by omega
  have hreal_pos_nat : 0 < realSpace := by
    dsimp only [realSpace]
    exact Nat.mul_pos
      (Nat.mul_pos hnm1_pos (Nat.pow_pos (Nat.mul_pos n_prime.pos hhalf_pos)))
      (Nat.pow_pos n_prime.pos)
  have hsim_pos_nat : 0 < simSpace := by
    dsimp only [simSpace]
    exact Nat.mul_pos
      (Nat.mul_pos hnm1_pos (Nat.pow_pos (Nat.pow_pos n_prime.pos)))
      (Nat.pow_pos n_prime.pos)
  have hr_pos : (0 : ℚ) < (realSpace : ℚ) := Nat.cast_pos.mpr hreal_pos_nat
  have hs_pos : (0 : ℚ) < (simSpace : ℚ) := Nat.cast_pos.mpr hsim_pos_nat
  have hq_nat :
      (n : ℚ) * (A.totalForgeCount : ℚ) * (simSpace : ℚ) ≤
        (n : ℚ) * ((bip340StandaloneExtractSet A).card : ℚ) * (realSpace : ℚ) +
          ((qH : ℚ) + (qS : ℚ)) * (realSpace : ℚ) * (simSpace : ℚ) := by
    exact_mod_cast hnat
  exact rat_div_le_of_cross_mul_le hn_pos hr_pos hs_pos hq_nat

/-- **Composed BIP-340 ZK-AGM Reduction Bundled with RO-Programming Collision Bound:**
Combines `secp256k1_bip340_composed_zk_agm_reduction` with the signing-simulation RO-programming
collision bound `≤ 2 qS qH / n` against any static `qH`-tuple of queried `X`-coordinates `rs`. -/
theorem secp256k1_bip340_composed_zk_agm_with_ro_collision {qS qH : ℕ}
    (A : Bip340EufCmaAlgAdversary qS qH) (P : Subgroup) (rs : Fin qH → ZMod p) :
    let realSpace : ℕ := (n - 1) * (n * ((n - 1) / 2)) ^ qS * n ^ qH
    let simSpace : ℕ := (n - 1) * (n ^ 2) ^ qS * n ^ qH
    (A.totalForgeCount : ℚ) / (realSpace : ℚ) ≤
      ((bip340StandaloneExtractSet A).card : ℚ) / (simSpace : ℚ) +
        (qH : ℚ) / (n : ℚ) + (qS : ℚ) / (n : ℚ) ∧
    ((simCollisionVecSet P qS rs).card : ℚ) / (((n ^ 2) ^ qS : ℕ) : ℚ) ≤
      (2 * (qS : ℚ) * (qH : ℚ)) / (n : ℚ) :=
  ⟨(secp256k1_bip340_composed_zk_agm_reduction A).2,
   (bip340_sim_programming_collision_bound P qS rs).2⟩

/-! ## 2. Naive Multi-Signature Rogue-Key Cancellation Attack on `Secp256k1` -/

/-- Naive (insecure) additive two-party key aggregation `P_agg = P₁ + P₂`. -/
def naiveKeyAgg (P₁ P₂ : Subgroup) : Subgroup :=
  P₁ + P₂

/-- **Explicit Rogue-Key Cancellation Attack on Naive Taproot Multi-Signatures (`Secp256k1`):**
For **EVERY** honest victim public key `P₁ : Subgroup`, **EVERY** attacker secret `x₂ ≠ 0`,
**EVERY** nonce `k ≠ 0`, and **EVERY** BIP-340 challenge `c : ZMod n`:
1. Choosing rogue key `P₂ := x₂ • gen - P₁` cancels `P₁` completely (`naiveKeyAgg P₁ P₂ = x₂ • gen`).
2. The attacker outputs a **100% valid BIP-340 signature** `(r, s)` passing
   `Bip340Verify (evenYRep (naiveKeyAgg P₁ P₂)) r s c` with **zero interaction** with the honest
   victim and **zero knowledge of `dlog(P₁)`**. -/
theorem secp256k1_naive_multisig_rogue_key_forgery
    (P₁ : Subgroup) (x₂ k c : ZMod n) (hx₂ : x₂ ≠ 0) (hk : k ≠ 0) :
    let P₂ := x₂ • gen - P₁
    let R := evenYRep (k • gen)
    let d := evenYSign (x₂ • gen) * x₂
    let k' := evenYSign (k • gen) * k
    let s := k' + c * d
    naiveKeyAgg P₁ P₂ = x₂ • gen ∧
    ∃ r : ZMod p, pointX R = some r ∧
      Bip340Verify (evenYRep (naiveKeyAgg P₁ P₂)) r s c := by
  intro P₂ R d k' s
  have hagg : naiveKeyAgg P₁ P₂ = x₂ • gen := by
    unfold naiveKeyAgg
    dsimp only [P₂]
    exact add_sub_cancel P₁ (x₂ • gen)
  have hk_pt_ne : k • gen ≠ 0 := by
    intro h0
    rcases smul_eq_zero.mp h0 with hk0 | hg0
    · exact hk hk0
    · exact gen_ne_zero hg0
  rcases exists_pointX_of_ne_zero (evenYRep_ne_zero hk_pt_ne) with ⟨r, hr⟩
  refine ⟨hagg, r, hr, ?_⟩
  rw [hagg]
  exact bip340_completeness x₂ k c hx₂ hk r hr

/-- Algebraic view of the naive rogue-key attack: `P₂ = x₂ • gen + (-1) • P₁` forces the victim
key's coefficient in `naiveKeyAgg P₁ P₂` to `1 + (-1) = 0` deterministically (probability `1`). -/
theorem naiveKeyAgg_rogue_key_cancels_victim (P₁ : Subgroup) (x₂ : ZMod n) :
    AlgRep P₁ (x₂ • gen - P₁) x₂ (-1) ∧
    (1 : ZMod n) + (-1 : ZMod n) = 0 ∧
    naiveKeyAgg P₁ (x₂ • gen - P₁) = x₂ • gen + ((1 : ZMod n) + (-1 : ZMod n)) • P₁ := by
  refine ⟨?_, by ring, ?_⟩
  · unfold AlgRep
    rw [neg_one_smul, sub_eq_add_neg]
  · unfold naiveKeyAgg
    rw [add_neg_cancel, zero_smul, add_zero, add_sub_cancel]

/-! ## 3. Exact `BIP-327` (`MuSig2`) Key Aggregation, Two-Round Completeness & AGM Security -/

/-! ### 3a. `BIP-327` Key Aggregation & `SecondKey` Optimization -/

/-- **BIP-327 (`MuSig2`) Aggregate Public Key:**
Given `m` signer public keys `Ps : Fin m → Subgroup` and scalar aggregation coefficients
`coeffs : Fin m → ZMod n`, returns `P_agg = ∑ i : Fin m, coeffs i • Ps i`. -/
def keyAggPoint {m : ℕ} (Ps : Fin m → Subgroup) (coeffs : Fin m → ZMod n) : Subgroup :=
  ∑ i : Fin m, coeffs i • Ps i

/-- **BIP-327 `GetSecondKey`:**
Returns `some Q` where `Q` is the first public key in `Ps` strictly distinct from `Ps 0`, or
`none` if all public keys are identical (or `m = 0`). -/
noncomputable def bip327SecondKey {m : ℕ} (Ps : Fin m → Subgroup) : Option Subgroup :=
  open Classical in
  if hm : 0 < m then
    let pk0 := Ps ⟨0, hm⟩
    ((List.finRange m).find? fun i => decide (Ps i ≠ pk0)).map Ps
  else
    none

/-- **BIP-327 `KeyAggCoeff` with the `SecondKey` Optimization:**
Assigns scalar `1` to every occurrence of `bip327SecondKey Ps` (saving one scalar multiplication),
and the hashed scalar `h i` to every other key. -/
noncomputable def bip327Coeffs {m : ℕ} (Ps : Fin m → Subgroup) (h : Fin m → ZMod n) :
    Fin m → ZMod n :=
  open Classical in
  fun i => if some (Ps i) = bip327SecondKey Ps then 1 else h i

/-- `bip327SecondKey Ps` is never equal to the first key `Ps ⟨0, hm⟩`. -/
theorem bip327SecondKey_ne_first {m : ℕ} (hm : 0 < m) (Ps : Fin m → Subgroup) :
    some (Ps ⟨0, hm⟩) ≠ bip327SecondKey Ps := by
  classical
  unfold bip327SecondKey
  simp only [hm, ↓reduceDIte]
  cases hfind : (List.finRange m).find? (fun i => decide (Ps i ≠ Ps ⟨0, hm⟩)) with
  | none => simp
  | some k =>
    have hsat := List.find?_some hfind
    have hne : Ps k ≠ Ps ⟨0, hm⟩ := of_decide_eq_true hsat
    simp only [Option.map_some, ne_eq, Option.some.injEq]
    exact hne.symm

/-- Under BIP-327's `SecondKey` optimization, the first key ALWAYS receives its hashed coefficient
`h ⟨0, hm⟩` (never `1`). -/
theorem bip327Coeffs_first {m : ℕ} (hm : 0 < m) (Ps : Fin m → Subgroup) (h : Fin m → ZMod n) :
    bip327Coeffs Ps h ⟨0, hm⟩ = h ⟨0, hm⟩ := by
  classical
  unfold bip327Coeffs
  simp only [bip327SecondKey_ne_first hm Ps, ↓reduceIte]

/-- Every occurrence of `bip327SecondKey Ps` receives scalar coefficient `1`. -/
theorem bip327Coeffs_secondKey_eq_one {m : ℕ} (Ps : Fin m → Subgroup) (h : Fin m → ZMod n)
    {i : Fin m} (hi : some (Ps i) = bip327SecondKey Ps) :
    bip327Coeffs Ps h i = 1 := by
  classical
  unfold bip327Coeffs
  simp only [hi, ↓reduceIte]

/-- For `(m + 1)` signers `Fin.cons P₀ rogueKeys`, BIP-327's `SecondKey`-optimized coefficients
give `a₀` to `P₀` at slot `0`, and assign coefficients to `rogueKeys` **completely independently
of `a₀`**. -/
theorem bip327Coeffs_cons_eq {m : ℕ} (P₀ : Subgroup) (rogueKeys : Fin m → Subgroup)
    (a₀ : ZMod n) (h_rogue : Fin m → ZMod n) :
    bip327Coeffs (Fin.cons P₀ rogueKeys) (Fin.cons a₀ h_rogue) =
      Fin.cons a₀ (fun i =>
        if some (rogueKeys i) = bip327SecondKey (Fin.cons P₀ rogueKeys) then 1 else h_rogue i) := by
  classical
  funext j
  refine Fin.cases ?_ ?_ j
  · exact bip327Coeffs_first (Nat.succ_pos m) (Fin.cons P₀ rogueKeys) (Fin.cons a₀ h_rogue)
  · intro i
    unfold bip327Coeffs
    simp only [Fin.cons_succ]

/-- For two distinct keys `![P₁, P₀]` (`P₁ ≠ P₀`), `P₀` is the BIP-327 `SecondKey`, so
`bip327Coeffs ![P₁, P₀] ![a₁, a₀] = ![a₁, 1]`. -/
theorem bip327Coeffs_pair_distinct {P₁ P₀ : Subgroup} (hne : P₁ ≠ P₀) (a₁ a₀ : ZMod n) :
    bip327SecondKey ![P₁, P₀] = some P₀ ∧
    bip327Coeffs ![P₁, P₀] ![a₁, a₀] = ![a₁, 1] := by
  classical
  have hsec : bip327SecondKey ![P₁, P₀] = some P₀ := by
    unfold bip327SecondKey
    have hm : 0 < 2 := by omega
    simp only [hm, ↓reduceDIte]
    have hfin : List.finRange 2 = [0, 1] := by decide
    rw [hfin]
    simp [List.find?, hne.symm]
  refine ⟨hsec, ?_⟩
  funext i
  fin_cases i
  · exact bip327Coeffs_first (by omega) ![P₁, P₀] ![a₁, a₀]
  · exact bip327Coeffs_secondKey_eq_one ![P₁, P₀] ![a₁, a₀] (by simpa using hsec.symm)

/-! ### 3b. Honest Two-Round `MuSig2` Multi-Signature Completeness -/

/-- Two-round `MuSig2` aggregate nonce identity: combining round-1 nonce sums `R₁ = ∑ r₁_i • gen`
and `R₂ = ∑ r₂_i • gen` with binding factor `b` equals `∑ (r₁_i + b * r₂_i) • gen`. -/
theorem musig2_aggNonce_eq {m : ℕ} (r₁ r₂ : Fin m → ZMod n) (b : ZMod n) :
    (∑ i : Fin m, r₁ i • gen) + b • (∑ i : Fin m, r₂ i • gen) =
      ∑ i : Fin m, (r₁ i + b * r₂ i) • gen := by
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_smul, smul_smul]

/-- **BIP-327 Partial Signature Verification Equation:**
Each honest co-signer `i`'s partial signature `s_i = sgnR * (r₁ i + b * r₂ i) + c * sgnP * coeffs i * xs i`
satisfies `s_i • gen = sgnR • (r₁ i • gen + b • (r₂ i • gen)) + (c * sgnP * coeffs i) • (xs i • gen)`. -/
theorem musig2_partial_sig_verify {m : ℕ} (xs r₁ r₂ coeffs : Fin m → ZMod n)
    (b c sgnP sgnR : ZMod n) (i : Fin m) :
    let k_i := r₁ i + b * r₂ i
    let s_i := sgnR * k_i + c * sgnP * coeffs i * xs i
    s_i • gen =
      sgnR • (r₁ i • gen + b • (r₂ i • gen)) + (c * sgnP * coeffs i) • (xs i • gen) := by
  intro k_i s_i
  dsimp only [s_i, k_i]
  rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, ← add_smul, ← add_smul]
  congr 1
  ring

/-- **Exact Honest Two-Round `MuSig2` Completeness (`Secp256k1` Taproot BIP-340 Verification):**
Given `m` honest signers with secret keys `xs`, two nonce vectors `r₁ r₂`, binding factor `b`,
effective nonces `k_i := r₁ i + b * r₂ i`, aggregate nonce `R := ∑ i, k_i • gen ≠ 0`, aggregate
public key `P_agg := keyAggPoint (fun i => xs i • gen) coeffs ≠ 0`, parity signs
`sgnR := evenYSign R` and `sgnP := evenYSign P_agg`, partial signatures
`s_i := sgnR * k_i + c * sgnP * coeffs i * xs i`, and aggregate signature `s := ∑ i, s_i`:
the resulting signature `(r, s)` passes **standard single-signer `Bip340Verify (evenYRep P_agg) r s c`**
unconditionally — proving on-chain indistinguishability from single-signer Taproot spends! -/
theorem musig2_completeness {m : ℕ}
    (xs r₁ r₂ coeffs : Fin m → ZMod n) (b c : ZMod n)
    (hP_ne : keyAggPoint (fun i => xs i • gen) coeffs ≠ 0)
    (hR_ne : (∑ i : Fin m, (r₁ i + b * r₂ i) • gen) ≠ 0)
    (r : ZMod p) (hr : pointX (evenYRep (∑ i : Fin m, (r₁ i + b * r₂ i) • gen)) = some r) :
    let Ps := fun i : Fin m => xs i • gen
    let P_agg := keyAggPoint Ps coeffs
    let k_eff := fun i : Fin m => r₁ i + b * r₂ i
    let R := ∑ i : Fin m, k_eff i • gen
    let sgnP := evenYSign P_agg
    let sgnR := evenYSign R
    let s := ∑ i : Fin m, (sgnR * k_eff i + c * sgnP * coeffs i * xs i)
    Bip340Verify (evenYRep P_agg) r s c := by
  intro Ps P_agg k_eff R sgnP sgnR s
  have hP_scalar : P_agg = (∑ i : Fin m, coeffs i * xs i) • gen := by
    dsimp only [P_agg, keyAggPoint, Ps]
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]
  have hR_scalar : R = (∑ i : Fin m, k_eff i) • gen := by
    dsimp only [R]
    rw [Finset.sum_smul]
  have hP_even : evenYRep P_agg = (sgnP * ∑ i : Fin m, coeffs i * xs i) • gen := by
    dsimp only [sgnP]
    rw [evenYRep_eq_sign_smul, hP_scalar, smul_smul]
  have hR_even : evenYRep R = (sgnR * ∑ i : Fin m, k_eff i) • gen := by
    dsimp only [sgnR]
    rw [evenYRep_eq_sign_smul, hR_scalar, smul_smul]
  have hs_sum :
      s = sgnR * (∑ i : Fin m, k_eff i) + c * (sgnP * ∑ i : Fin m, coeffs i * xs i) := by
    dsimp only [s]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    calc ∑ i : Fin m, c * sgnP * coeffs i * xs i
        = ∑ i : Fin m, (c * sgnP) * (coeffs i * xs i) := by
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = (c * sgnP) * ∑ i : Fin m, coeffs i * xs i := (Finset.mul_sum _ _ _).symm
      _ = c * (sgnP * ∑ i : Fin m, coeffs i * xs i) := by ring
  have hrecon : s • gen - c • evenYRep P_agg = evenYRep R := by
    rw [hs_sum, hP_even, hR_even, add_smul, smul_smul, add_sub_cancel_right]
  refine ⟨evenYRep_ne_zero hP_ne, evenYRep_hasEvenY hP_ne, ?_⟩
  dsimp only
  rw [hrecon]
  exact ⟨evenYRep_ne_zero hR_ne, evenYRep_hasEvenY hR_ne, hr⟩

/-- Specialization of `musig2_completeness` directly to BIP-327's `SecondKey`-optimized
coefficients `bip327Coeffs`. -/
theorem musig2_completeness_bip327 {m : ℕ}
    (xs r₁ r₂ h : Fin m → ZMod n) (b c : ZMod n)
    (hP_ne : keyAggPoint (fun i => xs i • gen) (bip327Coeffs (fun i => xs i • gen) h) ≠ 0)
    (hR_ne : (∑ i : Fin m, (r₁ i + b * r₂ i) • gen) ≠ 0)
    (r : ZMod p) (hr : pointX (evenYRep (∑ i : Fin m, (r₁ i + b * r₂ i) • gen)) = some r) :
    let Ps := fun i : Fin m => xs i • gen
    let coeffs := bip327Coeffs Ps h
    let P_agg := keyAggPoint Ps coeffs
    let k_eff := fun i : Fin m => r₁ i + b * r₂ i
    let R := ∑ i : Fin m, k_eff i • gen
    let s := ∑ i : Fin m, (evenYSign R * k_eff i + c * evenYSign P_agg * coeffs i * xs i)
    Bip340Verify (evenYRep P_agg) r s c :=
  musig2_completeness xs r₁ r₂ (bip327Coeffs (fun i => xs i • gen) h) b c hP_ne hR_ne r hr

/-! ### 3c. Tight Key-Aggregation AGM Reduction for `MuSig2` (`BIP-327`) -/

/-- Multi-input commitment collapse: any algebraic commitment over `{gen, P₀, P_1, …, P_m}` where
each rogue key `P_i = α_i • gen + β_i • P₀` collapses directly to an `AlgRep P₀` over `{gen, P₀}`. -/
theorem musig2_commit_collapse {m : ℕ} {P₀ R : Subgroup}
    {rogueKeys : Fin m → Subgroup} {α β γ : Fin m → ZMod n} {u₀ v₀ : ZMod n}
    (hRogue : ∀ i : Fin m, rogueKeys i = α i • gen + β i • P₀)
    (hRep : R = u₀ • gen + v₀ • P₀ + ∑ i : Fin m, γ i • rogueKeys i) :
    AlgRep P₀ R (u₀ + ∑ i : Fin m, γ i * α i) (v₀ + ∑ i : Fin m, γ i * β i) := by
  unfold AlgRep
  rw [hRep, add_smul, add_smul, Finset.sum_smul, Finset.sum_smul]
  have hsum :
      (∑ i : Fin m, γ i • rogueKeys i) =
        (∑ i : Fin m, (γ i * α i) • gen) + (∑ i : Fin m, (γ i * β i) • P₀) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hRogue i, smul_add, smul_smul, smul_smul]
  rw [hsum]
  abel

/-- Explicit zero-rewinding AGM discrete-log extractor for `MuSig2` KeyAgg BIP-340 forgeries. -/
def musig2AgmExtract (A_agg B_agg sgnP u v sgnR c s : ZMod n) : ZMod n :=
  (s - sgnR * u - c * sgnP * A_agg) * (c * sgnP * B_agg + sgnR * v)⁻¹

/-- **Tight Zero-Rewinding `MuSig2` KeyAgg AGM Extraction (`Secp256k1`):**
Given honest key `P₀ = x • gen`, aggregate public key `P_agg = A_agg • gen + B_agg • P₀`,
nonzero commitment `R = u • gen + v • P₀` with `pointX R = some r`, and a valid BIP-340 signature
`Bip340Verify (evenYRep P_agg) r s c`:
whenever the algebraic denominator `c * evenYSign P_agg * B_agg + evenYSign R * v ≠ 0`,
`musig2AgmExtract` recovers the exact secret key `x` in a **single algebraic division** with
**zero rewinding**. -/
theorem secp256k1_musig2_keyagg_extract
    {x A_agg B_agg u v c s : ZMod n}
    {P_agg R : Subgroup}
    (hP_agg : P_agg = A_agg • gen + B_agg • (x • gen))
    (hR : R = u • gen + v • (x • gen))
    (hR_ne : R ≠ 0) {r : ZMod p} (hXR : pointX R = some r)
    (hVer : Bip340Verify (evenYRep P_agg) r s c)
    (hden : c * evenYSign P_agg * B_agg + evenYSign R * v ≠ 0) :
    musig2AgmExtract A_agg B_agg (evenYSign P_agg) u v (evenYSign R) c s = x := by
  have hEvenR : hasEvenY (evenYRep R) = true := evenYRep_hasEvenY hR_ne
  have hXEvenR : pointX (evenYRep R) = some r := by rw [pointX_evenYRep, hXR]
  have hEq : s • gen - c • evenYRep P_agg = evenYRep R :=
    bip340Verify_eq_commit hVer hEvenR hXEvenR
  have hP_lin : evenYRep P_agg = (evenYSign P_agg * (A_agg + B_agg * x)) • gen := by
    rw [evenYRep_eq_sign_smul, hP_agg, smul_smul, ← add_smul, smul_smul]
  have hR_lin : evenYRep R = (evenYSign R * (u + v * x)) • gen := by
    rw [evenYRep_eq_sign_smul, hR, smul_smul, ← add_smul, smul_smul]
  have hLHS :
      s • gen - c • evenYRep P_agg =
        (s - c * (evenYSign P_agg * (A_agg + B_agg * x))) • gen := by
    rw [hP_lin, smul_smul, ← sub_smul]
  have hscalar :
      s - c * (evenYSign P_agg * (A_agg + B_agg * x)) = evenYSign R * (u + v * x) :=
    smul_gen_bijective.injective (hLHS.symm.trans (hEq.trans hR_lin))
  have hlin :
      (c * evenYSign P_agg * B_agg + evenYSign R * v) * x =
        s - evenYSign R * u - c * evenYSign P_agg * A_agg := by
    linear_combination -hscalar
  unfold musig2AgmExtract
  calc (s - evenYSign R * u - c * evenYSign P_agg * A_agg) *
          (c * evenYSign P_agg * B_agg + evenYSign R * v)⁻¹
      = ((c * evenYSign P_agg * B_agg + evenYSign R * v) * x) *
          (c * evenYSign P_agg * B_agg + evenYSign R * v)⁻¹ := by rw [hlin]
    _ = x * ((c * evenYSign P_agg * B_agg + evenYSign R * v) *
          (c * evenYSign P_agg * B_agg + evenYSign R * v)⁻¹) := by ring
    _ = x * 1 := by rw [mul_inv_cancel₀ hden]
    _ = x := mul_one x

/-- **Adaptive `MuSig2` (`BIP-327`) Key-Aggregation Algebraic Adversary (`m` Rogue Co-Signers,
`qAgg` Adaptive `KeyAgg` Queries, `qH` Adaptive BIP-340 Hash Queries):**
Attacking honest target key `P₀ = x • gen` (placed at slot `0` alongside `m` adversarial
co-signers, i.e., `m + 1` total signers):
1. On each adaptive `KeyAgg` query `k : Fin qAgg`, before seeing `P₀`'s fresh random coefficient
   `a₀s k : ZMod n`, the adversary causally commits to `m` algebraic rogue public keys
   `P_i = α_i • gen + β_i • P₀` and their co-signer weights `a_i` (covering both full hashed
   weights AND BIP-327's `SecondKey` optimization `bip327Coeffs_cons_eq`).
2. After observing all `a₀s : Fin qAgg → ZMod n`, on each adaptive BIP-340 hash query `j : Fin qH`,
   the adversary causally commits to which aggregated key `queryAggIdx` is hashed and to an
   algebraic nonce commitment `R_j = u_j • gen + v_j • P₀` before seeing `cs j`.
3. Finally outputs a forgery hash-query index `chooseHashIdx` and response scalar `respond`. -/
structure MuSig2KeyAggAlgAdversary (m qAgg qH : ℕ) where
  rogueKey : Subgroup → Fin qAgg → (Fin qAgg → ZMod n) → (Fin m → Subgroup)
  rogueAlpha : Subgroup → Fin qAgg → (Fin qAgg → ZMod n) → (Fin m → ZMod n)
  rogueBeta : Subgroup → Fin qAgg → (Fin qAgg → ZMod n) → (Fin m → ZMod n)
  rogueCoeff : Subgroup → Fin qAgg → (Fin qAgg → ZMod n) → (Fin m → ZMod n)
  /-- Phase-1 causality: `KeyAgg` query `k` depends only on `P₀` and strictly earlier `a₀s l` (`l < k`). -/
  causalAgg : ∀ (P₀ : Subgroup) (k : Fin qAgg) (a₁ a₂ : Fin qAgg → ZMod n),
    (∀ l : Fin qAgg, l.val < k.val → a₁ l = a₂ l) →
    rogueKey P₀ k a₁ = rogueKey P₀ k a₂ ∧
    rogueAlpha P₀ k a₁ = rogueAlpha P₀ k a₂ ∧
    rogueBeta P₀ k a₁ = rogueBeta P₀ k a₂ ∧
    rogueCoeff P₀ k a₁ = rogueCoeff P₀ k a₂
  /-- Algebraic validity of every rogue public key relative to `{gen, P₀}`. -/
  isAlgRogue : ∀ (P₀ : Subgroup) (k : Fin qAgg) (a₀s : Fin qAgg → ZMod n) (i : Fin m),
    rogueKey P₀ k a₀s i = rogueAlpha P₀ k a₀s i • gen + rogueBeta P₀ k a₀s i • P₀
  /-- Which `KeyAgg` session is bound into BIP-340 challenge hash query `j`. -/
  queryAggIdx : Subgroup → (Fin qAgg → ZMod n) → Fin qH → (Fin qH → ZMod n) → Option (Fin qAgg)
  /-- Algebraic nonce commitment `R_j` submitted on BIP-340 challenge hash query `j`. -/
  commit : Subgroup → (Fin qAgg → ZMod n) → Fin qH → (Fin qH → ZMod n) → Subgroup
  commitU : Subgroup → (Fin qAgg → ZMod n) → Fin qH → (Fin qH → ZMod n) → ZMod n
  commitV : Subgroup → (Fin qAgg → ZMod n) → Fin qH → (Fin qH → ZMod n) → ZMod n
  /-- Phase-2 causality: hash query `j` depends only on `(P₀, a₀s)` and strictly earlier `cs i` (`i < j`). -/
  causalHash : ∀ (P₀ : Subgroup) (a₀s : Fin qAgg → ZMod n) (j : Fin qH)
      (cs₁ cs₂ : Fin qH → ZMod n),
    (∀ i : Fin qH, i.val < j.val → cs₁ i = cs₂ i) →
    queryAggIdx P₀ a₀s j cs₁ = queryAggIdx P₀ a₀s j cs₂ ∧
    commit P₀ a₀s j cs₁ = commit P₀ a₀s j cs₂ ∧
    commitU P₀ a₀s j cs₁ = commitU P₀ a₀s j cs₂ ∧
    commitV P₀ a₀s j cs₁ = commitV P₀ a₀s j cs₂
  /-- Algebraic validity of every nonce commitment relative to `{gen, P₀}`. -/
  isAlgCommit : ∀ (P₀ : Subgroup) (a₀s : Fin qAgg → ZMod n) (j : Fin qH) (cs : Fin qH → ZMod n),
    AlgRep P₀ (commit P₀ a₀s j cs) (commitU P₀ a₀s j cs) (commitV P₀ a₀s j cs)
  /-- Chosen forgery hash-query index (or `none` to abort). -/
  chooseHashIdx : Subgroup → (Fin qAgg → ZMod n) → (Fin qH → ZMod n) → Option (Fin qH)
  /-- Final BIP-340 forgery response scalar `s*`. -/
  respond : Subgroup → (Fin qAgg → ZMod n) → (Fin qH → ZMod n) → ZMod n

namespace MuSig2KeyAggAlgAdversary

/-- The aggregate public key produced on `KeyAgg` query `k`:
`P_agg = keyAggPoint (Fin.cons P₀ rogueKeys) (Fin.cons (a₀s k) rogueCoeffs)`. -/
def aggKey {m qAgg qH : ℕ} (A : MuSig2KeyAggAlgAdversary m qAgg qH)
    (P₀ : Subgroup) (k : Fin qAgg) (a₀s : Fin qAgg → ZMod n) : Subgroup :=
  keyAggPoint (Fin.cons P₀ (A.rogueKey P₀ k a₀s)) (Fin.cons (a₀s k) (A.rogueCoeff P₀ k a₀s))

/-- Effective `gen`-coefficient `A_agg = ∑ i, a_i * α_i` of `aggKey P₀ k a₀s`. -/
def aggAlpha {m qAgg qH : ℕ} (A : MuSig2KeyAggAlgAdversary m qAgg qH)
    (P₀ : Subgroup) (k : Fin qAgg) (a₀s : Fin qAgg → ZMod n) : ZMod n :=
  ∑ i : Fin m, A.rogueCoeff P₀ k a₀s i * A.rogueAlpha P₀ k a₀s i

/-- Sum of rogue keys' weighted `P₀`-coefficients `∑ i, a_i * β_i` (committed before `a₀s k`). -/
def rogueBetaSum {m qAgg qH : ℕ} (A : MuSig2KeyAggAlgAdversary m qAgg qH)
    (P₀ : Subgroup) (k : Fin qAgg) (a₀s : Fin qAgg → ZMod n) : ZMod n :=
  ∑ i : Fin m, A.rogueCoeff P₀ k a₀s i * A.rogueBeta P₀ k a₀s i

/-- Effective `P₀`-coefficient `B_agg = a₀s k + ∑ i, a_i * β_i` of `aggKey P₀ k a₀s`. -/
def aggBeta {m qAgg qH : ℕ} (A : MuSig2KeyAggAlgAdversary m qAgg qH)
    (P₀ : Subgroup) (k : Fin qAgg) (a₀s : Fin qAgg → ZMod n) : ZMod n :=
  a₀s k + A.rogueBetaSum P₀ k a₀s

/-- Algebraic representation of `aggKey` relative to `{gen, P₀}`:
`aggKey P₀ k a₀s = aggAlpha P₀ k a₀s • gen + aggBeta P₀ k a₀s • P₀`. -/
theorem aggKey_algRep {m qAgg qH : ℕ} (A : MuSig2KeyAggAlgAdversary m qAgg qH)
    (P₀ : Subgroup) (k : Fin qAgg) (a₀s : Fin qAgg → ZMod n) :
    AlgRep P₀ (A.aggKey P₀ k a₀s) (A.aggAlpha P₀ k a₀s) (A.aggBeta P₀ k a₀s) := by
  unfold AlgRep aggKey keyAggPoint aggAlpha aggBeta rogueBetaSum
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [add_smul, Finset.sum_smul, Finset.sum_smul]
  have hsum :
      (∑ i : Fin m, A.rogueCoeff P₀ k a₀s i • A.rogueKey P₀ k a₀s i) =
        (∑ i : Fin m, (A.rogueCoeff P₀ k a₀s i * A.rogueAlpha P₀ k a₀s i) • gen) +
        (∑ i : Fin m, (A.rogueCoeff P₀ k a₀s i * A.rogueBeta P₀ k a₀s i) • P₀) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [A.isAlgRogue P₀ k a₀s i, smul_add, smul_smul, smul_smul]
  rw [hsum]
  abel

/-- Event that `A` produces a valid BIP-340 forgery under one of its aggregated `MuSig2` keys
`evenYRep (A.aggKey (x • gen) k a₀s)`. -/
def forgesAt {m qAgg qH : ℕ} (A : MuSig2KeyAggAlgAdversary m qAgg qH)
    (x : ZMod n) (a₀s : Fin qAgg → ZMod n) (cs : Fin qH → ZMod n) : Prop :=
  let P₀ := x • gen
  ∃ (j : Fin qH) (k : Fin qAgg) (r : ZMod p),
    A.chooseHashIdx P₀ a₀s cs = some j ∧
    A.queryAggIdx P₀ a₀s j cs = some k ∧
    A.commit P₀ a₀s j cs ≠ 0 ∧
    pointX (A.commit P₀ a₀s j cs) = some r ∧
    Bip340Verify (evenYRep (A.aggKey P₀ k a₀s)) r (A.respond P₀ a₀s cs) (cs j)

/-- **Zero-Rewinding `MuSig2` KeyAgg AGM Extractor:**
Uses ONLY the public challenge `P₀ = x • gen` (never `x`), `a₀s`, and `cs`. -/
def extract {m qAgg qH : ℕ} (A : MuSig2KeyAggAlgAdversary m qAgg qH)
    (P₀ : Subgroup) (a₀s : Fin qAgg → ZMod n) (cs : Fin qH → ZMod n) : ZMod n :=
  match A.chooseHashIdx P₀ a₀s cs with
  | none => 0
  | some j =>
    match A.queryAggIdx P₀ a₀s j cs with
    | none => 0
    | some k =>
      let P_agg := A.aggKey P₀ k a₀s
      let R := A.commit P₀ a₀s j cs
      musig2AgmExtract
        (A.aggAlpha P₀ k a₀s) (A.aggBeta P₀ k a₀s) (evenYSign P_agg)
        (A.commitU P₀ a₀s j cs) (A.commitV P₀ a₀s j cs) (evenYSign R)
        (cs j) (A.respond P₀ a₀s cs)

/-- Oracle transcripts `(a₀s, cs)` on which `A` forges for a fixed secret key `x`. -/
noncomputable def forgeSetAt {m qAgg qH : ℕ} (A : MuSig2KeyAggAlgAdversary m qAgg qH)
    (x : ZMod n) : Finset ((Fin qAgg → ZMod n) × (Fin qH → ZMod n)) :=
  open Classical in
  Finset.univ.filter fun ac => A.forgesAt x ac.1 ac.2

/-- Oracle transcripts `(a₀s, cs)` on which `A.extract` recovers `x` for a fixed secret key `x`. -/
noncomputable def extractSetAt {m qAgg qH : ℕ} (A : MuSig2KeyAggAlgAdversary m qAgg qH)
    (x : ZMod n) : Finset ((Fin qAgg → ZMod n) × (Fin qH → ZMod n)) :=
  open Classical in
  Finset.univ.filter fun ac => A.extract (x • gen) ac.1 ac.2 = x

/-- Oracle transcripts `(a₀s, cs)` on which `A` forges without extraction for a fixed `x`. -/
noncomputable def badSetAt {m qAgg qH : ℕ} (A : MuSig2KeyAggAlgAdversary m qAgg qH)
    (x : ZMod n) : Finset ((Fin qAgg → ZMod n) × (Fin qH → ZMod n)) :=
  open Classical in
  Finset.univ.filter fun ac => A.forgesAt x ac.1 ac.2 ∧ A.extract (x • gen) ac.1 ac.2 ≠ x

/-- Full sample-space forging triples `(x ≠ 0, a₀s, cs)`. -/
noncomputable def forgeSpaceSet {m qAgg qH : ℕ} (A : MuSig2KeyAggAlgAdversary m qAgg qH) :
    Finset ({x : ZMod n // x ≠ 0} × ((Fin qAgg → ZMod n) × (Fin qH → ZMod n))) :=
  open Classical in
  Finset.univ.filter fun xac => A.forgesAt xac.1.1 xac.2.1 xac.2.2

/-- Full sample-space extracting triples `(x ≠ 0, a₀s, cs)`. -/
noncomputable def extractSpaceSet {m qAgg qH : ℕ} (A : MuSig2KeyAggAlgAdversary m qAgg qH) :
    Finset ({x : ZMod n // x ≠ 0} × ((Fin qAgg → ZMod n) × (Fin qH → ZMod n))) :=
  open Classical in
  Finset.univ.filter fun xac => A.extract (xac.1.1 • gen) xac.2.1 xac.2.2 = xac.1.1

end MuSig2KeyAggAlgAdversary

/-- Exact cardinality of the `MuSig2` KeyAgg full sample space
`{x ≠ 0} × ((ZMod n) ^ qAgg × (ZMod n) ^ qH)`. -/
theorem card_musig2KeyAggSpace (qAgg qH : ℕ) :
    Fintype.card ({x : ZMod n // x ≠ 0} × ((Fin qAgg → ZMod n) × (Fin qH → ZMod n))) =
      (n - 1) * n ^ qAgg * n ^ qH := by
  rw [Fintype.card_prod, Fintype.card_prod, card_nonzero_zmod_n_of, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, Fintype.card_fun, ZMod.card, Fintype.card_fin, mul_assoc]

/-- **Per-Key Exact Counting Bound for `MuSig2` (`BIP-327`) KeyAgg in the AGM:**
For EVERY secret key `x : ZMod n` and EVERY adaptive adversary `A : MuSig2KeyAggAlgAdversary m qAgg qH`:
1. `n * (A.badSetAt x).card ≤ (qAgg + qH) * (n ^ qAgg * n ^ qH)`, and
2. `n * (A.forgeSetAt x).card ≤ n * (A.extractSetAt x).card + (qAgg + qH) * (n ^ qAgg * n ^ qH)`. -/
theorem secp256k1_musig2_keyagg_counting_at {m qAgg qH : ℕ}
    (A : MuSig2KeyAggAlgAdversary m qAgg qH) (x : ZMod n) :
    n * (A.badSetAt x).card ≤ (qAgg + qH) * (n ^ qAgg * n ^ qH) ∧
    n * (A.forgeSetAt x).card ≤
      n * (A.extractSetAt x).card + (qAgg + qH) * (n ^ qAgg * n ^ qH) := by
  classical
  set P₀ : Subgroup := x • gen
  -- Part A: Key-cancellation event `∃ k, aggBeta P₀ k a₀s = 0`
  let aggHit : Fin qAgg → Finset (Fin qAgg → ZMod n) := fun k =>
    Finset.univ.filter fun a₀s => a₀s k = -(A.rogueBetaSum P₀ k a₀s)
  let badAggA : Finset (Fin qAgg → ZMod n) :=
    Finset.univ.filter fun a₀s => ∃ k : Fin qAgg, A.aggBeta P₀ k a₀s = 0
  have hbadAggA_sub : badAggA ⊆ (Finset.univ : Finset (Fin qAgg)).biUnion aggHit := by
    intro a₀s ha
    simp only [badAggA, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rcases ha with ⟨k, hk⟩
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, ?_⟩
    simp only [aggHit, Finset.mem_filter, Finset.mem_univ, true_and]
    exact add_eq_zero_iff_eq_neg.mp hk
  have haggHit_le : ∀ k : Fin qAgg, n * (aggHit k).card ≤ n ^ qAgg := fun k =>
    card_causal_hit_le k (fun a₀s => -(A.rogueBetaSum P₀ k a₀s)) fun a₁ a₂ hlt => by
      have hc := A.causalAgg P₀ k a₁ a₂ hlt
      unfold MuSig2KeyAggAlgAdversary.rogueBetaSum
      rw [hc.2.2.1, hc.2.2.2]
  have hbadAggA_le : n * badAggA.card ≤ qAgg * n ^ qAgg := by
    calc n * badAggA.card
        ≤ n * ((Finset.univ : Finset (Fin qAgg)).biUnion aggHit).card :=
          Nat.mul_le_mul_left n (Finset.card_le_card hbadAggA_sub)
      _ ≤ n * ∑ k : Fin qAgg, (aggHit k).card :=
          Nat.mul_le_mul_left n Finset.card_biUnion_le
      _ = ∑ k : Fin qAgg, n * (aggHit k).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _k : Fin qAgg, n ^ qAgg := Finset.sum_le_sum fun k _ => haggHit_le k
      _ = qAgg * n ^ qAgg := by simp
  let badAggPair : Finset ((Fin qAgg → ZMod n) × (Fin qH → ZMod n)) :=
    Finset.univ.filter fun ac => ∃ k : Fin qAgg, A.aggBeta P₀ k ac.1 = 0
  have hbadAggPair_card : badAggPair.card = badAggA.card * n ^ qH := by
    have hprod : badAggPair = badAggA ×ˢ (Finset.univ : Finset (Fin qH → ZMod n)) := by
      ext ac
      simp only [badAggPair, badAggA, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product, and_true]
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hbadAggPair_le : n * badAggPair.card ≤ qAgg * (n ^ qAgg * n ^ qH) := by
    calc n * badAggPair.card
        = (n * badAggA.card) * n ^ qH := by rw [hbadAggPair_card]; ring
      _ ≤ (qAgg * n ^ qAgg) * n ^ qH := Nat.mul_le_mul_right _ hbadAggA_le
      _ = qAgg * (n ^ qAgg * n ^ qH) := by ring
  -- Part B: Non-cancelled key (`∀ k, aggBeta P₀ k a₀s ≠ 0`) but extraction fails at some hash query `j`
  let badHashPair : Finset ((Fin qAgg → ZMod n) × (Fin qH → ZMod n)) :=
    Finset.univ.filter fun ac =>
      (∀ k : Fin qAgg, A.aggBeta P₀ k ac.1 ≠ 0) ∧
      A.forgesAt x ac.1 ac.2 ∧ A.extract P₀ ac.1 ac.2 ≠ x
  have hbadHash_slice : ∀ a₀s : Fin qAgg → ZMod n,
      n * (Finset.univ.filter fun cs : Fin qH → ZMod n =>
        (∀ k : Fin qAgg, A.aggBeta P₀ k a₀s ≠ 0) ∧
        A.forgesAt x a₀s cs ∧ A.extract P₀ a₀s cs ≠ x).card ≤ qH * n ^ qH := by
    intro a₀s
    let target : Fin qH → (Fin qH → ZMod n) → ZMod n := fun j cs =>
      match A.queryAggIdx P₀ a₀s j cs with
      | none => 0
      | some k =>
        -(evenYSign (A.commit P₀ a₀s j cs) * A.commitV P₀ a₀s j cs) *
          (evenYSign (A.aggKey P₀ k a₀s) * A.aggBeta P₀ k a₀s)⁻¹
    let hashHit : Fin qH → Finset (Fin qH → ZMod n) := fun j =>
      Finset.univ.filter fun cs => cs j = target j cs
    have hsub_h :
        (Finset.univ.filter fun cs : Fin qH → ZMod n =>
          (∀ k : Fin qAgg, A.aggBeta P₀ k a₀s ≠ 0) ∧
          A.forgesAt x a₀s cs ∧ A.extract P₀ a₀s cs ≠ x) ⊆
          (Finset.univ : Finset (Fin qH)).biUnion hashHit := by
      intro cs hcs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcs
      rcases hcs with ⟨hnoCancel, ⟨j, k, r, hj_idx, hk_idx, hR_ne, hXR, hVer⟩, hExt_ne⟩
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
      simp only [hashHit, Finset.mem_filter, Finset.mem_univ, true_and]
      have hden0 :
          cs j * evenYSign (A.aggKey P₀ k a₀s) * A.aggBeta P₀ k a₀s +
            evenYSign (A.commit P₀ a₀s j cs) * A.commitV P₀ a₀s j cs = 0 := by
        by_contra hden
        apply hExt_ne
        unfold MuSig2KeyAggAlgAdversary.extract
        rw [hj_idx]
        dsimp only
        rw [hk_idx]
        dsimp only
        exact secp256k1_musig2_keyagg_extract (A.aggKey_algRep P₀ k a₀s)
          (A.isAlgCommit P₀ a₀s j cs) hR_ne hXR hVer hden
      have hmul_ne : evenYSign (A.aggKey P₀ k a₀s) * A.aggBeta P₀ k a₀s ≠ 0 :=
        mul_ne_zero (evenYSign_ne_zero _) (hnoCancel k)
      have hlin :
          cs j * (evenYSign (A.aggKey P₀ k a₀s) * A.aggBeta P₀ k a₀s) =
            -(evenYSign (A.commit P₀ a₀s j cs) * A.commitV P₀ a₀s j cs) := by
        linear_combination hden0
      dsimp only [target]
      rw [hk_idx]
      calc cs j
          = cs j * ((evenYSign (A.aggKey P₀ k a₀s) * A.aggBeta P₀ k a₀s) *
              (evenYSign (A.aggKey P₀ k a₀s) * A.aggBeta P₀ k a₀s)⁻¹) := by
            rw [mul_inv_cancel₀ hmul_ne, mul_one]
        _ = (cs j * (evenYSign (A.aggKey P₀ k a₀s) * A.aggBeta P₀ k a₀s)) *
              (evenYSign (A.aggKey P₀ k a₀s) * A.aggBeta P₀ k a₀s)⁻¹ := by ring
        _ = -(evenYSign (A.commit P₀ a₀s j cs) * A.commitV P₀ a₀s j cs) *
              (evenYSign (A.aggKey P₀ k a₀s) * A.aggBeta P₀ k a₀s)⁻¹ := by rw [hlin]
    have hhit_h : ∀ j : Fin qH, n * (hashHit j).card ≤ n ^ qH := fun j =>
      card_causal_hit_le j (target j) fun cs₁ cs₂ hlt => by
        have hc := A.causalHash P₀ a₀s j cs₁ cs₂ hlt
        dsimp only [target]
        rw [hc.1, hc.2.1, hc.2.2.2]
    calc n * (Finset.univ.filter fun cs : Fin qH → ZMod n =>
            (∀ k : Fin qAgg, A.aggBeta P₀ k a₀s ≠ 0) ∧
            A.forgesAt x a₀s cs ∧ A.extract P₀ a₀s cs ≠ x).card
        ≤ n * ((Finset.univ : Finset (Fin qH)).biUnion hashHit).card :=
          Nat.mul_le_mul_left n (Finset.card_le_card hsub_h)
      _ ≤ n * ∑ j : Fin qH, (hashHit j).card :=
          Nat.mul_le_mul_left n Finset.card_biUnion_le
      _ = ∑ j : Fin qH, n * (hashHit j).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _j : Fin qH, n ^ qH := Finset.sum_le_sum fun j _ => hhit_h j
      _ = qH * n ^ qH := by simp
  have hbadHashPair_le : n * badHashPair.card ≤ qH * (n ^ qAgg * n ^ qH) := by
    have hsum_h :
        badHashPair.card =
          ∑ a₀s : Fin qAgg → ZMod n,
            (Finset.univ.filter fun cs : Fin qH → ZMod n =>
              (∀ k : Fin qAgg, A.aggBeta P₀ k a₀s ≠ 0) ∧
              A.forgesAt x a₀s cs ∧ A.extract P₀ a₀s cs ≠ x).card :=
      card_filter_prod_eq_sum _
    rw [hsum_h, Finset.mul_sum]
    calc ∑ a₀s : Fin qAgg → ZMod n,
            n * (Finset.univ.filter fun cs : Fin qH → ZMod n =>
              (∀ k : Fin qAgg, A.aggBeta P₀ k a₀s ≠ 0) ∧
              A.forgesAt x a₀s cs ∧ A.extract P₀ a₀s cs ≠ x).card
        ≤ ∑ _a₀s : Fin qAgg → ZMod n, qH * n ^ qH :=
          Finset.sum_le_sum fun a₀s _ => hbadHash_slice a₀s
      _ = n ^ qAgg * (qH * n ^ qH) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
            smul_eq_mul]
      _ = qH * (n ^ qAgg * n ^ qH) := by ring
  -- Combine Part A + Part B
  have hbad_sub : A.badSetAt x ⊆ badAggPair ∪ badHashPair := by
    intro ac hac
    unfold MuSig2KeyAggAlgAdversary.badSetAt at hac
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hac
    simp only [Finset.mem_union, badAggPair, badHashPair, Finset.mem_filter, Finset.mem_univ,
      true_and]
    by_cases hcan : ∃ k : Fin qAgg, A.aggBeta P₀ k ac.1 = 0
    · left; exact hcan
    · right
      push Not at hcan
      exact ⟨hcan, hac.1, hac.2⟩
  have hbad_le : n * (A.badSetAt x).card ≤ (qAgg + qH) * (n ^ qAgg * n ^ qH) := by
    have h1 : (A.badSetAt x).card ≤ badAggPair.card + badHashPair.card :=
      (Finset.card_le_card hbad_sub).trans (Finset.card_union_le _ _)
    calc n * (A.badSetAt x).card
        ≤ n * (badAggPair.card + badHashPair.card) := Nat.mul_le_mul_left n h1
      _ = n * badAggPair.card + n * badHashPair.card := Nat.mul_add _ _ _
      _ ≤ qAgg * (n ^ qAgg * n ^ qH) + qH * (n ^ qAgg * n ^ qH) :=
          Nat.add_le_add hbadAggPair_le hbadHashPair_le
      _ = (qAgg + qH) * (n ^ qAgg * n ^ qH) := by ring
  have hforge_sub : A.forgeSetAt x ⊆ A.extractSetAt x ∪ A.badSetAt x := by
    intro ac hac
    unfold MuSig2KeyAggAlgAdversary.forgeSetAt at hac
    unfold MuSig2KeyAggAlgAdversary.extractSetAt MuSig2KeyAggAlgAdversary.badSetAt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hac
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hExt : A.extract P₀ ac.1 ac.2 = x
    · left; exact hExt
    · right; exact ⟨hac, hExt⟩
  have hforge_le :
      n * (A.forgeSetAt x).card ≤
        n * (A.extractSetAt x).card + (qAgg + qH) * (n ^ qAgg * n ^ qH) := by
    have h1 : (A.forgeSetAt x).card ≤ (A.extractSetAt x).card + (A.badSetAt x).card :=
      (Finset.card_le_card hforge_sub).trans (Finset.card_union_le _ _)
    calc n * (A.forgeSetAt x).card
        ≤ n * ((A.extractSetAt x).card + (A.badSetAt x).card) := Nat.mul_le_mul_left n h1
      _ = n * (A.extractSetAt x).card + n * (A.badSetAt x).card := Nat.mul_add _ _ _
      _ ≤ n * (A.extractSetAt x).card + (qAgg + qH) * (n ^ qAgg * n ^ qH) :=
          Nat.add_le_add_left hbad_le _
  exact ⟨hbad_le, hforge_le⟩

/-- **Tight Full-Space `MuSig2` (`BIP-327`) KeyAgg AGM Security Reduction (`Secp256k1`):**
Over all valid nonzero honest secret keys `x ≠ 0` and oracle transcripts `(a₀s, cs)`
(`totalSpace = (n - 1) * n ^ qAgg * n ^ qH`):
1. Exact multiplication-only `ℕ` bound:
   `n * forgeSpaceSet.card ≤ n * extractSpaceSet.card + (qAgg + qH) * totalSpace`.
2. Tight `ℚ` probability bound (zero rewinding, zero `√q` forking loss):
   $$\Pr[\text{MuSig2 KeyAgg forge}] \le \Pr[\text{extract } x] + \frac{q_{\text{agg}} + q_H}{n}.$$ -/
theorem secp256k1_musig2_keyagg_agm_bound {m qAgg qH : ℕ}
    (A : MuSig2KeyAggAlgAdversary m qAgg qH) :
    let totalSpace : ℕ := (n - 1) * n ^ qAgg * n ^ qH
    n * A.forgeSpaceSet.card ≤ n * A.extractSpaceSet.card + (qAgg + qH) * totalSpace ∧
    (A.forgeSpaceSet.card : ℚ) / (totalSpace : ℚ) ≤
      (A.extractSpaceSet.card : ℚ) / (totalSpace : ℚ) + ((qAgg + qH : ℕ) : ℚ) / (n : ℚ) := by
  classical
  intro totalSpace
  have hforge_sum :
      A.forgeSpaceSet.card = ∑ x : {x : ZMod n // x ≠ 0}, (A.forgeSetAt x.1).card := by
    unfold MuSig2KeyAggAlgAdversary.forgeSpaceSet MuSig2KeyAggAlgAdversary.forgeSetAt
    exact card_filter_prod_eq_sum _
  have hextract_sum :
      A.extractSpaceSet.card = ∑ x : {x : ZMod n // x ≠ 0}, (A.extractSetAt x.1).card := by
    unfold MuSig2KeyAggAlgAdversary.extractSpaceSet MuSig2KeyAggAlgAdversary.extractSetAt
    exact card_filter_prod_eq_sum _
  have hnat :
      n * A.forgeSpaceSet.card ≤ n * A.extractSpaceSet.card + (qAgg + qH) * totalSpace := by
    rw [hforge_sum, hextract_sum, Finset.mul_sum, Finset.mul_sum]
    calc ∑ x : {x : ZMod n // x ≠ 0}, n * (A.forgeSetAt x.1).card
        ≤ ∑ x : {x : ZMod n // x ≠ 0},
            (n * (A.extractSetAt x.1).card + (qAgg + qH) * (n ^ qAgg * n ^ qH)) :=
          Finset.sum_le_sum fun x _ => (secp256k1_musig2_keyagg_counting_at A x.1).2
      _ = (∑ x : {x : ZMod n // x ≠ 0}, n * (A.extractSetAt x.1).card) +
            ∑ _x : {x : ZMod n // x ≠ 0}, (qAgg + qH) * (n ^ qAgg * n ^ qH) :=
          Finset.sum_add_distrib
      _ = (∑ x : {x : ZMod n // x ≠ 0}, n * (A.extractSetAt x.1).card) +
            (n - 1) * ((qAgg + qH) * (n ^ qAgg * n ^ qH)) := by
          rw [Finset.sum_const, Finset.card_univ, card_nonzero_zmod_n_of, smul_eq_mul]
      _ = (∑ x : {x : ZMod n // x ≠ 0}, n * (A.extractSetAt x.1).card) +
            (qAgg + qH) * totalSpace := by
          dsimp only [totalSpace]; ring
  refine ⟨hnat, ?_⟩
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr n_prime.pos
  have hgt := two_lt_n
  have hts_pos_nat : 0 < totalSpace := by
    dsimp only [totalSpace]
    exact Nat.mul_pos
      (Nat.mul_pos (by omega) (Nat.pow_pos n_prime.pos))
      (Nat.pow_pos n_prime.pos)
  have hts_pos : (0 : ℚ) < (totalSpace : ℚ) := Nat.cast_pos.mpr hts_pos_nat
  have hcnt :
      (n : ℚ) * (A.forgeSpaceSet.card : ℚ) ≤
        (n : ℚ) * (A.extractSpaceSet.card : ℚ) + ((qAgg + qH : ℕ) : ℚ) * (totalSpace : ℚ) := by
    exact_mod_cast hnat
  exact rat_div_le_of_mul_le hn_pos hts_pos hcnt

/-! ### 3d. BIP-327 `SecondKey` Case B (Honest Key Has Coefficient `1`) & Sharpness Contrast -/

/-- **BIP-327 `SecondKey` Case-B Key-Cancellation Immunity (`P₀` Assigned Coefficient `1`):**
Even when the honest target key `P₀` IS the BIP-327 `SecondKey` (so `P₀` receives coefficient `1`
rather than a hashed scalar), as long as the `m` adversarial co-signers `P_i = α_i • gen + β_i • P₀`
receive fresh uniform hashed coefficients `a_adv : Fin m → ZMod n`, the resulting `P₀`-coefficient
`B_agg = 1 + ∑ i, a_adv i * β i` vanishes on at most a `1 / n` fraction of all `n ^ m` hash outputs! -/
theorem bip327_secondKey_honest_bad_coeff_bound {m : ℕ} (β : Fin m → ZMod n) :
    n * (open Classical in
      (Finset.univ.filter fun a_adv : Fin m → ZMod n =>
        (1 : ZMod n) + ∑ i : Fin m, a_adv i * β i = 0).card) ≤ n ^ m ∧
    ((open Classical in
      (Finset.univ.filter fun a_adv : Fin m → ZMod n =>
        (1 : ZMod n) + ∑ i : Fin m, a_adv i * β i = 0).card : ℚ) / (n ^ m : ℚ)) ≤
      1 / (n : ℚ) := by
  classical
  set hit : Finset (Fin m → ZMod n) :=
    Finset.univ.filter fun a_adv : Fin m → ZMod n =>
      (1 : ZMod n) + ∑ i : Fin m, a_adv i * β i = 0
  have hnat : n * hit.card ≤ n ^ m := by
    by_cases hall : ∀ i : Fin m, β i = 0
    · have hemp : hit = ∅ := by
        ext a_adv
        simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        have hsum0 : ∑ i : Fin m, a_adv i * β i = 0 := by
          refine Finset.sum_eq_zero fun i _ => by rw [hall i, mul_zero]
        rw [hsum0, add_zero]
        exact one_ne_zero
      rw [hemp, Finset.card_empty, mul_zero]
      exact Nat.zero_le _
    · push Not at hall
      rcases hall with ⟨i₀, hi₀⟩
      let drop : (Fin m → ZMod n) → ({i : Fin m // i ≠ i₀} → ZMod n) := fun a i => a i.1
      have hinj : Set.InjOn drop (hit : Set (Fin m → ZMod n)) := by
        intro a₁ h₁ a₂ h₂ hdrop
        simp only [Finset.mem_coe, hit, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        have hne_eq : ∀ i : Fin m, i ≠ i₀ → a₁ i = a₂ i := fun i hi =>
          congrFun hdrop ⟨i, hi⟩
        have hsum_er :
            ∑ i ∈ Finset.univ.erase i₀, a₁ i * β i =
              ∑ i ∈ Finset.univ.erase i₀, a₂ i * β i :=
          Finset.sum_congr rfl fun i hi => by
            rw [hne_eq i (Finset.ne_of_mem_erase hi)]
        have hsplit₁ :
            ∑ i : Fin m, a₁ i * β i =
              a₁ i₀ * β i₀ + ∑ i ∈ Finset.univ.erase i₀, a₁ i * β i :=
          (Finset.add_sum_erase Finset.univ (fun i => a₁ i * β i) (Finset.mem_univ i₀)).symm
        have hsplit₂ :
            ∑ i : Fin m, a₂ i * β i =
              a₂ i₀ * β i₀ + ∑ i ∈ Finset.univ.erase i₀, a₂ i * β i :=
          (Finset.add_sum_erase Finset.univ (fun i => a₂ i * β i) (Finset.mem_univ i₀)).symm
        rw [hsplit₁] at h₁
        rw [hsplit₂, ← hsum_er] at h₂
        have hmul_eq : (a₁ i₀ - a₂ i₀) * β i₀ = 0 := by linear_combination h₁ - h₂
        have ha_eq : a₁ i₀ = a₂ i₀ :=
          sub_eq_zero.mp ((mul_eq_zero.mp hmul_eq).resolve_right hi₀)
        funext i
        by_cases hi : i = i₀
        · subst hi; exact ha_eq
        · exact hne_eq i hi
      have hle_drop : hit.card ≤ Fintype.card ({i : Fin m // i ≠ i₀} → ZMod n) := by
        calc hit.card
            = (hit.image drop).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.univ : Finset ({i : Fin m // i ≠ i₀} → ZMod n)).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = Fintype.card ({i : Fin m // i ≠ i₀} → ZMod n) := Finset.card_univ
      have hsub_card : Fintype.card {i : Fin m // i ≠ i₀} = m - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      have hpi_card : Fintype.card ({i : Fin m // i ≠ i₀} → ZMod n) = n ^ (m - 1) := by
        rw [Fintype.card_fun, ZMod.card, hsub_card]
      have hm_pos : 1 ≤ m := by have := i₀.isLt; omega
      calc n * hit.card
          ≤ n * n ^ (m - 1) := Nat.mul_le_mul_left n (hle_drop.trans_eq hpi_card)
        _ = n ^ (m - 1 + 1) := by rw [pow_succ, mul_comm]
        _ = n ^ m := by rw [Nat.sub_add_cancel hm_pos]
  refine ⟨hnat, ?_⟩
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr n_prime.pos
  have hpow_pos : (0 : ℚ) < (n : ℚ) ^ m := pow_pos hn_pos m
  have hcnt : (n : ℚ) * (hit.card : ℚ) ≤ (n : ℚ) * 0 + (1 : ℚ) * (n : ℚ) ^ m := by
    have hnat' : n * hit.card ≤ 1 * n ^ m := by simpa only [one_mul] using hnat
    have hq : (n : ℚ) * (hit.card : ℚ) ≤ (1 : ℚ) * (n : ℚ) ^ m := by exact_mod_cast hnat'
    simpa only [mul_zero, zero_add] using hq
  have hdiv := rat_div_le_of_mul_le hn_pos hpow_pos hcnt
  simpa only [zero_div, zero_add, Nat.cast_pow] using hdiv

/-- **Two-Party BIP-327 `SecondKey` Both-Orderings Immunity:**
For a 2-of-2 `MuSig2` session with honest key `P₀` and rogue key `P₁ = α₁ • gen + β₁ • P₀`
(`P₁ ≠ P₀`), regardless of key ordering under BIP-327's `SecondKey` optimization:
1. If `P₀` is first (`![P₀, P₁]`), `bip327Coeffs = ![a₀, 1]` and `B_agg = a₀ + β₁` vanishes for at
   most `1` value of `a₀` out of `n`.
2. If `P₀` is second (`![P₁, P₀]`), `bip327Coeffs = ![a₁, 1]` and `B_agg = 1 + a₁ * β₁` vanishes for
   at most `1` value of `a₁` out of `n`. -/
theorem bip327_secondKey_pair_both_orderings {P₀ P₁ : Subgroup} (hne : P₁ ≠ P₀)
    (α₁ β₁ : ZMod n) (hP₁ : P₁ = α₁ • gen + β₁ • P₀) :
    (∀ a₀ a₁ : ZMod n,
      keyAggPoint ![P₀, P₁] (bip327Coeffs ![P₀, P₁] ![a₀, a₁]) =
        α₁ • gen + (a₀ + β₁) • P₀) ∧
    (Finset.univ.filter fun a₀ : ZMod n => a₀ + β₁ = 0).card ≤ 1 ∧
    (∀ a₁ a₀ : ZMod n,
      keyAggPoint ![P₁, P₀] (bip327Coeffs ![P₁, P₀] ![a₁, a₀]) =
        (a₁ * α₁) • gen + (1 + a₁ * β₁) • P₀) ∧
    (Finset.univ.filter fun a₁ : ZMod n => (1 : ZMod n) + a₁ * β₁ = 0).card ≤ 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a₀ a₁
    rw [(bip327Coeffs_pair_distinct hne.symm a₀ a₁).2]
    unfold keyAggPoint
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_smul]
    rw [hP₁, add_smul]
    abel
  · have hfilt : (Finset.univ.filter fun a₀ : ZMod n => a₀ + β₁ = 0) = {-β₁} := by
      ext a₀
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact add_eq_zero_iff_eq_neg
    rw [hfilt, Finset.card_singleton]
  · intro a₁ a₀
    rw [(bip327Coeffs_pair_distinct hne a₁ a₀).2]
    unfold keyAggPoint
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_smul]
    rw [hP₁, smul_add, smul_smul, smul_smul, add_smul, one_smul]
    abel
  · by_cases hβ : β₁ = 0
    · have hemp : (Finset.univ.filter fun a₁ : ZMod n => (1 : ZMod n) + a₁ * β₁ = 0) = ∅ := by
        ext a₁
        simp [hβ]
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le 1
    · have hsub : (Finset.univ.filter fun a₁ : ZMod n => (1 : ZMod n) + a₁ * β₁ = 0) ⊆ {-β₁⁻¹} := by
        intro a₁ ha₁
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁
        simp only [Finset.mem_singleton]
        have hmul : a₁ * β₁ = -1 := by linear_combination ha₁
        calc a₁ = a₁ * (β₁ * β₁⁻¹) := by rw [mul_inv_cancel₀ hβ, mul_one]
          _ = (a₁ * β₁) * β₁⁻¹ := by ring
          _ = -1 * β₁⁻¹ := by rw [hmul]
          _ = -β₁⁻¹ := by ring
      exact (Finset.card_le_card hsub).trans (by simp)

/-- **Sharpness Contrast (Naive Multi-Sig vs. `MuSig2` / `BIP-327`):**
Directly juxtaposes:
1. Naive additive multi-signature key aggregation (`a₀ = a₁ = 1`), where rogue key `P₂ = x₂ • gen - P₁`
   cancels ANY honest victim `P₁` deterministically and forges a valid BIP-340 signature for every
   `x₂ ≠ 0, k ≠ 0, c`, against
2. `MuSig2` (`BIP-327`) randomized key aggregation, where ANY adaptive algebraic adversary making
   `qAgg` `KeyAgg` queries and `qH` hash queries satisfies `Pr[forge] ≤ Pr[extract x] + (qAgg + qH) / n`. -/
theorem naive_vs_musig2_rogue_key_contrast :
    (∀ (P₁ : Subgroup) (x₂ k c : ZMod n), x₂ ≠ 0 → k ≠ 0 →
      let P₂ := x₂ • gen - P₁
      let R := evenYRep (k • gen)
      let s := evenYSign (k • gen) * k + c * (evenYSign (x₂ • gen) * x₂)
      naiveKeyAgg P₁ P₂ = x₂ • gen ∧
      ∃ r : ZMod p, pointX R = some r ∧
        Bip340Verify (evenYRep (naiveKeyAgg P₁ P₂)) r s c) ∧
    (∀ (m qAgg qH : ℕ) (A : MuSig2KeyAggAlgAdversary m qAgg qH),
      let totalSpace : ℕ := (n - 1) * n ^ qAgg * n ^ qH
      (A.forgeSpaceSet.card : ℚ) / (totalSpace : ℚ) ≤
        (A.extractSpaceSet.card : ℚ) / (totalSpace : ℚ) + ((qAgg + qH : ℕ) : ℚ) / (n : ℚ)) :=
  ⟨fun P₁ x₂ k c hx₂ hk => secp256k1_naive_multisig_rogue_key_forgery P₁ x₂ k c hx₂ hk,
   fun _ _ _ A => (secp256k1_musig2_keyagg_agm_bound A).2⟩

/-! ## 4. Concrete `Secp256k1.n` Multi-Party Taproot Bounds -/

/-- Concrete two-budget slack bound: for any `q₁, q₂ ≤ 2 ^ 127`,
`((q₁ + q₂ : ℕ) : ℚ) / n < 2⁻¹²⁷` (and hence strictly `< 2⁻¹²⁶`). -/
theorem secp256k1_sum_slack_lt_inv_pow127 {q₁ q₂ : ℕ}
    (hq₁ : q₁ ≤ 2 ^ 127) (hq₂ : q₂ ≤ 2 ^ 127) :
    ((q₁ + q₂ : ℕ) : ℚ) / (n : ℚ) < 1 / (2 ^ 127 : ℚ) := by
  have hsum : q₁ + q₂ ≤ 2 ^ 128 := by omega
  exact secp256k1_slack_lt_inv_pow127 hsum

/-- Concrete two-budget slack bound at `2⁻¹²⁶`: for any `q₁, q₂ ≤ 2 ^ 127`,
`(q₁ : ℚ) / n + (q₂ : ℚ) / n < 2⁻¹²⁶`. -/
theorem secp256k1_sum_slack_lt_inv_pow126 {q₁ q₂ : ℕ}
    (hq₁ : q₁ ≤ 2 ^ 127) (hq₂ : q₂ ≤ 2 ^ 127) :
    (q₁ : ℚ) / (n : ℚ) + (q₂ : ℚ) / (n : ℚ) < 1 / (2 ^ 126 : ℚ) := by
  have h127 := secp256k1_sum_slack_lt_inv_pow127 hq₁ hq₂
  have hsplit : (q₁ : ℚ) / (n : ℚ) + (q₂ : ℚ) / (n : ℚ) = ((q₁ + q₂ : ℕ) : ℚ) / (n : ℚ) := by
    rw [Nat.cast_add, add_div]
  have hpow : (1 : ℚ) / (2 ^ 127 : ℚ) < 1 / (2 ^ 126 : ℚ) := by norm_num
  linarith

/-- **Concrete `Secp256k1.n` Multi-Party Taproot Security Instantiation:**
Instantiates all four main results on Bitcoin's exact 256-bit group order `Secp256k1.n > 2 ^ 255`:
1. **Unified Standalone Composed BIP-340 ZK-AGM Reduction** (`qH, qS ≤ 2¹²⁷`):
   `realForgeProb < standaloneExtractProb + 2⁻¹²⁶`.
2. **BIP-340 Signing-Simulation RO-Programming Collision Bound** (`qS, qH ≤ 2⁶⁴`):
   `collisionProb < 2⁻¹²⁶`.
3. **`MuSig2` (`BIP-327`) KeyAgg AGM Reduction** (`qAgg, qH ≤ 2¹²⁷`, any `m` rogue co-signers):
   `musig2ForgeProb < musig2ExtractProb + 2⁻¹²⁶`.
4. **Naive Multi-Signature Rogue-Key Cancellation Witness** (sharpness): deterministic forgery
   for every honest public key `P₁`, every attacker secret `x₂ ≠ 0`, every nonce `k ≠ 0`, and
   every BIP-340 challenge `c`. -/
theorem secp256k1_multisig_concrete_bounds :
    (∀ (qS qH : ℕ) (_hqS : qS ≤ 2 ^ 127) (_hqH : qH ≤ 2 ^ 127)
        (A : Bip340EufCmaAlgAdversary qS qH),
      let realSpace : ℕ := (n - 1) * (n * ((n - 1) / 2)) ^ qS * n ^ qH
      let simSpace : ℕ := (n - 1) * (n ^ 2) ^ qS * n ^ qH
      (A.totalForgeCount : ℚ) / (realSpace : ℚ) <
        ((bip340StandaloneExtractSet A).card : ℚ) / (simSpace : ℚ) + 1 / (2 ^ 126 : ℚ)) ∧
    (∀ (qS qH : ℕ) (_hqS : qS ≤ 2 ^ 64) (_hqH : qH ≤ 2 ^ 64)
        (P : Subgroup) (rs : Fin qH → ZMod p),
      ((simCollisionVecSet P qS rs).card : ℚ) / (((n ^ 2) ^ qS : ℕ) : ℚ) <
        1 / (2 ^ 126 : ℚ)) ∧
    (∀ (m qAgg qH : ℕ) (_hqAgg : qAgg ≤ 2 ^ 127) (_hqH : qH ≤ 2 ^ 127)
        (A : MuSig2KeyAggAlgAdversary m qAgg qH),
      let totalSpace : ℕ := (n - 1) * n ^ qAgg * n ^ qH
      (A.forgeSpaceSet.card : ℚ) / (totalSpace : ℚ) <
        (A.extractSpaceSet.card : ℚ) / (totalSpace : ℚ) + 1 / (2 ^ 126 : ℚ)) ∧
    (∀ (P₁ : Subgroup) (x₂ k c : ZMod n), x₂ ≠ 0 → k ≠ 0 →
      let P₂ := x₂ • gen - P₁
      let R := evenYRep (k • gen)
      let s := evenYSign (k • gen) * k + c * (evenYSign (x₂ • gen) * x₂)
      naiveKeyAgg P₁ P₂ = x₂ • gen ∧
      ∃ r : ZMod p, pointX R = some r ∧
        Bip340Verify (evenYRep (naiveKeyAgg P₁ P₂)) r s c) := by
  refine ⟨?_, ?_, ?_, fun P₁ x₂ k c hx₂ hk =>
    secp256k1_naive_multisig_rogue_key_forgery P₁ x₂ k c hx₂ hk⟩
  · intro qS qH hqS hqH A realSpace simSpace
    have h1 := (secp256k1_bip340_composed_zk_agm_reduction A).2
    have h2 := secp256k1_sum_slack_lt_inv_pow126 hqH hqS
    linarith
  · intro qS qH hqS hqH P rs
    exact lt_of_le_of_lt (bip340_sim_programming_collision_bound P qS rs).2
      (secp256k1_collision_slack_lt_inv_pow126 hqS hqH)
  · intro m qAgg qH hqAgg hqH A totalSpace
    have h1 := (secp256k1_musig2_keyagg_agm_bound A).2
    have h2 := secp256k1_sum_slack_lt_inv_pow126 hqAgg hqH
    have hsplit : ((qAgg + qH : ℕ) : ℚ) / (n : ℚ) =
        (qAgg : ℚ) / (n : ℚ) + (qH : ℚ) / (n : ℚ) := by
      rw [Nat.cast_add, add_div]
    linarith

end RhoFloor.MultiSigTaproot
