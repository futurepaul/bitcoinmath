module

public import RhoFloor.AlgebraicGroupModel
public import RhoFloor.HasseProof
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.LinearCombination

/-!
# Top Edge (Bitcoin Protocol Layer): Exact BIP-340 x-Only Even-`Y` Taproot EUF-CMA (`qS > 0`) & FPS20 Uncommitted ECDSA in the AGM

This module closes the remaining Top-Edge protocol-layer gaps above `RhoFloor.AlgebraicGroupModel`,
formalizing Bitcoin's **exact** BIP-340 Taproot Schnorr specification (x-only public keys and
commitments with even-`Y` parity normalization, `liftX` uniqueness, and multi-signature
upfront-`qS`-transcript / adaptive-`qH`-hash EUF-CMA in the AGM) together with a
**Fuchsbauer–Plouviez–Seurin (PKC 2020)-style** tight AGM + ideal-conversion UF-KOA (`qS = 0`)
reduction for **uncommitted Bitcoin Legacy/SegWit ECDSA** (where a single digest
`z = SHA256d(sighash)` is committed *before* `q` nonce-point queries `R_j`):

1. **Exact BIP-340 x-Only Even-`Y` Taproot Primitives & Completeness:**
   * No 2-torsion on `Secp256k1.Subgroup`: every nonzero point `(x, y)` has `y ≠ 0`
     (`secp256k1_y_ne_zero`).
   * Exact BIP-340 parity predicate `hasEvenY`, affine `X`-coordinate extractor `pointX`,
     even-`Y` representative `evenYRep`, parity sign `evenYSign ∈ {1, -1}`, negation parity flip
     `hasEvenY_neg_of_ne_zero`, and **`liftX_unique`** (any two points with equal `pointX` and
     `hasEvenY = true` are equal — eliminating sign ambiguity completely).
   * Exact BIP-340 verification predicate `Bip340Verify`, honest completeness
     `bip340_completeness`, and zero-knowledge signature simulation `bip340_sim_sig_valid`
     (together with exact 2-to-1 transcript distribution equivalence `bip340_sim_two_to_one`).

2. **Multi-Signature Upfront-`qS` / Adaptive-`qH` BIP-340 EUF-CMA AGM Reduction (`qS ≥ 0`, `qH ≥ 0`):**
   * `Bip340EufCmaAlgAdversary qS qH`: algebraic adversary supplied upfront with `qS` static
     BIP-340 signing transcripts `(R_i, s_i, c_i)` and making `qH` causal adaptive algebraic hash
     queries over the expanded basis `{gen, P, R_0, …, R_{qS - 1}}`.
   * Single-run zero-rewinding private-key extraction (`secp256k1_agm_bip340_euf_cma_extract`)
     combining `AlgebraicGroupModel.algRepVec_collapse_to_algRep`, `liftX_unique`, and
     `evenYSign` recovery.
   * Tight finite-counting and probability bounds (`secp256k1_agm_bip340_euf_cma_counting_at`,
     `secp256k1_agm_bip340_euf_cma_advantage_bound`,
     `secp256k1_agm_bip340_euf_cma_total_advantage_bound`):
     $$\Pr[\text{forge}] \le \Pr[\text{extract } x] + \frac{q_H}{n},$$
     complemented by standalone ZK signing-simulation bounds (`bip340_sim_abort_bound`:
     $\le q_S / n$ for `R_i = 0`, `bip340_sim_sum_eq`: exact $2^{q_S}$-to-$1$ distribution
     equivalence, and `bip340_sim_programming_collision_bound`: $\le 2 q_S q_H / n$ against any
     static `qH`-tuple of `X`-coordinates `rs`).

3. **FPS20-Style Uncommitted Bitcoin ECDSA UF-KOA (`qS = 0`) in the AGM + Ideal Conversion Model:**
   * `IdealConvEcdsaAlgAdversary q`: key-only (`qS = 0`) adaptive `q`-query algebraic adversary
     that commits to a single `z = msgHash Q ≠ 0` **first** (before querying an i.i.d. uniform
     idealized conversion oracle `rs : Fin q → ZMod n` on algebraic nonce points
     `R_j = a_j • gen + b_j • Q`), capturing Bitcoin's uncommitted `z`-before-`R` flow.
   * Two-sign zero-rewinding extraction (`secp256k1_fps20_ecdsa_extract`) and the **FPS20 unique
     bad-conversion miracle** (`secp256k1_fps20_ecdsa_bad_r_unique`): across **both** `+R` and
     `-R` verification fibers, extraction failure forces `a ≠ 0` and the **exact same** single
     bad conversion output `r = b * z * a⁻¹`.
   * Exact finite-counting and probability bounds (`secp256k1_fps20_ecdsa_counting_at`,
     `secp256k1_fps20_ecdsa_advantage_bound`):
     $$\Pr[\text{forge}] \le \Pr[\text{extract } x] + \frac{q}{n},$$
     plus sharpness witness `ecdsa_zero_hash_trivial_forgery` demonstrating why `z ≠ 0` is
     strictly necessary.
-/

@[expose] public section

namespace RhoFloor.ProtocolBIP340

open RhoFloor.Secp256k1
open RhoFloor.AlgebraicGroupModel
open RhoFloor.HasseProof

/-! ## Private Arithmetic & Causality-Counting Helpers -/

private theorem two_ne_zero_zmod_n : (2 : ZMod n) ≠ 0 := by
  intro h
  have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp h
  have hle : n ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hgt : 2 < n := by decide
  omega

private theorem p_mod_two : p % 2 = 1 := by decide
private theorem two_lt_n : 2 < n := by decide

private theorem affCurve_negY (x y : ZMod p) : affCurve.negY x y = -y := by
  rw [WeierstrassCurve.Affine.negY]
  change -y - (0 : ZMod p) * x - (0 : ZMod p) = -y
  ring

private theorem zmod_p_val_neg_add {y : ZMod p} (hy : y ≠ 0) :
    (-y).val + y.val = p := by
  have hy_lt : y.val < p := ZMod.val_lt y
  have hny_lt : (-y).val < p := ZMod.val_lt (-y)
  have hy_pos : 0 < y.val := by
    by_contra h0
    have hv : y.val = 0 := by omega
    apply hy
    rw [← ZMod.natCast_zmod_val y, hv, Nat.cast_zero]
  have hny_pos : 0 < (-y).val := by
    by_contra h0
    have hv : (-y).val = 0 := by omega
    apply neg_ne_zero.mpr hy
    rw [← ZMod.natCast_zmod_val (-y), hv, Nat.cast_zero]
  have hcast : (((-y).val + y.val : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, neg_add_cancel]
  have hdvd : p ∣ (-y).val + y.val := (ZMod.natCast_eq_zero_iff _ p).mp hcast
  rcases hdvd with ⟨k, hk⟩
  have hk_eq : k = 1 := by
    have hk_ne0 : k ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hk
      omega
    have hk_lt2 : k < 2 := by
      by_contra hge
      have h2 : 2 ≤ k := by omega
      have hmul : 2 * p ≤ p * k := by
        calc 2 * p = p * 2 := mul_comm 2 p
          _ ≤ p * k := Nat.mul_le_mul_left p h2
      omega
    omega
  rw [hk, hk_eq, mul_one]

/-- Reusable causality-drop counting lemma: if `target : (Fin q → ZMod n) → ZMod n` depends only
on coordinates strictly preceding `j : Fin q`, then the event `v j = target v` holds on at most
`n ^ (q - 1)` vectors (written multiplication-only as `n * card ≤ n ^ q`). -/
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

private theorem card_ne_zero_general {α : Type*} [Zero α] [Fintype α] [DecidableEq α] :
    Fintype.card {x : α // x ≠ 0} = Fintype.card α - 1 := by
  have h0 : Fintype.card {x : α // x = 0} = 1 := Fintype.card_unique
  rw [Fintype.card_subtype_compl, h0]

private theorem card_nonzero_zmod_n_of {inst : Fintype {x : ZMod n // x ≠ 0}} :
    @Fintype.card {x : ZMod n // x ≠ 0} inst = n - 1 := by
  have h : inst = @Subtype.fintype (ZMod n) (fun x => x ≠ 0) _ _ := Subsingleton.elim _ _
  rw [h]
  simpa only [ZMod.card] using card_ne_zero_general (α := ZMod n)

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

private theorem rat_div_le_of_mul_le_zero {a b c e : ℚ}
    (ha : 0 < a) (hb : 0 < b)
    (h : a * c ≤ e * b) :
    c / b ≤ e / a := by
  have h' : a * c ≤ a * 0 + e * b := by simpa only [mul_zero, zero_add] using h
  simpa only [zero_div, zero_add] using rat_div_le_of_mul_le ha hb h'

private theorem card_filter_eq_of_equiv {α β : Type*} [Fintype α] [Fintype β]
    (P : β → Prop) [DecidablePred P] (e : α ≃ {b : β // P b}) :
    (Finset.univ.filter P).card = Fintype.card α := by
  rw [← Fintype.card_subtype, Fintype.card_congr e.symm]

private theorem card_filter_coord_mem_le {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (i : Fin m) (S : Finset α) :
    (Finset.univ.filter fun v : Fin m → α => v i ∈ S).card ≤
      S.card * (Fintype.card α) ^ (m - 1) := by
  classical
  let hit : Finset (Fin m → α) := Finset.univ.filter fun v => v i ∈ S
  let split : (Fin m → α) → α × ({k : Fin m // k ≠ i} → α) :=
    fun v => (v i, fun k => v k.1)
  have hinj : Set.InjOn split (hit : Set (Fin m → α)) := by
    intro v₁ _ v₂ _ hsp
    have hi_eq : v₁ i = v₂ i := congrArg Prod.fst hsp
    have hrest : ∀ k : Fin m, k ≠ i → v₁ k = v₂ k := fun k hki =>
      congrFun (congrArg Prod.snd hsp) ⟨k, hki⟩
    funext k
    by_cases hki : k = i
    · subst hki; exact hi_eq
    · exact hrest k hki
  have hmaps : hit.image split ⊆
      S ×ˢ (Finset.univ : Finset ({k : Fin m // k ≠ i} → α)) := by
    rw [Finset.image_subset_iff]
    intro v hv
    simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact Finset.mem_product.mpr ⟨hv, Finset.mem_univ _⟩
  have hsub_card : Fintype.card {k : Fin m // k ≠ i} = m - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  calc hit.card
      = (hit.image split).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (S ×ˢ (Finset.univ : Finset ({k : Fin m // k ≠ i} → α))).card :=
        Finset.card_le_card hmaps
    _ = S.card * Fintype.card ({k : Fin m // k ≠ i} → α) := by
        rw [Finset.card_product, Finset.card_univ]
    _ = S.card * (Fintype.card α) ^ (m - 1) := by
        rw [Fintype.card_fun, hsub_card]

private theorem card_filter_exists_coord_mem_le {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (S : Finset α) :
    Fintype.card α * (open Classical in
      (Finset.univ.filter fun v : Fin m → α => ∃ i : Fin m, v i ∈ S).card) ≤
      m * S.card * (Fintype.card α) ^ m := by
  classical
  let hitI : Fin m → Finset (Fin m → α) := fun i =>
    Finset.univ.filter fun v => v i ∈ S
  have hsub :
      (Finset.univ.filter fun v : Fin m → α => ∃ i : Fin m, v i ∈ S) ⊆
        (Finset.univ : Finset (Fin m)).biUnion hitI := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨i, hi⟩
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
    simp only [hitI, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hi
  have hhit_card : ∀ i : Fin m,
      Fintype.card α * (hitI i).card ≤ S.card * (Fintype.card α) ^ m := by
    intro i
    have hm_pos : 1 ≤ m := by have := i.isLt; omega
    calc Fintype.card α * (hitI i).card
        ≤ Fintype.card α * (S.card * (Fintype.card α) ^ (m - 1)) :=
          Nat.mul_le_mul_left _ (card_filter_coord_mem_le i S)
      _ = S.card * ((Fintype.card α) ^ (m - 1) * Fintype.card α) := by ring
      _ = S.card * (Fintype.card α) ^ (m - 1 + 1) := by rw [pow_succ]
      _ = S.card * (Fintype.card α) ^ m := by rw [Nat.sub_add_cancel hm_pos]
  calc Fintype.card α *
          (Finset.univ.filter fun v : Fin m → α => ∃ i : Fin m, v i ∈ S).card
      ≤ Fintype.card α * ((Finset.univ : Finset (Fin m)).biUnion hitI).card :=
        Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
    _ ≤ Fintype.card α * ∑ i : Fin m, (hitI i).card :=
        Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ i : Fin m, Fintype.card α * (hitI i).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _i : Fin m, S.card * (Fintype.card α) ^ m :=
        Finset.sum_le_sum fun i _ => hhit_card i
    _ = m * (S.card * (Fintype.card α) ^ m) := by simp
    _ = m * S.card * (Fintype.card α) ^ m := by ring

private theorem card_filter_preimage_le {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (T : Finset β) (B : ℕ)
    {d₁ : DecidablePred fun a : α => f a ∈ T}
    {d₂ : ∀ b : β, DecidablePred fun a : α => f a = b}
    (hfib : ∀ b ∈ T, (@Finset.filter α (fun a : α => f a = b) (d₂ b) Finset.univ).card ≤ B) :
    (@Finset.filter α (fun a : α => f a ∈ T) d₁ Finset.univ).card ≤ T.card * B := by
  classical
  have hsub :
      (@Finset.filter α (fun a : α => f a ∈ T) d₁ Finset.univ) ⊆
        T.biUnion (fun b => @Finset.filter α (fun a : α => f a = b) (d₂ b) Finset.univ) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨f a, ha, rfl⟩
  calc (@Finset.filter α (fun a : α => f a ∈ T) d₁ Finset.univ).card
      ≤ (T.biUnion (fun b => @Finset.filter α (fun a : α => f a = b) (d₂ b) Finset.univ)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ b ∈ T, (@Finset.filter α (fun a : α => f a = b) (d₂ b) Finset.univ).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ T, B := Finset.sum_le_sum fun b hb => hfib b hb
    _ = T.card * B := by simp

private theorem card_filter_exists_fin_le {α : Type*} [Fintype α] {q : ℕ}
    (P : α → Fin q → Prop) (B : ℕ)
    {d₁ : DecidablePred fun a : α => ∃ j : Fin q, P a j}
    {d₂ : ∀ j : Fin q, DecidablePred fun a : α => P a j}
    (hB : ∀ j : Fin q, (@Finset.filter α (fun a : α => P a j) (d₂ j) Finset.univ).card ≤ B) :
    (@Finset.filter α (fun a : α => ∃ j : Fin q, P a j) d₁ Finset.univ).card ≤ q * B := by
  classical
  have hsub :
      (@Finset.filter α (fun a : α => ∃ j : Fin q, P a j) d₁ Finset.univ) ⊆
        (Finset.univ : Finset (Fin q)).biUnion
          (fun j => @Finset.filter α (fun a : α => P a j) (d₂ j) Finset.univ) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rcases ha with ⟨j, hj⟩
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨j, hj⟩
  calc (@Finset.filter α (fun a : α => ∃ j : Fin q, P a j) d₁ Finset.univ).card
      ≤ ((Finset.univ : Finset (Fin q)).biUnion
          (fun j => @Finset.filter α (fun a : α => P a j) (d₂ j) Finset.univ)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j : Fin q, (@Finset.filter α (fun a : α => P a j) (d₂ j) Finset.univ).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin q, B := Finset.sum_le_sum fun j _ => hB j
    _ = q * B := by simp

/-! ## 1. Exact BIP-340 x-Only Even-`Y` Taproot Specification & Completeness -/

/-- **No 2-torsion on `Secp256k1.Subgroup`:** every affine point `P = (x, y)` in Bitcoin's
`secp256k1` subgroup has `y ≠ 0`, because `y = 0` would force `-P = P`, hence `2 • P = 0`,
contradicting the odd prime order `n`. -/
theorem secp256k1_y_ne_zero {P : Subgroup} {x y : ZMod p} {h : affCurve.Nonsingular x y}
    (hP : P.1 = .some x y h) : y ≠ 0 := by
  intro hy0
  have hneg : -P = P := by
    apply Subtype.ext
    change -P.1 = P.1
    rw [hP, WeierstrassCurve.Affine.Point.neg_some]
    have hny : affCurve.negY x y = y := by
      rw [affCurve_negY, hy0, neg_zero]
    simp only [hny]
  have h2P : (2 : ZMod n) • P = 0 := by
    have hadd : P + P = 0 := by
      have h0 := neg_add_cancel P
      rwa [hneg] at h0
    calc (2 : ZMod n) • P = ((1 : ZMod n) + 1) • P := by rw [one_add_one_eq_two]
      _ = (1 : ZMod n) • P + (1 : ZMod n) • P := add_smul 1 1 P
      _ = P + P := by rw [one_smul]
      _ = 0 := hadd
  rcases smul_eq_zero.mp h2P with h2 | hP0
  · exact two_ne_zero_zmod_n h2
  · have hval0 : P.1 = 0 := congrArg Subtype.val hP0
    rw [hP] at hval0
    exact WeierstrassCurve.Affine.Point.some_ne_zero h hval0

/-- BIP-340 even-`Y` parity predicate on `Secp256k1.Subgroup`: returns `true` iff `P` is a nonzero
affine point `(x, y)` whose canonical field representative `y.val ∈ {0, …, p - 1}` is even. -/
def hasEvenY (P : Subgroup) : Bool :=
  match P.1 with
  | .zero => false
  | .some _ y _ => decide (y.val % 2 = 0)

/-- BIP-340 `X`-coordinate extractor on `Secp256k1.Subgroup`: returns `none` at infinity and
`some x` for an affine point `(x, y)`. -/
def pointX (P : Subgroup) : Option (ZMod p) :=
  match P.1 with
  | .zero => none
  | .some x _ _ => some x

/-- BIP-340 canonical even-`Y` point representative: returns `P` if `hasEvenY P`, else `-P`. -/
def evenYRep (P : Subgroup) : Subgroup :=
  if hasEvenY P then P else -P

/-- BIP-340 parity sign `∈ {1, -1} ⊆ ZMod n`: `1` if `hasEvenY P`, else `-1`. -/
def evenYSign (P : Subgroup) : ZMod n :=
  if hasEvenY P then 1 else -1

@[simp]
theorem hasEvenY_zero : hasEvenY (0 : Subgroup) = false := rfl

@[simp]
theorem pointX_zero : pointX (0 : Subgroup) = none := rfl

theorem ne_zero_of_hasEvenY {P : Subgroup} (hE : hasEvenY P = true) : P ≠ 0 := by
  intro h0
  subst h0
  simp at hE

theorem ne_zero_of_pointX_eq_some {P : Subgroup} {r : ZMod p} (hX : pointX P = some r) :
    P ≠ 0 := by
  intro h0
  subst h0
  simp at hX

theorem exists_pointX_of_ne_zero {P : Subgroup} (hP : P ≠ 0) :
    ∃ r : ZMod p, pointX P = some r := by
  unfold pointX
  cases hval : P.1 with
  | zero =>
    exfalso
    exact hP (Subtype.ext hval)
  | some x y h =>
    exact ⟨x, rfl⟩

/-- Negating a point on `secp256k1` preserves `pointX`. -/
theorem pointX_neg (P : Subgroup) : pointX (-P) = pointX P := by
  unfold pointX
  change
    (match -P.1 with
      | .zero => (none : Option (ZMod p))
      | .some x _ _ => some x) =
    (match P.1 with
      | .zero => (none : Option (ZMod p))
      | .some x _ _ => some x)
  cases hP : P.1 with
  | zero =>
    change
      (match -(0 : affCurve.Point) with
        | .zero => (none : Option (ZMod p))
        | .some x _ _ => some x) = none
    rw [neg_zero]
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.neg_some]

/-- Taking the even-`Y` representative preserves `pointX`. -/
theorem pointX_evenYRep (P : Subgroup) : pointX (evenYRep P) = pointX P := by
  unfold evenYRep
  split_ifs
  · rfl
  · exact pointX_neg P

/-- **BIP-340 Negation Parity Flip:** for every nonzero point `P ∈ Secp256k1.Subgroup`, negating
`P` strictly flips `hasEvenY`, because `y ≠ 0` gives `(-y).val = p - y.val` and `p` is odd. -/
theorem hasEvenY_neg_of_ne_zero {P : Subgroup} (hP : P ≠ 0) :
    hasEvenY (-P) = !hasEvenY P := by
  unfold hasEvenY
  change
    (match -P.1 with
      | .zero => false
      | .some _ y _ => decide (y.val % 2 = 0)) =
    !(match P.1 with
      | .zero => false
      | .some _ y _ => decide (y.val % 2 = 0))
  cases hval : P.1 with
  | zero =>
    exact absurd (Subtype.ext hval) hP
  | some x y h =>
    have hy : y ≠ 0 := secp256k1_y_ne_zero hval
    have hsum : (-y).val + y.val = p := zmod_p_val_neg_add hy
    have hp2 : p % 2 = 1 := p_mod_two
    rw [WeierstrassCurve.Affine.Point.neg_some]
    dsimp only
    rw [affCurve_negY]
    cases hdec : decide (y.val % 2 = 0)
    · have hodd : y.val % 2 ≠ 0 := of_decide_eq_false hdec
      have heven : (-y).val % 2 = 0 := by omega
      simp [heven]
    · have heven : y.val % 2 = 0 := of_decide_eq_true hdec
      have hodd : (-y).val % 2 ≠ 0 := by omega
      simp [hodd]

/-- For every nonzero point `P`, `evenYRep P` has even `Y`. -/
theorem evenYRep_hasEvenY {P : Subgroup} (hP : P ≠ 0) :
    hasEvenY (evenYRep P) = true := by
  unfold evenYRep
  split_ifs with h
  · exact h
  · rw [hasEvenY_neg_of_ne_zero hP]
    cases hE : hasEvenY P
    · rfl
    · exact absurd hE h

/-- For every nonzero point `P`, `evenYRep P` is nonzero. -/
theorem evenYRep_ne_zero {P : Subgroup} (hP : P ≠ 0) :
    evenYRep P ≠ 0 :=
  ne_zero_of_hasEvenY (evenYRep_hasEvenY hP)

/-- Exact scalar-multiplication form of `evenYRep`: `evenYRep P = evenYSign P • P`. -/
theorem evenYRep_eq_sign_smul (P : Subgroup) :
    evenYRep P = evenYSign P • P := by
  unfold evenYRep evenYSign
  split_ifs
  · rw [one_smul]
  · rw [neg_one_smul]

/-- `evenYSign P` is an involution in `(ZMod n)ˣ`: `evenYSign P * evenYSign P = 1`. -/
theorem evenYSign_mul_self (P : Subgroup) :
    evenYSign P * evenYSign P = 1 := by
  unfold evenYSign
  split_ifs <;> ring

/-- **BIP-340 `liftX` Uniqueness on `Secp256k1.Subgroup`:**
Any two nonzero points with the same `X`-coordinate (`pointX P₁ = pointX P₂`) and even `Y`
(`hasEvenY P₁ = true`, `hasEvenY P₂ = true`) are **equal** — completely eliminating `±R` sign
ambiguity in BIP-340 verification and AGM extraction. -/
theorem liftX_unique {P₁ P₂ : Subgroup}
    (hP₁ : P₁ ≠ 0) (hP₂ : P₂ ≠ 0)
    (hX : pointX P₁ = pointX P₂)
    (hE₁ : hasEvenY P₁ = true) (hE₂ : hasEvenY P₂ = true) :
    P₁ = P₂ := by
  cases hval₁ : P₁.1 with
  | zero => exact absurd (Subtype.ext hval₁) hP₁
  | some x₁ y₁ h₁ =>
    cases hval₂ : P₂.1 with
    | zero => exact absurd (Subtype.ext hval₂) hP₂
    | some x₂ y₂ h₂ =>
      have hx : x₁ = x₂ := by
        unfold pointX at hX
        rw [hval₁, hval₂] at hX
        exact Option.some.inj hX
      subst hx
      rcases secp256k1_eq_or_eq_neg_of_x_eq hval₁ hval₂ with heq | hneg
      · exact heq
      · exfalso
        rw [hneg, hasEvenY_neg_of_ne_zero hP₂, hE₂] at hE₁
        simp at hE₁

/-- Cofactor `h = 1` completeness remark (`RhoFloor.HasseProof`): every affine point on the full
curve `y² = x³ + 7 (mod p)` belongs to `Secp256k1.Subgroup`, so `liftX` over `Subgroup` covers
all of `E(𝔽_p)` with zero off-subgroup points. -/
theorem liftX_covers_full_curve (P : affCurve.Point) :
    ∃ Q : Subgroup, Q.1 = P := by
  rcases HasseProof.secp256k1_every_point_in_subgroup P with ⟨x, hx⟩
  exact ⟨x • gen, hx⟩

/-- **Exact BIP-340 Taproot Schnorr Verification Predicate on `Secp256k1.Subgroup`:**
Given an even-`Y` lifted x-only public key `P ≠ 0`, signature `(r, s) ∈ ZMod p × ZMod n`, and
challenge `e ∈ ZMod n`, verification computes `R := s • gen - e • P` and checks `R ≠ 0`,
`hasEvenY R = true`, and `pointX R = some r`. -/
def Bip340Verify (P : Subgroup) (r : ZMod p) (s e : ZMod n) : Prop :=
  P ≠ 0 ∧ hasEvenY P = true ∧
    let R := s • gen - e • P
    R ≠ 0 ∧ hasEvenY R = true ∧ pointX R = some r

/-- Consequence of `liftX_unique`: whenever `Bip340Verify P r s e` holds and `R` is any even-`Y`
point with `pointX R = some r`, the verifier's reconstructed point `s • gen - e • P` equals `R`
with zero sign ambiguity. -/
theorem bip340Verify_eq_commit {P R : Subgroup} {r : ZMod p} {s e : ZMod n}
    (hVer : Bip340Verify P r s e)
    (hEvenR : hasEvenY R = true) (hXR : pointX R = some r) :
    s • gen - e • P = R := by
  rcases hVer with ⟨_, _, hRver_ne, hRver_even, hRver_X⟩
  exact liftX_unique hRver_ne (ne_zero_of_hasEvenY hEvenR) (hRver_X.trans hXR.symm)
    hRver_even hEvenR

/-- **Exact BIP-340 Taproot Completeness:**
For any secret key `x ≠ 0`, nonce `k ≠ 0`, and challenge `e : ZMod n`, normalizing both the public
key `P := evenYRep (x • gen)` (with effective secret `d := evenYSign (x • gen) * x`) and the
nonce point `R := evenYRep (k • gen)` (with effective nonce `k' := evenYSign (k • gen) * k`)
yields `s := k' + e * d` passing `Bip340Verify P r s e` where `pointX R = some r`. -/
theorem bip340_completeness (x k e : ZMod n) (hx : x ≠ 0) (hk : k ≠ 0)
    (r : ZMod p) (hr : pointX (evenYRep (k • gen)) = some r) :
    let P := evenYRep (x • gen)
    let d := evenYSign (x • gen) * x
    let k' := evenYSign (k • gen) * k
    let s := k' + e * d
    Bip340Verify P r s e := by
  intro P d k' s
  have hQ_ne : x • gen ≠ 0 := by
    intro h0
    rcases smul_eq_zero.mp h0 with hx0 | hg0
    · exact hx hx0
    · exact gen_ne_zero hg0
  have hK_ne : k • gen ≠ 0 := by
    intro h0
    rcases smul_eq_zero.mp h0 with hk0 | hg0
    · exact hk hk0
    · exact gen_ne_zero hg0
  have hP_eq : P = d • gen := by
    dsimp only [P, d]
    rw [evenYRep_eq_sign_smul, smul_smul]
  have hR_eq : evenYRep (k • gen) = k' • gen := by
    dsimp only [k']
    rw [evenYRep_eq_sign_smul, smul_smul]
  have hrecon : s • gen - e • P = evenYRep (k • gen) := by
    dsimp only [s]
    rw [hP_eq, hR_eq, add_smul, smul_smul, add_sub_cancel_right]
  refine ⟨evenYRep_ne_zero hQ_ne, evenYRep_hasEvenY hQ_ne, ?_⟩
  dsimp only
  rw [hrecon]
  exact ⟨evenYRep_ne_zero hK_ne, evenYRep_hasEvenY hK_ne, hr⟩

/-- **Exact BIP-340 Zero-Knowledge Signature Simulation Validity:**
For any valid x-only public key `P ≠ 0` (`hasEvenY P = true`) and any `(c, s) : ZMod n × ZMod n`
with `R := s • gen - c • P ≠ 0`, setting `(c', s') := if hasEvenY R then (c, s) else (-c, -s)`
yields `R' := s' • gen - c' • P = evenYRep R`, which is nonzero, has even `Y`, and passes
`Bip340Verify P r' s' c'` for `pointX (evenYRep R) = some r'`. -/
theorem bip340_sim_sig_valid {P : Subgroup} (hP : P ≠ 0) (hEvenP : hasEvenY P = true)
    (c s : ZMod n) (hR : s • gen - c • P ≠ 0)
    (r' : ZMod p) (hr' : pointX (evenYRep (s • gen - c • P)) = some r') :
    let R := s • gen - c • P
    let cs' := if hasEvenY R then (c, s) else (-c, -s)
    let R' := cs'.2 • gen - cs'.1 • P
    R' = evenYRep R ∧ R' ≠ 0 ∧ hasEvenY R' = true ∧ Bip340Verify P r' cs'.2 cs'.1 := by
  intro R cs' R'
  have hR'_eq : R' = evenYRep R := by
    dsimp only [R', cs', evenYRep]
    split_ifs
    · rfl
    · dsimp only [R]
      rw [neg_smul, neg_smul, sub_neg_eq_add, neg_sub]
      abel
  have hR'_ne : R' ≠ 0 := by rw [hR'_eq]; exact evenYRep_ne_zero hR
  have hR'_even : hasEvenY R' = true := by rw [hR'_eq]; exact evenYRep_hasEvenY hR
  have hR'_X : pointX R' = some r' := by rw [hR'_eq]; exact hr'
  exact ⟨hR'_eq, hR'_ne, hR'_even, hP, hEvenP, hR'_ne, hR'_even, hR'_X⟩

/-! ## 2. Full Multi-Signature Adaptive BIP-340 EUF-CMA AGM Reduction (`qS > 0`, `qH > 0`) -/

/-- A BIP-340 signing transcript `(R, s, c)` observed by an EUF-CMA adversary. -/
@[ext]
structure Bip340SigTranscript where
  R : Subgroup
  s : ZMod n
  c : ZMod n

noncomputable instance instFintypeBip340SigTranscript : Fintype Bip340SigTranscript :=
  Fintype.ofEquiv (Subgroup × ZMod n × ZMod n)
    { toFun := fun x => ⟨x.1, x.2.1, x.2.2⟩
      invFun := fun t => (t.R, t.s, t.c)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- Validity of a BIP-340 signing transcript `(R, s, c)` under public key `P`:
`R ≠ 0`, `hasEvenY R = true`, and `R = s • gen - c • P`. -/
def Bip340SigTranscript.Valid (P : Subgroup) (t : Bip340SigTranscript) : Prop :=
  t.R ≠ 0 ∧ hasEvenY t.R = true ∧ t.R = t.s • gen - t.c • P

/-- Exact zero-knowledge BIP-340 transcript simulator mapping randomness `(c, s)` under public
key `P` to an even-`Y` transcript `(evenYRep R, s', c')`. -/
def bip340SimTranscript (P : Subgroup) (cs : ZMod n × ZMod n) : Bip340SigTranscript :=
  let R := cs.2 • gen - cs.1 • P
  if hasEvenY R then ⟨R, cs.2, cs.1⟩ else ⟨-R, -cs.2, -cs.1⟩

/-- Vectorized BIP-340 transcript simulator for `qS` signing queries. -/
def bip340SimVec {qS : ℕ} (P : Subgroup) (v : Fin qS → ZMod n × ZMod n) :
    Fin qS → Bip340SigTranscript :=
  fun i => bip340SimTranscript P (v i)

theorem bip340SimTranscript_valid {P : Subgroup} {cs : ZMod n × ZMod n}
    (hR : cs.2 • gen - cs.1 • P ≠ 0) :
    (bip340SimTranscript P cs).Valid P := by
  unfold bip340SimTranscript Bip340SigTranscript.Valid
  dsimp only
  set R := cs.2 • gen - cs.1 • P
  cases hE : hasEvenY R
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hE' : hasEvenY (-R) = true := by
      rw [hasEvenY_neg_of_ne_zero hR, hE]
      rfl
    refine ⟨neg_ne_zero.mpr hR, hE', ?_⟩
    dsimp only [R]
    rw [neg_smul, neg_smul, sub_neg_eq_add, neg_sub]
    abel
  · simp only [↓reduceIte]
    exact ⟨hR, hE, rfl⟩

/-- Set of all nonzero even-`Y` points in `Secp256k1.Subgroup`. -/
noncomputable def evenYPointSet : Finset Subgroup :=
  Finset.univ.filter fun P : Subgroup => hasEvenY P = true

/-- Exactly `(n - 1) / 2` points in `Secp256k1.Subgroup` have even `Y`. -/
theorem card_evenYPointSet : evenYPointSet.card = (n - 1) / 2 := by
  classical
  set S_odd : Finset Subgroup :=
    Finset.univ.filter fun P : Subgroup => P ≠ 0 ∧ hasEvenY P = false
  have hbij : evenYPointSet.card = S_odd.card := by
    refine Finset.card_nbij (fun P => -P) ?_ ?_ ?_
    · intro P hP
      simp only [Finset.mem_coe, evenYPointSet, Finset.mem_filter, Finset.mem_univ, true_and] at hP
      have hne : P ≠ 0 := ne_zero_of_hasEvenY hP
      simp only [Finset.mem_coe, S_odd, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨neg_ne_zero.mpr hne, by rw [hasEvenY_neg_of_ne_zero hne, hP]; rfl⟩
    · intro P₁ _ P₂ _ hneg
      exact neg_inj.mp hneg
    · intro Q hQ
      simp only [Finset.mem_coe, S_odd, Finset.mem_filter, Finset.mem_univ, true_and] at hQ
      refine ⟨-Q, ?_, neg_neg Q⟩
      simp only [Finset.mem_coe, evenYPointSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hasEvenY_neg_of_ne_zero hQ.1, hQ.2]
      rfl
  have hdisj : Disjoint evenYPointSet S_odd := by
    rw [Finset.disjoint_left]
    intro P hP hQ
    simp only [evenYPointSet, Finset.mem_filter, Finset.mem_univ, true_and] at hP
    simp only [S_odd, Finset.mem_filter, Finset.mem_univ, true_and] at hQ
    rw [hP] at hQ
    exact Bool.noConfusion hQ.2
  have hunion : evenYPointSet ∪ S_odd = Finset.univ.erase (0 : Subgroup) := by
    ext P
    simp only [Finset.mem_union, evenYPointSet, S_odd, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_erase, and_true]
    constructor
    · rintro (hE | ⟨hne, _⟩)
      · exact ne_zero_of_hasEvenY hE
      · exact hne
    · intro hne
      cases hE : hasEvenY P
      · right; exact ⟨hne, rfl⟩
      · left; rfl
  have hsum : evenYPointSet.card + S_odd.card = n - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, card_subgroup]
  omega

/-- Set of all valid BIP-340 signing transcripts `(R, s, c)` under public key `P`. -/
noncomputable def validSigSet (P : Subgroup) : Finset Bip340SigTranscript :=
  open Classical in
  Finset.univ.filter fun t : Bip340SigTranscript => t.Valid P

/-- Set of all valid length-`qS` BIP-340 signing transcript vectors under public key `P`. -/
noncomputable def validSigVecSet (P : Subgroup) (qS : ℕ) :
    Finset (Fin qS → Bip340SigTranscript) :=
  open Classical in
  Finset.univ.filter fun sigT => ∀ i : Fin qS, (sigT i).Valid P

/-- Exact count of valid BIP-340 signing transcripts for any public key `P`:
`((n - 1) / 2) * n`, independent of `P`. -/
theorem card_validSigSet (P : Subgroup) :
    (validSigSet P).card = n * ((n - 1) / 2) := by
  classical
  let e : {R : Subgroup // hasEvenY R = true} × ZMod n ≃
      {t : Bip340SigTranscript // t.Valid P} :=
    { toFun := fun Rc =>
        ⟨⟨Rc.1.1, scalarEquiv.symm (Rc.1.1 + Rc.2 • P), Rc.2⟩, by
          refine ⟨ne_zero_of_hasEvenY Rc.1.2, Rc.1.2, ?_⟩
          have hsc : (scalarEquiv.symm (Rc.1.1 + Rc.2 • P)) • gen = Rc.1.1 + Rc.2 • P :=
            scalarEquiv.apply_symm_apply (Rc.1.1 + Rc.2 • P)
          rw [hsc, add_sub_cancel_right]⟩
      invFun := fun t => (⟨t.1.R, t.2.2.1⟩, t.1.c)
      left_inv := fun _ => rfl
      right_inv := fun t => by
        apply Subtype.ext
        ext
        · rfl
        · have hs_eq : t.1.s • gen = t.1.R + t.1.c • P := eq_add_of_sub_eq t.2.2.2.symm
          change scalarEquiv.symm (t.1.R + t.1.c • P) = t.1.s
          rw [← hs_eq]
          exact scalarEquiv.symm_apply_apply t.1.s
        · rfl }
  unfold validSigSet
  rw [card_filter_eq_of_equiv _ e, Fintype.card_prod, ZMod.card, mul_comm]
  have hsub : Fintype.card {R : Subgroup // hasEvenY R = true} = evenYPointSet.card := by
    rw [← card_filter_eq_of_equiv (fun R : Subgroup => hasEvenY R = true) (Equiv.refl _)]
    rfl
  rw [hsub, card_evenYPointSet]

/-- Exact count of valid length-`qS` BIP-340 signing transcript vectors for any `P`:
`(n * ((n - 1) / 2)) ^ qS`. -/
theorem card_validSigVecSet (P : Subgroup) (qS : ℕ) :
    (validSigVecSet P qS).card = (n * ((n - 1) / 2)) ^ qS := by
  classical
  have heq : validSigVecSet P qS = Fintype.piFinset (fun _ : Fin qS => validSigSet P) := by
    ext sigT
    simp [validSigVecSet, validSigSet, Fintype.mem_piFinset]
  rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    card_validSigSet]

/-- Set of non-aborting simulator randomness pairs `(c, s)` (`s • gen - c • P ≠ 0`). -/
noncomputable def goodSimPairSet (P : Subgroup) : Finset (ZMod n × ZMod n) :=
  open Classical in
  Finset.univ.filter fun cs : ZMod n × ZMod n => cs.2 • gen - cs.1 • P ≠ 0

/-- Set of aborting simulator randomness pairs `(c, s)` (`s • gen - c • P = 0`). -/
noncomputable def simBadPairSet (P : Subgroup) : Finset (ZMod n × ZMod n) :=
  open Classical in
  Finset.univ.filter fun cs : ZMod n × ZMod n => cs.2 • gen - cs.1 • P = 0

/-- Set of non-aborting length-`qS` simulator randomness vectors. -/
noncomputable def goodSimVecSet (P : Subgroup) (qS : ℕ) :
    Finset (Fin qS → ZMod n × ZMod n) :=
  open Classical in
  Finset.univ.filter fun v => ∀ i : Fin qS, (v i).2 • gen - (v i).1 • P ≠ 0

/-- Set of aborting length-`qS` simulator randomness vectors (`∃ i, R_i = 0`). -/
noncomputable def simBadVecSet (P : Subgroup) (qS : ℕ) :
    Finset (Fin qS → ZMod n × ZMod n) :=
  open Classical in
  Finset.univ.filter fun v => ∃ i : Fin qS, (v i).2 • gen - (v i).1 • P = 0

/-- Exact count of simulator pairs `(c, s)` hitting a target point `R₀` (`s • gen - c • P = R₀`):
always **exactly `n`** out of `n²`. -/
theorem card_simPair_hit_point (P R₀ : Subgroup) :
    (open Classical in
      (Finset.univ.filter fun cs : ZMod n × ZMod n => cs.2 • gen - cs.1 • P = R₀).card) = n := by
  classical
  let e : ZMod n ≃ {cs : ZMod n × ZMod n // cs.2 • gen - cs.1 • P = R₀} :=
    { toFun := fun c => ⟨(c, scalarEquiv.symm (R₀ + c • P)), by
        have hsc : (scalarEquiv.symm (R₀ + c • P)) • gen = R₀ + c • P :=
          scalarEquiv.apply_symm_apply (R₀ + c • P)
        rw [hsc, add_sub_cancel_right]⟩
      invFun := fun cs => cs.1.1
      left_inv := fun _ => rfl
      right_inv := fun cs => by
        apply Subtype.ext
        ext
        · rfl
        · have hs_eq : cs.1.2 • gen = R₀ + cs.1.1 • P := eq_add_of_sub_eq cs.2
          change scalarEquiv.symm (R₀ + cs.1.1 • P) = cs.1.2
          rw [← hs_eq]
          exact scalarEquiv.symm_apply_apply cs.1.2 }
  rw [card_filter_eq_of_equiv _ e, ZMod.card]

/-- Exactly `n` pairs `(c, s)` out of `n²` cause a single simulated signature to abort
(`s • gen - c • P = 0`). -/
theorem card_simBadPairSet (P : Subgroup) : (simBadPairSet P).card = n :=
  card_simPair_hit_point P 0

/-- **Exact 2-to-1 Zero-Knowledge Simulation Fiber for BIP-340:**
Conditioned on `R ≠ 0`, `bip340SimTranscript P` maps `goodSimPairSet P` onto `validSigSet P`
with **exact fiber size `2`** on every valid transcript `t` (preimages `(t.c, t.s)` and
`(-t.c, -t.s)`), proving that simulated BIP-340 transcripts are **identically distributed** to
real BIP-340 signatures! -/
theorem bip340_sim_two_to_one (P : Subgroup) {t : Bip340SigTranscript} (ht : t.Valid P) :
    (open Classical in
      (goodSimPairSet P).filter fun cs => bip340SimTranscript P cs = t) =
      {(t.c, t.s), (-t.c, -t.s)} ∧
    (open Classical in
      ((goodSimPairSet P).filter fun cs => bip340SimTranscript P cs = t).card) = 2 := by
  classical
  have hne_pair : (t.c, t.s) ≠ (-t.c, -t.s) := by
    intro heq
    have hc : t.c = -t.c := congrArg Prod.fst heq
    have hs : t.s = -t.s := congrArg Prod.snd heq
    have h2c : (2 : ZMod n) * t.c = 0 := by linear_combination hc
    have h2s : (2 : ZMod n) * t.s = 0 := by linear_combination hs
    have hc0 : t.c = 0 := (mul_eq_zero.mp h2c).resolve_left two_ne_zero_zmod_n
    have hs0 : t.s = 0 := (mul_eq_zero.mp h2s).resolve_left two_ne_zero_zmod_n
    have hR0 : t.R = 0 := by rw [ht.2.2, hc0, hs0, zero_smul, zero_smul, sub_zero]
    exact ht.1 hR0
  have hfilt :
      ((goodSimPairSet P).filter fun cs => bip340SimTranscript P cs = t) =
        {(t.c, t.s), (-t.c, -t.s)} := by
    ext cs
    simp only [Finset.mem_filter, goodSimPairSet, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hRne, hsim⟩
      unfold bip340SimTranscript at hsim
      dsimp only at hsim
      split_ifs at hsim with hE
      · left
        have hc : cs.1 = t.c := congrArg Bip340SigTranscript.c hsim
        have hs : cs.2 = t.s := congrArg Bip340SigTranscript.s hsim
        exact Prod.ext hc hs
      · right
        have hc : -cs.1 = t.c := congrArg Bip340SigTranscript.c hsim
        have hs : -cs.2 = t.s := congrArg Bip340SigTranscript.s hsim
        exact Prod.ext (neg_eq_iff_eq_neg.mp hc) (neg_eq_iff_eq_neg.mp hs)
    · rintro (rfl | rfl)
      · have hReq : t.s • gen - t.c • P = t.R := ht.2.2.symm
        refine ⟨by rw [hReq]; exact ht.1, ?_⟩
        unfold bip340SimTranscript
        dsimp only
        rw [hReq]
        simp only [ht.2.1, ↓reduceIte]
      · have hReq : (-t.s) • gen - (-t.c) • P = -t.R := by
          rw [ht.2.2, neg_smul, neg_smul, sub_neg_eq_add, neg_sub]
          abel
        refine ⟨by rw [hReq]; exact neg_ne_zero.mpr ht.1, ?_⟩
        unfold bip340SimTranscript
        dsimp only
        have hEneg : hasEvenY (-t.R) = false := by
          rw [hasEvenY_neg_of_ne_zero ht.1, ht.2.1]
          rfl
        rw [hReq, hEneg]
        simp [neg_neg]
  exact ⟨hfilt, by rw [hfilt, Finset.card_pair hne_pair]⟩

/-- Exact `2 ^ qS`-to-1 sum identity: averaging ANY quantity `f` over non-aborting simulated
signing randomness vectors `goodSimVecSet P qS` yields the **exact same** average as over all
real valid BIP-340 transcript vectors `validSigVecSet P qS`. -/
theorem bip340_sim_sum_eq {qS : ℕ} (P : Subgroup)
    (f : (Fin qS → Bip340SigTranscript) → ℕ) :
    ∑ v ∈ goodSimVecSet P qS, f (bip340SimVec P v) =
      2 ^ qS * ∑ sigT ∈ validSigVecSet P qS, f sigT := by
  classical
  have hmaps : ∀ v ∈ goodSimVecSet P qS, bip340SimVec P v ∈ validSigVecSet P qS := by
    intro v hv
    simp only [goodSimVecSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [validSigVecSet, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    exact bip340SimTranscript_valid (hv i)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun v => f (bip340SimVec P v))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun sigT hsigT => ?_
  simp only [validSigVecSet, Finset.mem_filter, Finset.mem_univ, true_and] at hsigT
  have hconst :
      ∑ v ∈ (goodSimVecSet P qS).filter (fun v => bip340SimVec P v = sigT),
          f (bip340SimVec P v) =
        ((goodSimVecSet P qS).filter (fun v => bip340SimVec P v = sigT)).card * f sigT := by
    calc ∑ v ∈ (goodSimVecSet P qS).filter (fun v => bip340SimVec P v = sigT),
            f (bip340SimVec P v)
        = ∑ _v ∈ (goodSimVecSet P qS).filter (fun v => bip340SimVec P v = sigT), f sigT :=
          Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]
      _ = ((goodSimVecSet P qS).filter (fun v => bip340SimVec P v = sigT)).card * f sigT := by
          rw [Finset.sum_const, smul_eq_mul]
  rw [hconst]
  congr 1
  have hfib_eq :
      (goodSimVecSet P qS).filter (fun v => bip340SimVec P v = sigT) =
        Fintype.piFinset (fun i : Fin qS =>
          (goodSimPairSet P).filter fun cs => bip340SimTranscript P cs = sigT i) := by
    ext v
    simp only [Finset.mem_filter, goodSimVecSet, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      goodSimPairSet]
    constructor
    · rintro ⟨hv, hsim⟩ i
      exact ⟨hv i, congrFun hsim i⟩
    · intro h
      exact ⟨fun i => (h i).1, funext fun i => (h i).2⟩
  rw [hfib_eq, Fintype.card_piFinset]
  have hcard_i : ∀ i : Fin qS,
      ((goodSimPairSet P).filter fun cs => bip340SimTranscript P cs = sigT i).card = 2 :=
    fun i => (bip340_sim_two_to_one P (hsigT i)).2
  simp [hcard_i]

/-- **BIP-340 Signing-Simulation Abort Bound (`R_i = 0`):**
Across `qS` independent simulated BIP-340 signatures under public key `P`, the probability that
any simulated commitment hits infinity (`R_i = 0`) is at most `qS / n`
(`n * card ≤ qS * (n ^ 2) ^ qS`). -/
theorem bip340_sim_abort_bound (P : Subgroup) (qS : ℕ) :
    n * (simBadVecSet P qS).card ≤ qS * (n ^ 2) ^ qS ∧
    ((simBadVecSet P qS).card : ℚ) / (((n ^ 2) ^ qS : ℕ) : ℚ) ≤ (qS : ℚ) / (n : ℚ) := by
  classical
  have hvec_eq :
      simBadVecSet P qS =
        Finset.univ.filter fun v : Fin qS → ZMod n × ZMod n =>
          ∃ i : Fin qS, v i ∈ simBadPairSet P := by
    ext v
    simp only [simBadVecSet, simBadPairSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have hpair_card : Fintype.card (ZMod n × ZMod n) = n ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, sq]
  have hbound := card_filter_exists_coord_mem_le (m := qS) (simBadPairSet P)
  rw [← hvec_eq, hpair_card, card_simBadPairSet] at hbound
  have hnat : n * (simBadVecSet P qS).card ≤ qS * (n ^ 2) ^ qS := by
    apply Nat.le_of_mul_le_mul_left _ n_prime.pos
    calc n * (n * (simBadVecSet P qS).card)
        = n ^ 2 * (simBadVecSet P qS).card := by ring
      _ ≤ qS * n * (n ^ 2) ^ qS := hbound
      _ = n * (qS * (n ^ 2) ^ qS) := by ring
  refine ⟨hnat, ?_⟩
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr n_prime.pos
  have hpow_pos : (0 : ℚ) < (((n ^ 2) ^ qS : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.pow_pos (Nat.pow_pos n_prime.pos))
  have hq_cnt :
      (n : ℚ) * ((simBadVecSet P qS).card : ℚ) ≤ (qS : ℚ) * (((n ^ 2) ^ qS : ℕ) : ℚ) := by
    exact_mod_cast hnat
  exact rat_div_le_of_mul_le_zero hn_pos hpow_pos hq_cnt

/-- Set of length-`qS` simulator randomness vectors whose simulated commitment `X`-coordinate
collides with at least one of `qH` target `X`-coordinates `rs : Fin qH → ZMod p`. -/
noncomputable def simCollisionVecSet {qH : ℕ} (P : Subgroup) (qS : ℕ) (rs : Fin qH → ZMod p) :
    Finset (Fin qS → ZMod n × ZMod n) :=
  open Classical in
  Finset.univ.filter fun v =>
    ∃ (i : Fin qS) (j : Fin qH), pointX ((v i).2 • gen - (v i).1 • P) = some (rs j)

/-- **BIP-340 Signing-Programming Collision Bound:**
For any public key `P` and any `qH` queried `X`-coordinates `rs : Fin qH → ZMod p`, the probability
that any of `qS` simulated signatures collides with any `rs j` is at most `2 * qS * qH / n`. -/
theorem bip340_sim_programming_collision_bound {qH : ℕ} (P : Subgroup) (qS : ℕ)
    (rs : Fin qH → ZMod p) :
    n * (simCollisionVecSet P qS rs).card ≤ 2 * qS * qH * (n ^ 2) ^ qS ∧
    ((simCollisionVecSet P qS rs).card : ℚ) / (((n ^ 2) ^ qS : ℕ) : ℚ) ≤
      (2 * (qS : ℚ) * (qH : ℚ)) / (n : ℚ) := by
  classical
  have hsingle_r : ∀ r : ZMod p,
      (Finset.univ.filter fun cs : ZMod n × ZMod n =>
        pointX (cs.2 • gen - cs.1 • P) = some r).card ≤ 2 * n := by
    intro r
    set fiberX : Finset Subgroup := Finset.univ.filter fun R : Subgroup => pointX R = some r
    have hfib_le : fiberX.card ≤ 2 := by
      by_cases hemp : fiberX = ∅
      · rw [hemp, Finset.card_empty]; omega
      · obtain ⟨R₀, hR₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hsub : fiberX ⊆ {R₀, -R₀} := by
          intro R hR
          simp only [fiberX, Finset.mem_filter, Finset.mem_univ, true_and] at hR hR₀
          simp only [Finset.mem_insert, Finset.mem_singleton]
          cases hval : R.1 with
          | zero => simp [pointX, hval] at hR
          | some x y h =>
            cases hval₀ : R₀.1 with
            | zero => simp [pointX, hval₀] at hR₀
            | some x₀ y₀ h₀ =>
              have hx : x = x₀ := by
                unfold pointX at hR hR₀
                rw [hval] at hR
                rw [hval₀] at hR₀
                exact Option.some.inj (hR.trans hR₀.symm)
              subst hx
              exact secp256k1_eq_or_eq_neg_of_x_eq hval hval₀
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
    have heq_f :
        (Finset.univ.filter fun cs : ZMod n × ZMod n =>
          pointX (cs.2 • gen - cs.1 • P) = some r) =
        (Finset.univ.filter fun cs : ZMod n × ZMod n =>
          cs.2 • gen - cs.1 • P ∈ fiberX) := by
      ext cs
      simp only [fiberX, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [heq_f]
    calc (Finset.univ.filter fun cs : ZMod n × ZMod n =>
            cs.2 • gen - cs.1 • P ∈ fiberX).card
        ≤ fiberX.card * n :=
          card_filter_preimage_le (fun cs : ZMod n × ZMod n => cs.2 • gen - cs.1 • P)
            fiberX n (fun R₀ _ => (card_simPair_hit_point P R₀).le)
      _ ≤ 2 * n := Nat.mul_le_mul_right n hfib_le
  set badPairAll : Finset (ZMod n × ZMod n) :=
    Finset.univ.filter fun cs => ∃ j : Fin qH, pointX (cs.2 • gen - cs.1 • P) = some (rs j)
  have hbadPair_le : badPairAll.card ≤ 2 * qH * n := by
    have hle : badPairAll.card ≤ qH * (2 * n) :=
      card_filter_exists_fin_le
        (fun (cs : ZMod n × ZMod n) (j : Fin qH) => pointX (cs.2 • gen - cs.1 • P) = some (rs j))
        (2 * n) (fun j => hsingle_r (rs j))
    calc badPairAll.card ≤ qH * (2 * n) := hle
      _ = 2 * qH * n := by ring
  have hvec_eq :
      simCollisionVecSet P qS rs =
        Finset.univ.filter fun v : Fin qS → ZMod n × ZMod n =>
          ∃ i : Fin qS, v i ∈ badPairAll := by
    ext v
    simp only [simCollisionVecSet, badPairAll, Finset.mem_filter, Finset.mem_univ, true_and]
  have hpair_card : Fintype.card (ZMod n × ZMod n) = n ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, sq]
  have hbound := card_filter_exists_coord_mem_le (m := qS) badPairAll
  rw [← hvec_eq, hpair_card] at hbound
  have hnat : n * (simCollisionVecSet P qS rs).card ≤ 2 * qS * qH * (n ^ 2) ^ qS := by
    apply Nat.le_of_mul_le_mul_left _ n_prime.pos
    calc n * (n * (simCollisionVecSet P qS rs).card)
        = n ^ 2 * (simCollisionVecSet P qS rs).card := by ring
      _ ≤ qS * badPairAll.card * (n ^ 2) ^ qS := hbound
      _ ≤ qS * (2 * qH * n) * (n ^ 2) ^ qS :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbadPair_le)
      _ = n * (2 * qS * qH * (n ^ 2) ^ qS) := by ring
  refine ⟨hnat, ?_⟩
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr n_prime.pos
  have hpow_pos : (0 : ℚ) < (((n ^ 2) ^ qS : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.pow_pos (Nat.pow_pos n_prime.pos))
  have hq_cnt :
      (n : ℚ) * ((simCollisionVecSet P qS rs).card : ℚ) ≤
        (2 * (qS : ℚ) * (qH : ℚ)) * (((n ^ 2) ^ qS : ℕ) : ℚ) := by
    exact_mod_cast hnat
  exact rat_div_le_of_mul_le_zero hn_pos hpow_pos hq_cnt

/-- **Adaptive `qS`-Signing-Query, `qH`-Hash-Query Algebraic BIP-340 EUF-CMA Adversary:**
Given x-only even-`Y` public key `P = evenYRep (x • gen)` and `qS` BIP-340 signing transcripts
`sigT : Fin qS → Bip340SigTranscript`, each adaptive hash query `j : Fin qH` submits an algebraic
commitment `(R_j, a_j, b_j, γ_j)` over `{gen, P, R_0, …, R_{qS - 1}}` depending only on
`(P, sigT)` and strictly earlier hash challenges `cs 0, …, cs (j - 1)`. After receiving all
`qH` challenges `cs : Fin qH → ZMod n`, the adversary outputs a forgery index `j*` and response
scalar `s*`. -/
structure Bip340EufCmaAlgAdversary (qS qH : ℕ) where
  commit : Subgroup → (Fin qS → Bip340SigTranscript) → Fin qH → (Fin qH → ZMod n) → Subgroup
  coeffG : Subgroup → (Fin qS → Bip340SigTranscript) → Fin qH → (Fin qH → ZMod n) → ZMod n
  coeffP : Subgroup → (Fin qS → Bip340SigTranscript) → Fin qH → (Fin qH → ZMod n) → ZMod n
  coeffSig : Subgroup → (Fin qS → Bip340SigTranscript) → Fin qH → (Fin qH → ZMod n) →
    (Fin qS → ZMod n)
  /-- Causality: query `j` depends only on `(P, sigT)` and prior hash challenges `i < j`. -/
  causal : ∀ (P : Subgroup) (sigT : Fin qS → Bip340SigTranscript) (j : Fin qH)
      (cs₁ cs₂ : Fin qH → ZMod n),
      (∀ i : Fin qH, i.val < j.val → cs₁ i = cs₂ i) →
      commit P sigT j cs₁ = commit P sigT j cs₂ ∧
      coeffG P sigT j cs₁ = coeffG P sigT j cs₂ ∧
      coeffP P sigT j cs₁ = coeffP P sigT j cs₂ ∧
      coeffSig P sigT j cs₁ = coeffSig P sigT j cs₂
  /-- Multi-input AGM validity over `{gen, P, (sigT 0).R, …, (sigT (qS - 1)).R}`. -/
  isAlg : ∀ (P : Subgroup) (sigT : Fin qS → Bip340SigTranscript) (j : Fin qH)
      (cs : Fin qH → ZMod n),
      commit P sigT j cs =
        coeffG P sigT j cs • gen +
        coeffP P sigT j cs • P +
        ∑ i : Fin qS, coeffSig P sigT j cs i • (sigT i).R
  /-- Chosen forgery hash-query index (or `none` to abort). -/
  chooseIdx : Subgroup → (Fin qS → Bip340SigTranscript) → (Fin qH → ZMod n) → Option (Fin qH)
  /-- Final BIP-340 signature scalar `s*`. -/
  respond : Subgroup → (Fin qS → Bip340SigTranscript) → (Fin qH → ZMod n) → ZMod n

namespace Bip340EufCmaAlgAdversary

/-- Collapsed `gen`-coefficient `a'_j = a_j + ∑ i, γ_j i * s_i` after substituting
`R_i = s_i • gen - c_i • P`. -/
def collapsedG {qS qH : ℕ} (A : Bip340EufCmaAlgAdversary qS qH)
    (P : Subgroup) (sigT : Fin qS → Bip340SigTranscript) (j : Fin qH)
    (cs : Fin qH → ZMod n) : ZMod n :=
  A.coeffG P sigT j cs + ∑ i : Fin qS, A.coeffSig P sigT j cs i * (sigT i).s

/-- Collapsed `P`-coefficient `b'_j = b_j - ∑ i, γ_j i * c_i` after substituting
`R_i = s_i • gen - c_i • P`. -/
def collapsedP {qS qH : ℕ} (A : Bip340EufCmaAlgAdversary qS qH)
    (P : Subgroup) (sigT : Fin qS → Bip340SigTranscript) (j : Fin qH)
    (cs : Fin qH → ZMod n) : ZMod n :=
  A.coeffP P sigT j cs - ∑ i : Fin qS, A.coeffSig P sigT j cs i * (sigT i).c

/-- Event that `A` produces a valid exact BIP-340 forgery against `P = evenYRep (x • gen)` given
signing transcripts `sigT` and random-oracle challenges `cs`. -/
def forgesAt {qS qH : ℕ} (A : Bip340EufCmaAlgAdversary qS qH)
    (x : ZMod n) (sigT : Fin qS → Bip340SigTranscript) (cs : Fin qH → ZMod n) : Prop :=
  let P := evenYRep (x • gen)
  ∃ (j : Fin qH) (r : ZMod p),
    A.chooseIdx P sigT cs = some j ∧
    hasEvenY (A.commit P sigT j cs) = true ∧
    pointX (A.commit P sigT j cs) = some r ∧
    Bip340Verify P r (A.respond P sigT cs) (cs j)

/-- **Zero-rewinding BIP-340 EUF-CMA algebraic extractor:**
Takes ONLY the public DLOG challenge `Q` (never `x`), signing transcripts `sigT`, and hash
challenges `cs`; normalizes `P := evenYRep Q`, collapses `A`'s multi-input AGM coefficients, and
applies `evenYSign Q` to recover the exact discrete logarithm `x` of `Q = x • gen`. -/
def extract {qS qH : ℕ} (A : Bip340EufCmaAlgAdversary qS qH)
    (Q : Subgroup) (sigT : Fin qS → Bip340SigTranscript) (cs : Fin qH → ZMod n) : ZMod n :=
  let P := evenYRep Q
  match A.chooseIdx P sigT cs with
  | none => 0
  | some j =>
    evenYSign Q *
      schnorrAgmExtract (A.collapsedG P sigT j cs) (A.collapsedP P sigT j cs)
        (cs j) (A.respond P sigT cs)

/-- Challenge transcripts on which `A` forges for fixed `(x, sigT)`. -/
noncomputable def forgeSetAt {qS qH : ℕ} (A : Bip340EufCmaAlgAdversary qS qH)
    (x : ZMod n) (sigT : Fin qS → Bip340SigTranscript) : Finset (Fin qH → ZMod n) :=
  open Classical in
  Finset.univ.filter fun cs => A.forgesAt x sigT cs

/-- Challenge transcripts on which the extractor recovers `x` for fixed `(x, sigT)`. -/
noncomputable def extractSetAt {qS qH : ℕ} (A : Bip340EufCmaAlgAdversary qS qH)
    (x : ZMod n) (sigT : Fin qS → Bip340SigTranscript) : Finset (Fin qH → ZMod n) :=
  open Classical in
  Finset.univ.filter fun cs => A.extract (x • gen) sigT cs = x

/-- Challenge transcripts on which `A` forges without extraction for fixed `(x, sigT)`. -/
noncomputable def badSetAt {qS qH : ℕ} (A : Bip340EufCmaAlgAdversary qS qH)
    (x : ZMod n) (sigT : Fin qS → Bip340SigTranscript) : Finset (Fin qH → ZMod n) :=
  open Classical in
  Finset.univ.filter fun cs => A.forgesAt x sigT cs ∧ A.extract (x • gen) sigT cs ≠ x

/-- Forging pairs `(x ≠ 0, cs)` for a given valid signing-transcript family `sigOf`. -/
noncomputable def forgePairSetOf {qS qH : ℕ} (A : Bip340EufCmaAlgAdversary qS qH)
    (sigOf : {x : ZMod n // x ≠ 0} → Fin qS → Bip340SigTranscript) :
    Finset ({x : ZMod n // x ≠ 0} × (Fin qH → ZMod n)) :=
  open Classical in
  Finset.univ.filter fun xcs => A.forgesAt xcs.1.1 (sigOf xcs.1) xcs.2

/-- Extracting pairs `(x ≠ 0, cs)` for a given valid signing-transcript family `sigOf`. -/
noncomputable def extractPairSetOf {qS qH : ℕ} (A : Bip340EufCmaAlgAdversary qS qH)
    (sigOf : {x : ZMod n // x ≠ 0} → Fin qS → Bip340SigTranscript) :
    Finset ({x : ZMod n // x ≠ 0} × (Fin qH → ZMod n)) :=
  open Classical in
  Finset.univ.filter fun xcs => A.extract (xcs.1.1 • gen) (sigOf xcs.1) xcs.2 = xcs.1.1

/-- Total forging count summed over ALL `(x ≠ 0, valid sigT, cs)`. -/
noncomputable def totalForgeCount {qS qH : ℕ} (A : Bip340EufCmaAlgAdversary qS qH) : ℕ :=
  ∑ x : {x : ZMod n // x ≠ 0},
    ∑ sigT ∈ validSigVecSet (evenYRep (x.1 • gen)) qS,
      (A.forgeSetAt x.1 sigT).card

/-- Total extracting count summed over ALL `(x ≠ 0, valid sigT, cs)`. -/
noncomputable def totalExtractCount {qS qH : ℕ} (A : Bip340EufCmaAlgAdversary qS qH) : ℕ :=
  ∑ x : {x : ZMod n // x ≠ 0},
    ∑ sigT ∈ validSigVecSet (evenYRep (x.1 • gen)) qS,
      (A.extractSetAt x.1 sigT).card

end Bip340EufCmaAlgAdversary

/-- **Tight Zero-Rewinding BIP-340 EUF-CMA AGM Extraction (`qS` Signing Queries):**
Given `P = evenYRep (x • gen)`, `qS` simulated BIP-340 signing transcripts
`R_i = s_i • gen - c_i • P`, and a multi-input algebraic representation
`R = a₀ • gen + b₀ • P + ∑ i, γ i • R_i` of an even-`Y` commitment `R` (`pointX R = some r`),
substituting via `algRepVec_collapse_to_algRep` yields collapsed `(gen, P)` coefficients
`a' = a₀ + ∑ i, γ i * s_i` and `b' = b₀ - ∑ i, γ i * c_i`. Whenever `Bip340Verify P r s e` holds
and `e + b' ≠ 0`, `liftX_unique` eliminates all sign ambiguity and
`evenYSign (x • gen) * ((s - a') * (e + b')⁻¹) = x` recovers the exact private key `x` in a
single run with **zero rewinding**. -/
theorem secp256k1_agm_bip340_euf_cma_extract {qS : ℕ}
    {x : ZMod n}
    {sigT : Fin qS → Bip340SigTranscript}
    (hSim : ∀ i : Fin qS, (sigT i).R = (sigT i).s • gen - (sigT i).c • evenYRep (x • gen))
    {R : Subgroup} {a₀ b₀ : ZMod n} {γ : Fin qS → ZMod n}
    (hRep : R = a₀ • gen + b₀ • evenYRep (x • gen) + ∑ i : Fin qS, γ i • (sigT i).R)
    {r : ZMod p} (hEvenR : hasEvenY R = true) (hXR : pointX R = some r)
    {s e : ZMod n} (hVer : Bip340Verify (evenYRep (x • gen)) r s e)
    (hden : e + (b₀ - ∑ i : Fin qS, γ i * (sigT i).c) ≠ 0) :
    evenYSign (x • gen) *
      ((s - (a₀ + ∑ i : Fin qS, γ i * (sigT i).s)) *
        (e + (b₀ - ∑ i : Fin qS, γ i * (sigT i).c))⁻¹) = x := by
  set Q : Subgroup := x • gen
  set P : Subgroup := evenYRep Q
  set σ : ZMod n := evenYSign Q
  set d : ZMod n := σ * x
  have hP_eq : P = d • gen := by
    dsimp only [P, d, σ, Q]
    rw [evenYRep_eq_sign_smul, smul_smul]
  have hRep2 : AlgRep P R (a₀ + ∑ i : Fin qS, γ i * (sigT i).s)
      (b₀ - ∑ i : Fin qS, γ i * (sigT i).c) :=
    algRepVec_collapse_to_algRep
      (Rs := fun i => (sigT i).R) (ss := fun i => (sigT i).s) (cs := fun i => (sigT i).c)
      hSim hRep
  have hR_eq : s • gen - e • P = R := bip340Verify_eq_commit hVer hEvenR hXR
  have hSchnorr : SchnorrVerify P R e s :=
    (schnorrVerify_iff_commit_eq P R e s).mpr hR_eq.symm
  have hd_ext :
      (s - (a₀ + ∑ i : Fin qS, γ i * (sigT i).s)) *
        (e + (b₀ - ∑ i : Fin qS, γ i * (sigT i).c))⁻¹ = d :=
    secp256k1_agm_schnorr_tight_dlog hP_eq hSchnorr hRep2 hden
  rw [hd_ext]
  dsimp only [d, σ]
  rw [← mul_assoc, evenYSign_mul_self, one_mul]

/-- **Per-Key & Per-Valid-Transcript Exact Counting Bound for Adaptive BIP-340 EUF-CMA:**
For every secret key `x : ZMod n`, every valid length-`qS` signing transcript vector `sigT`
under `P := evenYRep (x • gen)`, and every adaptive adversary `A : Bip340EufCmaAlgAdversary qS qH`:
`n * (A.badSetAt x sigT).card ≤ qH * n ^ qH` and
`n * (A.forgeSetAt x sigT).card ≤ n * (A.extractSetAt x sigT).card + qH * n ^ qH`. -/
theorem secp256k1_agm_bip340_euf_cma_counting_at {qS qH : ℕ}
    (A : Bip340EufCmaAlgAdversary qS qH) (x : ZMod n)
    (sigT : Fin qS → Bip340SigTranscript)
    (hSim : ∀ i : Fin qS, (sigT i).R = (sigT i).s • gen - (sigT i).c • evenYRep (x • gen)) :
    n * (A.badSetAt x sigT).card ≤ qH * n ^ qH ∧
    n * (A.forgeSetAt x sigT).card ≤ n * (A.extractSetAt x sigT).card + qH * n ^ qH := by
  classical
  set P : Subgroup := evenYRep (x • gen)
  let hitSet : Fin qH → Finset (Fin qH → ZMod n) := fun j =>
    Finset.univ.filter fun cs => cs j = -(A.collapsedP P sigT j cs)
  have hbad_sub : A.badSetAt x sigT ⊆ (Finset.univ : Finset (Fin qH)).biUnion hitSet := by
    intro cs hcs
    unfold Bip340EufCmaAlgAdversary.badSetAt at hcs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcs
    rcases hcs with ⟨⟨j, r, hj_idx, hj_even, hj_X, hj_ver⟩, hne⟩
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
    simp only [hitSet, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hcb_ne
    have hden : cs j + A.collapsedP P sigT j cs ≠ 0 := fun h0 =>
      hcb_ne (add_eq_zero_iff_eq_neg.mp h0)
    have hExt : A.extract (x • gen) sigT cs = x := by
      unfold Bip340EufCmaAlgAdversary.extract
      dsimp only
      change (match A.chooseIdx P sigT cs with
        | none => 0
        | some j' =>
          evenYSign (x • gen) *
            schnorrAgmExtract (A.collapsedG P sigT j' cs) (A.collapsedP P sigT j' cs)
              (cs j') (A.respond P sigT cs)) = x
      rw [hj_idx]
      unfold Bip340EufCmaAlgAdversary.collapsedP at hden
      unfold schnorrAgmExtract Bip340EufCmaAlgAdversary.collapsedG
        Bip340EufCmaAlgAdversary.collapsedP
      exact secp256k1_agm_bip340_euf_cma_extract hSim (A.isAlg P sigT j cs)
        hj_even hj_X hj_ver hden
    exact hne hExt
  have hhit_card : ∀ j : Fin qH, n * (hitSet j).card ≤ n ^ qH := fun j =>
    card_causal_hit_le j (fun cs => -(A.collapsedP P sigT j cs)) fun cs₁ cs₂ hlt => by
      have hc := A.causal P sigT j cs₁ cs₂ hlt
      unfold Bip340EufCmaAlgAdversary.collapsedP
      rw [hc.2.2.1, hc.2.2.2]
  have hbad_le : n * (A.badSetAt x sigT).card ≤ qH * n ^ qH := by
    calc n * (A.badSetAt x sigT).card
        ≤ n * ((Finset.univ : Finset (Fin qH)).biUnion hitSet).card :=
          Nat.mul_le_mul_left n (Finset.card_le_card hbad_sub)
      _ ≤ n * ∑ j : Fin qH, (hitSet j).card :=
          Nat.mul_le_mul_left n Finset.card_biUnion_le
      _ = ∑ j : Fin qH, n * (hitSet j).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _j : Fin qH, n ^ qH := Finset.sum_le_sum fun j _ => hhit_card j
      _ = qH * n ^ qH := by simp
  have hforge_sub : A.forgeSetAt x sigT ⊆ A.extractSetAt x sigT ∪ A.badSetAt x sigT := by
    intro cs hcs
    unfold Bip340EufCmaAlgAdversary.forgeSetAt at hcs
    unfold Bip340EufCmaAlgAdversary.extractSetAt Bip340EufCmaAlgAdversary.badSetAt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcs
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hExt : A.extract (x • gen) sigT cs = x
    · left; exact hExt
    · right; exact ⟨hcs, hExt⟩
  have hforge_le :
      n * (A.forgeSetAt x sigT).card ≤ n * (A.extractSetAt x sigT).card + qH * n ^ qH := by
    have h1 : (A.forgeSetAt x sigT).card ≤
        (A.extractSetAt x sigT).card + (A.badSetAt x sigT).card :=
      (Finset.card_le_card hforge_sub).trans (Finset.card_union_le _ _)
    calc n * (A.forgeSetAt x sigT).card
        ≤ n * ((A.extractSetAt x sigT).card + (A.badSetAt x sigT).card) :=
          Nat.mul_le_mul_left n h1
      _ = n * (A.extractSetAt x sigT).card + n * (A.badSetAt x sigT).card := Nat.mul_add _ _ _
      _ ≤ n * (A.extractSetAt x sigT).card + qH * n ^ qH := Nat.add_le_add_left hbad_le _
  exact ⟨hbad_le, hforge_le⟩

/-- **Tight Adaptive `qS`-Signing, `qH`-Hash BIP-340 EUF-CMA Advantage Bound (All Keys `x ≠ 0`):**
For EVERY adaptive algebraic adversary `A : Bip340EufCmaAlgAdversary qS qH` and EVERY valid
signing-transcript assignment `sigOf : {x : ZMod n // x ≠ 0} → Fin qS → Bip340SigTranscript`:
1. Exact multiplication-only finite counting (holding for all `qH ≥ 0`, including `qH = 0`):
   `n * forgeCount ≤ n * extractCount + qH * (n - 1) * n ^ qH`.
2. Tight rational probability bound over all `(x ≠ 0, cs)`:
   $$\Pr_{x \ne 0, cs}[\text{forge}] \le \Pr_{x \ne 0, cs}[\text{extract } x] + \frac{q_H}{n},$$
   with zero rewinding and zero `√qH` forking loss. -/
theorem secp256k1_agm_bip340_euf_cma_advantage_bound {qS qH : ℕ}
    (A : Bip340EufCmaAlgAdversary qS qH)
    (sigOf : {x : ZMod n // x ≠ 0} → Fin qS → Bip340SigTranscript)
    (hValid : ∀ (x : {x : ZMod n // x ≠ 0}) (i : Fin qS),
      (sigOf x i).Valid (evenYRep (x.1 • gen))) :
    n * (A.forgePairSetOf sigOf).card ≤
      n * (A.extractPairSetOf sigOf).card + qH * (n - 1) * n ^ qH ∧
    ((A.forgePairSetOf sigOf).card : ℚ) / (((n - 1 : ℕ) : ℚ) * (n ^ qH : ℚ)) ≤
      ((A.extractPairSetOf sigOf).card : ℚ) / (((n - 1 : ℕ) : ℚ) * (n ^ qH : ℚ)) +
        (qH : ℚ) / (n : ℚ) := by
  classical
  have hforge_sum :
      (A.forgePairSetOf sigOf).card =
        ∑ x : {x : ZMod n // x ≠ 0}, (A.forgeSetAt x.1 (sigOf x)).card := by
    unfold Bip340EufCmaAlgAdversary.forgePairSetOf Bip340EufCmaAlgAdversary.forgeSetAt
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
  have hextract_sum :
      (A.extractPairSetOf sigOf).card =
        ∑ x : {x : ZMod n // x ≠ 0}, (A.extractSetAt x.1 (sigOf x)).card := by
    unfold Bip340EufCmaAlgAdversary.extractPairSetOf Bip340EufCmaAlgAdversary.extractSetAt
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
  have hnat :
      n * (A.forgePairSetOf sigOf).card ≤
        n * (A.extractPairSetOf sigOf).card + qH * (n - 1) * n ^ qH := by
    rw [hforge_sum, hextract_sum, Finset.mul_sum, Finset.mul_sum]
    calc ∑ x : {x : ZMod n // x ≠ 0}, n * (A.forgeSetAt x.1 (sigOf x)).card
        ≤ ∑ x : {x : ZMod n // x ≠ 0},
            (n * (A.extractSetAt x.1 (sigOf x)).card + qH * n ^ qH) :=
          Finset.sum_le_sum fun x _ =>
            (secp256k1_agm_bip340_euf_cma_counting_at A x.1 (sigOf x)
              (fun i => (hValid x i).2.2)).2
      _ = (∑ x : {x : ZMod n // x ≠ 0}, n * (A.extractSetAt x.1 (sigOf x)).card) +
            ∑ _x : {x : ZMod n // x ≠ 0}, qH * n ^ qH := Finset.sum_add_distrib
      _ = (∑ x : {x : ZMod n // x ≠ 0}, n * (A.extractSetAt x.1 (sigOf x)).card) +
            (n - 1) * (qH * n ^ qH) := by
          rw [Finset.sum_const, Finset.card_univ, card_nonzero_zmod_n_of, smul_eq_mul]
      _ = (∑ x : {x : ZMod n // x ≠ 0}, n * (A.extractSetAt x.1 (sigOf x)).card) +
            qH * (n - 1) * n ^ qH := by ring
  refine ⟨hnat, ?_⟩
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr n_prime.pos
  have hnm1_pos : (0 : ℚ) < ((n - 1 : ℕ) : ℚ) := by
    have hgt := two_lt_n
    exact Nat.cast_pos.mpr (by omega)
  have hpow_pos : (0 : ℚ) < (n : ℚ) ^ qH := pow_pos hn_pos qH
  have hb_pos : (0 : ℚ) < ((n - 1 : ℕ) : ℚ) * (n : ℚ) ^ qH := mul_pos hnm1_pos hpow_pos
  have hcnt :
      (n : ℚ) * ((A.forgePairSetOf sigOf).card : ℚ) ≤
        (n : ℚ) * ((A.extractPairSetOf sigOf).card : ℚ) +
          (qH : ℚ) * (((n - 1 : ℕ) : ℚ) * (n : ℚ) ^ qH) := by
    have hnat' :
        n * (A.forgePairSetOf sigOf).card ≤
          n * (A.extractPairSetOf sigOf).card + qH * ((n - 1) * n ^ qH) := by
      simpa only [mul_assoc] using hnat
    exact_mod_cast hnat'
  simpa only [Nat.cast_pow] using rat_div_le_of_mul_le hn_pos hb_pos hcnt

/-- **Full-Space Summed BIP-340 EUF-CMA Tight Advantage Bound (All `x ≠ 0`, All Valid `sigT`,
All `cs`):**
Summing over ALL `(n - 1) * (n * ((n - 1) / 2)) ^ qS * n ^ qH` valid EUF-CMA game transcripts
`(x ≠ 0, sigT, cs)` gives the exact tight bound `forgeProb ≤ extractProb + qH / n`. -/
theorem secp256k1_agm_bip340_euf_cma_total_advantage_bound {qS qH : ℕ}
    (A : Bip340EufCmaAlgAdversary qS qH) :
    let totalSpace : ℕ := (n - 1) * (n * ((n - 1) / 2)) ^ qS * n ^ qH
    n * A.totalForgeCount ≤ n * A.totalExtractCount + qH * totalSpace ∧
    (A.totalForgeCount : ℚ) / (totalSpace : ℚ) ≤
      (A.totalExtractCount : ℚ) / (totalSpace : ℚ) + (qH : ℚ) / (n : ℚ) := by
  intro totalSpace
  have hinner : ∀ x : {x : ZMod n // x ≠ 0},
      n * (∑ sigT ∈ validSigVecSet (evenYRep (x.1 • gen)) qS, (A.forgeSetAt x.1 sigT).card) ≤
        n * (∑ sigT ∈ validSigVecSet (evenYRep (x.1 • gen)) qS, (A.extractSetAt x.1 sigT).card) +
          qH * (n * ((n - 1) / 2)) ^ qS * n ^ qH := by
    intro x
    rw [Finset.mul_sum, Finset.mul_sum]
    calc ∑ sigT ∈ validSigVecSet (evenYRep (x.1 • gen)) qS, n * (A.forgeSetAt x.1 sigT).card
        ≤ ∑ sigT ∈ validSigVecSet (evenYRep (x.1 • gen)) qS,
            (n * (A.extractSetAt x.1 sigT).card + qH * n ^ qH) := by
          refine Finset.sum_le_sum fun sigT hsigT => ?_
          have hv : ∀ i : Fin qS, (sigT i).Valid (evenYRep (x.1 • gen)) := by
            classical
            unfold validSigVecSet at hsigT
            exact (Finset.mem_filter.mp hsigT).2
          exact (secp256k1_agm_bip340_euf_cma_counting_at A x.1 sigT (fun i => (hv i).2.2)).2
      _ = (∑ sigT ∈ validSigVecSet (evenYRep (x.1 • gen)) qS,
              n * (A.extractSetAt x.1 sigT).card) +
            ∑ _sigT ∈ validSigVecSet (evenYRep (x.1 • gen)) qS, qH * n ^ qH :=
          Finset.sum_add_distrib
      _ = (∑ sigT ∈ validSigVecSet (evenYRep (x.1 • gen)) qS,
              n * (A.extractSetAt x.1 sigT).card) +
            (n * ((n - 1) / 2)) ^ qS * (qH * n ^ qH) := by
          rw [Finset.sum_const, card_validSigVecSet, smul_eq_mul]
      _ = (∑ sigT ∈ validSigVecSet (evenYRep (x.1 • gen)) qS,
              n * (A.extractSetAt x.1 sigT).card) +
            qH * (n * ((n - 1) / 2)) ^ qS * n ^ qH := by ring
  have hnat : n * A.totalForgeCount ≤ n * A.totalExtractCount + qH * totalSpace := by
    unfold Bip340EufCmaAlgAdversary.totalForgeCount Bip340EufCmaAlgAdversary.totalExtractCount
    rw [Finset.mul_sum, Finset.mul_sum]
    calc ∑ x : {x : ZMod n // x ≠ 0},
            n * ∑ sigT ∈ validSigVecSet (evenYRep (x.1 • gen)) qS, (A.forgeSetAt x.1 sigT).card
        ≤ ∑ x : {x : ZMod n // x ≠ 0},
            (n * ∑ sigT ∈ validSigVecSet (evenYRep (x.1 • gen)) qS,
                (A.extractSetAt x.1 sigT).card +
              qH * (n * ((n - 1) / 2)) ^ qS * n ^ qH) :=
          Finset.sum_le_sum fun x _ => hinner x
      _ = (∑ x : {x : ZMod n // x ≠ 0},
              n * ∑ sigT ∈ validSigVecSet (evenYRep (x.1 • gen)) qS,
                (A.extractSetAt x.1 sigT).card) +
            (n - 1) * (qH * (n * ((n - 1) / 2)) ^ qS * n ^ qH) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_nonzero_zmod_n_of,
            smul_eq_mul]
      _ = (∑ x : {x : ZMod n // x ≠ 0},
              n * ∑ sigT ∈ validSigVecSet (evenYRep (x.1 • gen)) qS,
                (A.extractSetAt x.1 sigT).card) +
            qH * totalSpace := by dsimp only [totalSpace]; ring
  refine ⟨hnat, ?_⟩
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr n_prime.pos
  have hts_pos_nat : 0 < totalSpace := by
    have hgt := two_lt_n
    have h1 : 0 < n - 1 := by omega
    have h2 : 0 < (n - 1) / 2 := by omega
    have h3 : 0 < n * ((n - 1) / 2) := Nat.mul_pos n_prime.pos h2
    exact Nat.mul_pos (Nat.mul_pos h1 (Nat.pow_pos h3)) (Nat.pow_pos n_prime.pos)
  have hts_pos : (0 : ℚ) < (totalSpace : ℚ) := Nat.cast_pos.mpr hts_pos_nat
  have hcnt :
      (n : ℚ) * (A.totalForgeCount : ℚ) ≤
        (n : ℚ) * (A.totalExtractCount : ℚ) + (qH : ℚ) * (totalSpace : ℚ) := by
    exact_mod_cast hnat
  exact rat_div_le_of_mul_le hn_pos hts_pos hcnt

/-! ## 3. FPS20 Standard Uncommitted Bitcoin ECDSA in the AGM + Ideal Conversion Model -/

/-- **Exact Bitcoin ECDSA Verification Equation (`s · R = z · G + r · Q`):**
For any nonzero scalar `s ≠ 0`, `ecdsaVerifyPoint Q z r s = R` holds if and only if
`s • R = z • gen + r • Q` (and analogously for `-R`, `s • (-R) = z • gen + r • Q`). -/
theorem ecdsaVerifyPoint_eq_iff {Q R : Subgroup} {z r s : ZMod n} (hs : s ≠ 0) :
    ecdsaVerifyPoint Q z r s = R ↔ s • R = z • gen + r • Q := by
  unfold ecdsaVerifyPoint
  constructor
  · intro h
    rw [← h, smul_add, smul_smul, smul_smul]
    have hzs : s * (z * s⁻¹) = z := by
      rw [mul_left_comm, mul_inv_cancel₀ hs, mul_one]
    have hrs : s * (r * s⁻¹) = r := by
      rw [mul_left_comm, mul_inv_cancel₀ hs, mul_one]
    rw [hzs, hrs]
  · intro h
    have hinv := congrArg (fun P : Subgroup => s⁻¹ • P) h
    rw [smul_smul, inv_mul_cancel₀ hs, one_smul, smul_add, smul_smul, smul_smul,
      mul_comm s⁻¹ z, mul_comm s⁻¹ r] at hinv
    exact hinv.symm

/-- **FPS20 Two-Sign Zero-Rewinding ECDSA Extraction (`z = H(m)` Chosen First):**
Given `Q = x • gen`, nonzero `s ≠ 0`, and algebraic representation `AlgRep Q R a b`:
1. If `ecdsaVerifyPoint Q z r s = R` and `r - b * s ≠ 0`, then `(a * s - z) * (r - b * s)⁻¹ = x`.
2. If `ecdsaVerifyPoint Q z r s = -R` and `r + b * s ≠ 0`, then `(-a * s - z) * (r + b * s)⁻¹ = x`.

Unlike `AlgebraicGroupModel.secp256k1_agm_ecdsa_extract`, this lemma does not depend on
`pointXModN` and applies directly to an idealized conversion value `r = φ(R) ∈ ZMod n`. -/
theorem secp256k1_fps20_ecdsa_extract
    {Q R : Subgroup} {x z r s a b : ZMod n}
    (hQ : Q = x • gen) (hs : s ≠ 0) (hRep : AlgRep Q R a b) :
    (ecdsaVerifyPoint Q z r s = R → r - b * s ≠ 0 →
      (a * s - z) * (r - b * s)⁻¹ = x) ∧
    (ecdsaVerifyPoint Q z r s = -R → r + b * s ≠ 0 →
      (-a * s - z) * (r + b * s)⁻¹ = x) := by
  constructor
  · intro hReq hden
    have hRep' : AlgRepGen gen Q ((z * s⁻¹) • gen + (r * s⁻¹) • Q) a b := by
      change AlgRep Q (ecdsaVerifyPoint Q z r s) a b
      rwa [hReq]
    exact primeOrder_agm_ecdsa_extract gen_ne_zero hQ hs hRep' hden
  · intro hRneg hden
    have hRepNeg : AlgRepGen gen Q ((z * s⁻¹) • gen + (r * s⁻¹) • Q) (-a) (-b) := by
      change AlgRep Q (ecdsaVerifyPoint Q z r s) (-a) (-b)
      unfold AlgRep at hRep ⊢
      rw [hRneg, hRep, neg_add, neg_smul, neg_smul]
    have hden' : r - (-b) * s ≠ 0 := by
      have : r - (-b) * s = r + b * s := by ring
      rwa [this]
    have hExt := primeOrder_agm_ecdsa_extract gen_ne_zero hQ hs hRepNeg hden'
    have hEq : ((-a) * s - z) * (r - (-b) * s)⁻¹ = (-a * s - z) * (r + b * s)⁻¹ := by
      congr 1; ring
    rwa [hEq] at hExt

/-- **FPS20 Unique Bad-Conversion Miracle (Fuchsbauer–Plouviez–Seurin, PKC 2020):**
Fix ANY secret key `x`, ANY nonzero message hash `z ≠ 0` (chosen **before** `R`!), and ANY
algebraic nonce commitment `R = a • gen + b • (x • gen)`. Across **BOTH** signs (`+R` with
`r - b * s = 0` AND `-R` with `r + b * s = 0`), if extraction fails then:
1. Necessarily `a ≠ 0` (since `z ≠ 0`), AND
2. The conversion output `r` is uniquely forced to **`r = b * z * a⁻¹`** — the **exact same
   single bad value** across both `+R` and `-R`!
3. Consequently, the set of bad conversion outputs `r : ZMod n` has cardinality **at most `1`**
   out of `n`. -/
theorem secp256k1_fps20_ecdsa_bad_r_unique
    (x z : ZMod n) (hz : z ≠ 0) (R : Subgroup) (a b : ZMod n)
    (hRep : AlgRep (x • gen) R a b) :
    (∀ r s : ZMod n, s ≠ 0 →
      ((ecdsaVerifyPoint (x • gen) z r s = R ∧ r - b * s = 0) ∨
       (ecdsaVerifyPoint (x • gen) z r s = -R ∧ r + b * s = 0)) →
      a ≠ 0 ∧ r = b * z * a⁻¹) ∧
    (open Classical in
      (Finset.univ.filter fun r : ZMod n =>
        ∃ s : ZMod n, s ≠ 0 ∧
          ((ecdsaVerifyPoint (x • gen) z r s = R ∧ r - b * s = 0) ∨
           (ecdsaVerifyPoint (x • gen) z r s = -R ∧ r + b * s = 0))).card ≤ 1) := by
  have hchar :
      ∀ r s : ZMod n, s ≠ 0 →
        ((ecdsaVerifyPoint (x • gen) z r s = R ∧ r - b * s = 0) ∨
         (ecdsaVerifyPoint (x • gen) z r s = -R ∧ r + b * s = 0)) →
        a ≠ 0 ∧ r = b * z * a⁻¹ := by
    intro r s hs hcase
    have hhs : s⁻¹ * s = 1 := inv_mul_cancel₀ hs
    have hpt : ecdsaVerifyPoint (x • gen) z r s = (z * s⁻¹ + r * s⁻¹ * x) • gen := by
      unfold ecdsaVerifyPoint
      rw [smul_smul, ← add_smul]
    have hRlin : R = (a + b * x) • gen := algRep_dlog_linear rfl hRep
    rcases hcase with ⟨hReq, h0⟩ | ⟨hRneg, h0⟩
    · have hscalar : z * s⁻¹ + r * s⁻¹ * x = a + b * x :=
        smul_gen_bijective.injective (hpt.symm.trans (hReq.trans hRlin))
      have hmul : z + r * x = a * s + b * s * x := by
        have hmul' := congrArg (fun t => t * s) hscalar
        linear_combination hmul' - z * hhs - r * x * hhs
      have has_eq : a * s = z := by linear_combination -hmul + x * h0
      have ha : a ≠ 0 := by
        intro ha0
        rw [ha0, zero_mul] at has_eq
        exact hz has_eq.symm
      have har : a * r = b * z := by linear_combination a * h0 + b * has_eq
      refine ⟨ha, ?_⟩
      calc r = (a * r) * a⁻¹ := by rw [mul_comm a r, mul_assoc, mul_inv_cancel₀ ha, mul_one]
        _ = b * z * a⁻¹ := by rw [har]
    · have hRneglin : -R = (-a + (-b) * x) • gen := by
        rw [hRlin, ← neg_smul]
        congr 1
        ring
      have hscalar : z * s⁻¹ + r * s⁻¹ * x = -a + (-b) * x :=
        smul_gen_bijective.injective (hpt.symm.trans (hRneg.trans hRneglin))
      have hmul : z + r * x = -a * s - b * s * x := by
        have hmul' := congrArg (fun t => t * s) hscalar
        linear_combination hmul' - z * hhs - r * x * hhs
      have has_eq : -a * s = z := by linear_combination -hmul + x * h0
      have ha : a ≠ 0 := by
        intro ha0
        rw [ha0, neg_zero, zero_mul] at has_eq
        exact hz has_eq.symm
      have har : a * r = b * z := by linear_combination a * h0 + b * has_eq
      refine ⟨ha, ?_⟩
      calc r = (a * r) * a⁻¹ := by rw [mul_comm a r, mul_assoc, mul_inv_cancel₀ ha, mul_one]
        _ = b * z * a⁻¹ := by rw [har]
  refine ⟨hchar, ?_⟩
  classical
  have hsub :
      (Finset.univ.filter fun r : ZMod n =>
        ∃ s : ZMod n, s ≠ 0 ∧
          ((ecdsaVerifyPoint (x • gen) z r s = R ∧ r - b * s = 0) ∨
           (ecdsaVerifyPoint (x • gen) z r s = -R ∧ r + b * s = 0))) ⊆
        {b * z * a⁻¹} := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rcases hr with ⟨s, hs, hcase⟩
    simp only [Finset.mem_singleton]
    exact (hchar r s hs hcase).2
  exact (Finset.card_le_card hsub).trans (by simp)

/-- **Sharpness witness (`z ≠ 0` is strictly necessary for uncommitted ECDSA):**
If the message hash were allowed to be `z = 0`, any non-key-holding attacker can pick `R = Q`
(`a = 0, b = 1`) and `s = r` to forge on **every** nonzero conversion value `r ≠ 0` with
`r - b * s = 0` — confirming why `z ≠ 0` is essential in `secp256k1_fps20_ecdsa_bad_r_unique`. -/
theorem ecdsa_zero_hash_trivial_forgery (Q : Subgroup) (r : ZMod n) (hr : r ≠ 0) :
    AlgRep Q Q 0 1 ∧
    ecdsaVerifyPoint Q 0 r r = Q ∧
    r - (1 : ZMod n) * r = 0 := by
  refine ⟨?_, ?_, by ring⟩
  · unfold AlgRep
    rw [zero_smul, one_smul, zero_add]
  · unfold ecdsaVerifyPoint
    rw [zero_mul, zero_smul, zero_add, mul_inv_cancel₀ hr, one_smul]

/-- **Adaptive `q`-Query Algebraic Adversary Against Standard Uncommitted Bitcoin ECDSA
(FPS20 Ideal Conversion Model):**
1. Given public key `Q = x • gen`, **first** commits to a nonzero message hash `z = msgHash Q ≠ 0`
   (matching Bitcoin's `z = SHA256d(sighash)` chosen before nonce generation).
2. Makes `q` adaptive algebraic queries `j : Fin q` to the idealized conversion oracle `φ`,
   submitting `(R_j, a_j, b_j)` with `AlgRep Q R_j a_j b_j` depending only on `Q` (hence `(Q, z)`)
   and strictly earlier conversion outputs `rs 0, …, rs (j - 1)`, receiving fresh conversion value
   `rs j : ZMod n`.
3. Outputs an optional forgery query index `chooseIdx Q rs : Option (Fin q)` and signature scalar
   `respond Q rs : ZMod n`. -/
structure IdealConvEcdsaAlgAdversary (q : ℕ) where
  /-- Nonzero message hash `z = H(m)` committed first from `Q`, before any conversion queries. -/
  msgHash : Subgroup → ZMod n
  /-- Nonzero-hash requirement `z ≠ 0` (necessary by `ecdsa_zero_hash_trivial_forgery`). -/
  msgHash_ne_zero : ∀ Q : Subgroup, msgHash Q ≠ 0
  /-- Algebraic nonce commitment `R_j` submitted at conversion-oracle query `j`. -/
  commit : Subgroup → Fin q → (Fin q → ZMod n) → Subgroup
  /-- AGM coefficient `a_j` of `gen` in `R_j = a_j • gen + b_j • Q`. -/
  coeffG : Subgroup → Fin q → (Fin q → ZMod n) → ZMod n
  /-- AGM coefficient `b_j` of `Q` in `R_j = a_j • gen + b_j • Q`. -/
  coeffQ : Subgroup → Fin q → (Fin q → ZMod n) → ZMod n
  /-- Causality: query `j` depends only on `(Q, msgHash Q)` and prior conversion outputs `i < j`. -/
  causal : ∀ (Q : Subgroup) (j : Fin q) (rs₁ rs₂ : Fin q → ZMod n),
    (∀ i : Fin q, i.val < j.val → rs₁ i = rs₂ i) →
    commit Q j rs₁ = commit Q j rs₂ ∧
    coeffG Q j rs₁ = coeffG Q j rs₂ ∧
    coeffQ Q j rs₁ = coeffQ Q j rs₂
  /-- AGM validity at every conversion-oracle query `j`. -/
  isAlg : ∀ (Q : Subgroup) (j : Fin q) (rs : Fin q → ZMod n),
    AlgRep Q (commit Q j rs) (coeffG Q j rs) (coeffQ Q j rs)
  /-- Chosen forgery query index (or `none` to abort). -/
  chooseIdx : Subgroup → (Fin q → ZMod n) → Option (Fin q)
  /-- Final ECDSA response scalar `s*`. -/
  respond : Subgroup → (Fin q → ZMod n) → ZMod n

namespace IdealConvEcdsaAlgAdversary

/-- Event that `A` produces a valid uncommitted ECDSA forgery in the ideal conversion model on
secret key `x` and conversion-oracle outputs `rs : Fin q → ZMod n`. -/
def forgesAt {q : ℕ} (A : IdealConvEcdsaAlgAdversary q) (x : ZMod n)
    (rs : Fin q → ZMod n) : Prop :=
  let Q := x • gen
  let z := A.msgHash Q
  let s := A.respond Q rs
  ∃ j : Fin q,
    A.chooseIdx Q rs = some j ∧
    rs j ≠ 0 ∧ s ≠ 0 ∧
    (ecdsaVerifyPoint Q z (rs j) s = A.commit Q j rs ∨
     ecdsaVerifyPoint Q z (rs j) s = -(A.commit Q j rs))

/-- **Zero-rewinding FPS20 two-sign algebraic ECDSA extractor:**
Takes ONLY the public key `Q` (never `x`) and conversion transcript `rs`; tries the `+R` formula
and verifies against `Q`, falling back to the `-R` formula. -/
noncomputable def extract {q : ℕ} (A : IdealConvEcdsaAlgAdversary q) (Q : Subgroup)
    (rs : Fin q → ZMod n) : ZMod n :=
  open Classical in
  match A.chooseIdx Q rs with
  | none => 0
  | some j =>
    let z := A.msgHash Q
    let r := rs j
    let s := A.respond Q rs
    let a := A.coeffG Q j rs
    let b := A.coeffQ Q j rs
    let xPos := ecdsaAgmExtract z r s a b
    if xPos • gen = Q then xPos else ecdsaAgmExtract z r s (-a) (-b)

/-- Conversion transcripts on which `A` forges for a fixed secret key `x`. -/
noncomputable def forgeSetAt {q : ℕ} (A : IdealConvEcdsaAlgAdversary q) (x : ZMod n) :
    Finset (Fin q → ZMod n) :=
  open Classical in
  Finset.univ.filter fun rs => A.forgesAt x rs

/-- Conversion transcripts on which the extractor recovers `x` for a fixed secret key `x`. -/
noncomputable def extractSetAt {q : ℕ} (A : IdealConvEcdsaAlgAdversary q) (x : ZMod n) :
    Finset (Fin q → ZMod n) :=
  open Classical in
  Finset.univ.filter fun rs => A.extract (x • gen) rs = x

/-- Conversion transcripts on which `A` forges without extraction for a fixed secret key `x`. -/
noncomputable def badSetAt {q : ℕ} (A : IdealConvEcdsaAlgAdversary q) (x : ZMod n) :
    Finset (Fin q → ZMod n) :=
  open Classical in
  Finset.univ.filter fun rs => A.forgesAt x rs ∧ A.extract (x • gen) rs ≠ x

/-- All pairs `(x, rs) ∈ ZMod n × (Fin q → ZMod n)` on which `A` forges. -/
noncomputable def forgePairSet {q : ℕ} (A : IdealConvEcdsaAlgAdversary q) :
    Finset (ZMod n × (Fin q → ZMod n)) :=
  open Classical in
  Finset.univ.filter fun xrs => A.forgesAt xrs.1 xrs.2

/-- All pairs `(x, rs) ∈ ZMod n × (Fin q → ZMod n)` on which the extractor recovers `x`. -/
noncomputable def extractPairSet {q : ℕ} (A : IdealConvEcdsaAlgAdversary q) :
    Finset (ZMod n × (Fin q → ZMod n)) :=
  open Classical in
  Finset.univ.filter fun xrs => A.extract (xrs.1 • gen) xrs.2 = xrs.1

/-- All pairs `(x, rs) ∈ ZMod n × (Fin q → ZMod n)` on which `A` forges without extraction. -/
noncomputable def badPairSet {q : ℕ} (A : IdealConvEcdsaAlgAdversary q) :
    Finset (ZMod n × (Fin q → ZMod n)) :=
  open Classical in
  Finset.univ.filter fun xrs => A.forgesAt xrs.1 xrs.2 ∧ A.extract (xrs.1 • gen) xrs.2 ≠ xrs.1

end IdealConvEcdsaAlgAdversary

/-- **Per-Key Exact Counting Bound for FPS20 Uncommitted Bitcoin ECDSA:**
For every secret key `x : ZMod n` and every adaptive `q`-query algebraic adversary
`A : IdealConvEcdsaAlgAdversary q`,
`n * (A.badSetAt x).card ≤ q * n ^ q` and
`n * (A.forgeSetAt x).card ≤ n * (A.extractSetAt x).card + q * n ^ q`. -/
theorem secp256k1_fps20_ecdsa_counting_at {q : ℕ}
    (A : IdealConvEcdsaAlgAdversary q) (x : ZMod n) :
    n * (A.badSetAt x).card ≤ q * n ^ q ∧
    n * (A.forgeSetAt x).card ≤ n * (A.extractSetAt x).card + q * n ^ q := by
  classical
  set Q : Subgroup := x • gen
  set z : ZMod n := A.msgHash Q
  let hitSet : Fin q → Finset (Fin q → ZMod n) := fun j =>
    Finset.univ.filter fun rs => rs j = A.coeffQ Q j rs * z * (A.coeffG Q j rs)⁻¹
  have hbad_sub : A.badSetAt x ⊆ (Finset.univ : Finset (Fin q)).biUnion hitSet := by
    intro rs hrs
    unfold IdealConvEcdsaAlgAdversary.badSetAt at hrs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrs
    rcases hrs with ⟨⟨j, hj_idx, _hr_ne, hs_ne, hRcase⟩, hne⟩
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
    simp only [hitSet, Finset.mem_filter, Finset.mem_univ, true_and]
    set R := A.commit Q j rs
    set a := A.coeffG Q j rs
    set b := A.coeffQ Q j rs
    set s := A.respond Q rs
    have hRep : AlgRep Q R a b := A.isAlg Q j rs
    have hExtractPos : ecdsaAgmExtract z (rs j) s a b = x → A.extract Q rs = x := by
      intro hEq
      unfold IdealConvEcdsaAlgAdversary.extract
      rw [hj_idx]
      dsimp only
      change (if ecdsaAgmExtract z (rs j) s a b • gen = Q
        then ecdsaAgmExtract z (rs j) s a b
        else ecdsaAgmExtract z (rs j) s (-a) (-b)) = x
      simp only [hEq, Q, ↓reduceIte]
    have hExtractNeg : ecdsaAgmExtract z (rs j) s (-a) (-b) = x → A.extract Q rs = x := by
      intro hEq
      unfold IdealConvEcdsaAlgAdversary.extract
      rw [hj_idx]
      dsimp only
      change (if ecdsaAgmExtract z (rs j) s a b • gen = Q
        then ecdsaAgmExtract z (rs j) s a b
        else ecdsaAgmExtract z (rs j) s (-a) (-b)) = x
      split_ifs with hchk
      · exact smul_gen_bijective.injective hchk
      · exact hEq
    have hbad_cond :
        (ecdsaVerifyPoint Q z (rs j) s = R ∧ rs j - b * s = 0) ∨
        (ecdsaVerifyPoint Q z (rs j) s = -R ∧ rs j + b * s = 0) := by
      rcases hRcase with hReq | hRneg
      · left
        refine ⟨hReq, ?_⟩
        by_contra hden
        have hEq : ecdsaAgmExtract z (rs j) s a b = x :=
          (secp256k1_fps20_ecdsa_extract rfl hs_ne hRep).1 hReq hden
        exact hne (hExtractPos hEq)
      · right
        refine ⟨hRneg, ?_⟩
        by_contra hden
        have hEq : ecdsaAgmExtract z (rs j) s (-a) (-b) = x := by
          have hExt := (secp256k1_fps20_ecdsa_extract rfl hs_ne hRep).2 hRneg hden
          unfold ecdsaAgmExtract
          have hrew : ((-a) * s - z) * (rs j - (-b) * s)⁻¹ = (-a * s - z) * (rs j + b * s)⁻¹ := by
            congr 1; ring
          rwa [hrew]
        exact hne (hExtractNeg hEq)
    exact ((secp256k1_fps20_ecdsa_bad_r_unique x z (A.msgHash_ne_zero Q) R a b hRep).1
      (rs j) s hs_ne hbad_cond).2
  have hhit_card : ∀ j : Fin q, n * (hitSet j).card ≤ n ^ q := fun j =>
    card_causal_hit_le j (fun rs => A.coeffQ Q j rs * z * (A.coeffG Q j rs)⁻¹) fun rs₁ rs₂ hlt => by
      have hc := A.causal Q j rs₁ rs₂ hlt
      rw [hc.2.1, hc.2.2]
  have hbad_le : n * (A.badSetAt x).card ≤ q * n ^ q := by
    calc n * (A.badSetAt x).card
        ≤ n * ((Finset.univ : Finset (Fin q)).biUnion hitSet).card :=
          Nat.mul_le_mul_left n (Finset.card_le_card hbad_sub)
      _ ≤ n * ∑ j : Fin q, (hitSet j).card :=
          Nat.mul_le_mul_left n Finset.card_biUnion_le
      _ = ∑ j : Fin q, n * (hitSet j).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _j : Fin q, n ^ q := Finset.sum_le_sum fun j _ => hhit_card j
      _ = q * n ^ q := by simp
  have hforge_sub : A.forgeSetAt x ⊆ A.extractSetAt x ∪ A.badSetAt x := by
    intro rs hrs
    unfold IdealConvEcdsaAlgAdversary.forgeSetAt at hrs
    unfold IdealConvEcdsaAlgAdversary.extractSetAt IdealConvEcdsaAlgAdversary.badSetAt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrs
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hExt : A.extract (x • gen) rs = x
    · left; exact hExt
    · right; exact ⟨hrs, hExt⟩
  have hforge_le : n * (A.forgeSetAt x).card ≤ n * (A.extractSetAt x).card + q * n ^ q := by
    have h1 : (A.forgeSetAt x).card ≤ (A.extractSetAt x).card + (A.badSetAt x).card :=
      (Finset.card_le_card hforge_sub).trans (Finset.card_union_le _ _)
    calc n * (A.forgeSetAt x).card
        ≤ n * ((A.extractSetAt x).card + (A.badSetAt x).card) := Nat.mul_le_mul_left n h1
      _ = n * (A.extractSetAt x).card + n * (A.badSetAt x).card := Nat.mul_add _ _ _
      _ ≤ n * (A.extractSetAt x).card + q * n ^ q := Nat.add_le_add_left hbad_le _
  exact ⟨hbad_le, hforge_le⟩

/-- **Tight FPS20 Advantage Bound for Standard Uncommitted Bitcoin ECDSA in the AGM + Ideal
Conversion Model (`q / n` Slack, Zero Rewinding):**
Over all `(x, rs) ∈ ZMod n × (Fin q → ZMod n)`:
1. Exact multiplication-only finite counting (holding for all `q ≥ 0`):
   `n * forgePairSet.card ≤ n * extractPairSet.card + q * n * n ^ q`.
2. Tight rational probability bound:
   $$\Pr_{x, rs}[\text{forge}] \le \Pr_{x, rs}[\text{extract } x] + \frac{q}{n}.$$ -/
theorem secp256k1_fps20_ecdsa_advantage_bound {q : ℕ}
    (A : IdealConvEcdsaAlgAdversary q) :
    n * A.forgePairSet.card ≤ n * A.extractPairSet.card + q * n * n ^ q ∧
    (A.forgePairSet.card : ℚ) / ((n : ℚ) * (n ^ q : ℚ)) ≤
      (A.extractPairSet.card : ℚ) / ((n : ℚ) * (n ^ q : ℚ)) + (q : ℚ) / (n : ℚ) := by
  classical
  have hforge_sum :
      A.forgePairSet.card = ∑ x : ZMod n, (A.forgeSetAt x).card := by
    unfold IdealConvEcdsaAlgAdversary.forgePairSet IdealConvEcdsaAlgAdversary.forgeSetAt
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
  have hextract_sum :
      A.extractPairSet.card = ∑ x : ZMod n, (A.extractSetAt x).card := by
    unfold IdealConvEcdsaAlgAdversary.extractPairSet IdealConvEcdsaAlgAdversary.extractSetAt
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
  have hnat : n * A.forgePairSet.card ≤ n * A.extractPairSet.card + q * n * n ^ q := by
    rw [hforge_sum, hextract_sum, Finset.mul_sum, Finset.mul_sum]
    calc ∑ x : ZMod n, n * (A.forgeSetAt x).card
        ≤ ∑ x : ZMod n, (n * (A.extractSetAt x).card + q * n ^ q) :=
          Finset.sum_le_sum fun x _ => (secp256k1_fps20_ecdsa_counting_at A x).2
      _ = (∑ x : ZMod n, n * (A.extractSetAt x).card) + ∑ _x : ZMod n, q * n ^ q :=
          Finset.sum_add_distrib
      _ = (∑ x : ZMod n, n * (A.extractSetAt x).card) + n * (q * n ^ q) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
      _ = (∑ x : ZMod n, n * (A.extractSetAt x).card) + q * n * n ^ q := by ring
  refine ⟨hnat, ?_⟩
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr n_prime.pos
  have hpow_pos : (0 : ℚ) < (n : ℚ) ^ q := pow_pos hn_pos q
  have hb_pos : (0 : ℚ) < (n : ℚ) * (n : ℚ) ^ q := mul_pos hn_pos hpow_pos
  have hcnt :
      (n : ℚ) * (A.forgePairSet.card : ℚ) ≤
        (n : ℚ) * (A.extractPairSet.card : ℚ) + (q : ℚ) * ((n : ℚ) * (n : ℚ) ^ q) := by
    have hnat' :
        n * A.forgePairSet.card ≤ n * A.extractPairSet.card + q * (n * n ^ q) := by
      simpa only [mul_assoc] using hnat
    exact_mod_cast hnat'
  simpa only [Nat.cast_pow] using rat_div_le_of_mul_le hn_pos hb_pos hcnt

/-! ## 4. Top-Edge Bitcoin Protocol Closure Summary -/

/-- **Top-Edge Bitcoin Protocol Closure Theorem:**
Combines all four exact protocol-layer results on Bitcoin's `secp256k1` (`y² = x³ + 7 (mod p)`):
1. Exact BIP-340 x-only even-`Y` `liftX` uniqueness (zero sign ambiguity),
2. Tight `qH / n` adaptive multi-signature (`qS > 0`) BIP-340 EUF-CMA AGM bound summed over all
   keys `x ≠ 0` and all valid signing transcript vectors,
3. Exact `qS / n` simulation-abort bound for zero-knowledge BIP-340 transcript simulation,
4. Tight `q / n` FPS20 uncommitted Bitcoin Legacy/SegWit ECDSA bound in the AGM + ideal
   conversion model (with `z = H(m) ≠ 0` chosen before nonce queries). -/
theorem protocol_top_edge_closed :
    (∀ {P₁ P₂ : Subgroup}, P₁ ≠ 0 → P₂ ≠ 0 → pointX P₁ = pointX P₂ →
      hasEvenY P₁ = true → hasEvenY P₂ = true → P₁ = P₂) ∧
    (∀ (qS qH : ℕ) (A : Bip340EufCmaAlgAdversary qS qH),
      let totalSpace : ℕ := (n - 1) * (n * ((n - 1) / 2)) ^ qS * n ^ qH
      (A.totalForgeCount : ℚ) / (totalSpace : ℚ) ≤
        (A.totalExtractCount : ℚ) / (totalSpace : ℚ) + (qH : ℚ) / (n : ℚ)) ∧
    (∀ (P : Subgroup) (qS : ℕ),
      ((simBadVecSet P qS).card : ℚ) / (((n ^ 2) ^ qS : ℕ) : ℚ) ≤ (qS : ℚ) / (n : ℚ)) ∧
    (∀ (q : ℕ) (A : IdealConvEcdsaAlgAdversary q),
      (A.forgePairSet.card : ℚ) / ((n : ℚ) * (n ^ q : ℚ)) ≤
        (A.extractPairSet.card : ℚ) / ((n : ℚ) * (n ^ q : ℚ)) + (q : ℚ) / (n : ℚ)) :=
  ⟨fun h₁ h₂ hX hE₁ hE₂ => liftX_unique h₁ h₂ hX hE₁ hE₂,
   fun _ _ A => (secp256k1_agm_bip340_euf_cma_total_advantage_bound A).2,
   fun P qS => (bip340_sim_abort_bound P qS).2,
   fun _ A => (secp256k1_fps20_ecdsa_advantage_bound A).2⟩

private theorem pow255_lt_n : 2 ^ 255 < n := by decide

/-- Concrete `secp256k1` Taproot keyspace lower bound: there are strictly more than `2 ^ 254`
distinct valid BIP-340 x-only even-`Y` public keys on `secp256k1`. -/
theorem secp256k1_evenY_card_gt : 2 ^ 254 < evenYPointSet.card := by
  rw [card_evenYPointSet]
  have h : 2 ^ 254 < (n - 1) / 2 := by decide
  exact h

/-- Concrete `secp256k1` query-slack bound: for any query budget `q ≤ 2 ^ 128`, the exact
`q / n` AGM reduction slack is strictly less than `2⁻¹²⁷`. -/
theorem secp256k1_slack_lt_inv_pow127 {q : ℕ} (hq : q ≤ 2 ^ 128) :
    (q : ℚ) / (n : ℚ) < 1 / (2 ^ 127 : ℚ) := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr n_prime.pos
  have h2_pos : (0 : ℚ) < (2 ^ 127 : ℚ) := by positivity
  rw [div_lt_div_iff₀ hn_pos h2_pos, one_mul]
  have hnat : q * 2 ^ 127 < n := by
    calc q * 2 ^ 127 ≤ 2 ^ 128 * 2 ^ 127 := Nat.mul_le_mul_right _ hq
      _ = 2 ^ 255 := by norm_num
      _ < n := pow255_lt_n
  exact_mod_cast hnat

/-- Concrete `secp256k1` signing-programming collision bound: for `qS ≤ 2 ^ 64` signing queries
and `qH ≤ 2 ^ 64` random-oracle hash queries, `2 * qS * qH / n < 2⁻¹²⁶`. -/
theorem secp256k1_collision_slack_lt_inv_pow126 {qS qH : ℕ}
    (hqS : qS ≤ 2 ^ 64) (hqH : qH ≤ 2 ^ 64) :
    (2 * (qS : ℚ) * (qH : ℚ)) / (n : ℚ) < 1 / (2 ^ 126 : ℚ) := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr n_prime.pos
  have h2_pos : (0 : ℚ) < (2 ^ 126 : ℚ) := by positivity
  rw [div_lt_div_iff₀ hn_pos h2_pos, one_mul]
  have hnat : 2 * qS * qH * 2 ^ 126 < n := by
    calc 2 * qS * qH * 2 ^ 126
        ≤ 2 * 2 ^ 64 * 2 ^ 64 * 2 ^ 126 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hqS) hqH)
      _ = 2 ^ 255 := by norm_num
      _ < n := pow255_lt_n
  exact_mod_cast hnat

/-- **Concrete `Secp256k1.n` Top-Edge Protocol Numerical Instantiation:**
Instantiates all four protocol-layer reductions on Bitcoin's exact 256-bit group order
`Secp256k1.n > 2 ^ 255`, sealing both Bitcoin signature schemes directly into `secp256k1` ECDLP:
1. Over `2 ^ 254` valid BIP-340 x-only Taproot public keys (`evenYPointSet.card > 2 ^ 254`).
2. **BIP-340 Taproot Schnorr EUF-CMA** (`qH ≤ 2 ^ 128`, any `qS`):
   `forgeProb < extractProb + 2⁻¹²⁷`.
3. **BIP-340 Zero-Knowledge Signing Simulation** (`qS ≤ 2 ^ 128` abort `< 2⁻¹²⁷`, and for
   `qS, qH ≤ 2 ^ 64`, RO programming collision `< 2⁻¹²⁶`).
4. **Legacy / SegWit Uncommitted ECDSA (FPS20)** (`q ≤ 2 ^ 128`):
   `forgeProb < extractProb + 2⁻¹²⁷`. -/
theorem secp256k1_protocol_concrete_bounds :
    2 ^ 254 < evenYPointSet.card ∧
    (∀ (qS qH : ℕ) (_hqH : qH ≤ 2 ^ 128) (A : Bip340EufCmaAlgAdversary qS qH),
      let totalSpace : ℕ := (n - 1) * (n * ((n - 1) / 2)) ^ qS * n ^ qH
      (A.totalForgeCount : ℚ) / (totalSpace : ℚ) <
        (A.totalExtractCount : ℚ) / (totalSpace : ℚ) + 1 / (2 ^ 127 : ℚ)) ∧
    (∀ (P : Subgroup) (qS : ℕ) (_hqS : qS ≤ 2 ^ 128),
      ((simBadVecSet P qS).card : ℚ) / (((n ^ 2) ^ qS : ℕ) : ℚ) < 1 / (2 ^ 127 : ℚ)) ∧
    (∀ (qS qH : ℕ) (_hqS : qS ≤ 2 ^ 64) (_hqH : qH ≤ 2 ^ 64)
        (P : Subgroup) (rs : Fin qH → ZMod p),
      ((simCollisionVecSet P qS rs).card : ℚ) / (((n ^ 2) ^ qS : ℕ) : ℚ) <
        1 / (2 ^ 126 : ℚ)) ∧
    (∀ (q : ℕ) (_hq : q ≤ 2 ^ 128) (A : IdealConvEcdsaAlgAdversary q),
      (A.forgePairSet.card : ℚ) / ((n : ℚ) * (n ^ q : ℚ)) <
        (A.extractPairSet.card : ℚ) / ((n : ℚ) * (n ^ q : ℚ)) + 1 / (2 ^ 127 : ℚ)) := by
  refine ⟨secp256k1_evenY_card_gt, ?_, ?_, ?_, ?_⟩
  · intro qS qH hqH A totalSpace
    have h1 := (secp256k1_agm_bip340_euf_cma_total_advantage_bound A).2
    have h2 := secp256k1_slack_lt_inv_pow127 hqH
    linarith
  · intro P qS hqS
    exact lt_of_le_of_lt (bip340_sim_abort_bound P qS).2 (secp256k1_slack_lt_inv_pow127 hqS)
  · intro qS qH hqS hqH P rs
    exact lt_of_le_of_lt (bip340_sim_programming_collision_bound P qS rs).2
      (secp256k1_collision_slack_lt_inv_pow126 hqS hqH)
  · intro q hq A
    have h1 := (secp256k1_fps20_ecdsa_advantage_bound A).2
    have h2 := secp256k1_slack_lt_inv_pow127 hq
    linarith

end RhoFloor.ProtocolBIP340
