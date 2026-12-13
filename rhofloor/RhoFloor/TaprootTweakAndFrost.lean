module

public import RhoFloor.MultiSigTaproot
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Top Edge (Bitcoin Taproot Key-Tweaking & Threshold Signing): `BIP-341` TapTweak & `FROST` (`RFC 9591`)

This module completes Bitcoin's real-world Taproot signature protocol stack on `Secp256k1.Subgroup`
above `RhoFloor.MultiSigTaproot`, formalizing **`BIP-341` Taproot key tweaking**, **Shamir secret
sharing with information-theoretic `(t - 1)`-privacy and Feldman VSS**, and **`FROST` (`RFC 9591`)
`t`-of-`m` threshold Schnorr**:

1. **Exact `BIP-341` Taproot Key Tweaking, Unhashed-Tweak Malleability, & Zero-`qT`-Loss AGM Reduction:**
   * Exact key-tweaking definitions `tapTweakPubKey P t := evenYRep P + t • gen` and
     `tapTweakSecKey x t := evenYSign (x • gen) * x + t`, discrete-log consistency
     (`tapTweakPubKey_eq_smul`), and honest BIP-341 key-path completeness
     (`bip341_keypath_completeness`).
   * Explicit **unhashed-tweak commitment-binding attack** (`bip341_unhashed_tweak_cancel_witness`,
     `bip341_unhashed_tweak_exists_collision`, `bip341_unhashed_tweak_key_replace`): if a tweak `t`
     is not cryptographically bound to the internal key `P` via `H_TapTweak(P || m)`, distinct pairs
     `(P₁, t₁) ≠ (P₂, t₂)` produce the exact same Taproot output key `Q`, breaking Taproot
     script-tree commitment binding.
   * **Tight Zero-Rewinding Key-Only (`qS = 0`, `UF-KOA`) `BIP-341` Related-Key / TapTweak AGM Reduction**
     (`TapTweakAlgAdversary qT qH`, `secp256k1_bip341_taptweak_extract`,
     `secp256k1_bip341_taptweak_counting_at`, `secp256k1_bip341_taptweak_agm_bound`):
     in the key-only (`qS = 0`) AGM + ROM model, across ANY `qT` tweaked output keys
     `Q_i = tapTweakPubKey P (ts i)` (even for arbitrary public-key-dependent tweaks `tsOf P`,
     modeling `H_TapTweak(P || root_i)`), the coefficient of `P` in `evenYRep Q_i` is
     `evenYSign Q_i * evenYSign P ∈ {1, -1}` (always nonzero!), giving exact security loss
     **`qH / n`** with **zero `qT` loss** (note: `EUF-CMA` with `qS > 0` signing queries across
     tweaked keys incurs additional `qS`-dependent simulation/programming slack):
     $$\Pr[\text{TapTweak UF-KOA forge across } q_T \text{ tweaked keys}] \le \Pr[\text{extract } x] + \frac{q_H}{n}.$$

2. **Exact Shamir Secret Sharing, Perfect `(t - 1)`-Privacy, & Feldman VSS over `ZMod Secp256k1.n`:**
   * Lagrange basis polynomials `lagrangeBasis` and evaluation coefficients at `0` `lagrangeAtZero`,
     with exact reconstruction (`shamir_reconstruct`, `shamir_reconstruct_indexed`) for every
     polynomial `f : (ZMod n)[X]` of `natDegree < t` and every `t`-element subset `S`.
   * **Information-Theoretic `(t - 1)`-Privacy** (`shamir_unique_poly`, `shamir_privacy_bijection`,
     `shamir_privacy_card_eq`): for every `(t - 1)`-subset `C` with `0 ∉ C`, every share vector
     `vals : C → ZMod n`, and every candidate secret `x : ZMod n`, there is **uniquely `1`**
     degree-`< t` polynomial consistent with `(x, vals)` (uniform `1 / n` posterior over secrets).
   * **Feldman Verifiable Secret Sharing (`vssCommit`, `vssEvalCommit`)**: exact share verification
     completeness (`feldman_vss_complete`) and Lagrange reconstruction in the exponent
     (`feldman_vss_lagrange_in_exponent`).

3. **`FROST` (`RFC 9591`) `t`-of-`m` Threshold Schnorr Completeness & `(t - 1)`-Corruption AGM Reduction:**
   * Two-round `FROST` signing (`frostNonceCommitment`, `frostGroupCommitment`, `frostPartialSig`,
     `frostAggregateSig`), partial-signature verification against Feldman VSS shares
     (`frost_partial_sig_verify`), and exact **`frost_completeness`**: aggregating `t` partial
     signatures produces a standard single-key `Bip340Verify (evenYRep P) r z c` signature —
     100% indistinguishable on-chain from single-signer Taproot `BIP-340` and `MuSig2` spends.
   * **Zero-Knowledge Simulated Feldman VSS in the Exponent (`frostSimVssCommit`)**: given ONLY the
     public challenge `P = x • gen` and arbitrary corrupted shares `shares : C → ZMod n`, constructs
     all `t` Feldman VSS commitments in the exponent with `C_0 = P` (`frostSimVssCommit_zero`),
     **exact `0`-distance equality** with real Feldman VSS commitments for the unique polynomial `f`
     (`frostSimVssCommit_eq_real`), and explicit `{gen, P}` algebraic representations
     (`frostSimVssCommit_algRep`).
   * **Tight `(t - 1)`-Corruption `FROST` Key-Only AGM Reduction**
     (`FrostCorruptionAlgAdversary t qH`, `secp256k1_frost_corruption_extract`,
     `secp256k1_frost_corruption_counting_at`, `secp256k1_frost_corruption_agm_bound`):
     links the adversary's forgery probability in the **real Shamir + Feldman VSS key-generation
     game** directly to a standalone zero-knowledge ECDLP extractor (which receives ONLY `P = x • gen`
     and uniform dummy shares), with zero statistical error and zero `t` loss:
     $$\Pr_{\text{real VSS}}[\text{FROST } (t-1)\text{-corruption forge}]
       \le \Pr_{\text{sim}}[\text{extract } x] + \frac{q_H}{n}.$$
   * *Model scope:* `secp256k1_frost_corruption_agm_bound` models static `(t - 1)`-corruption
     key-only (`qS = 0`) algebraic adversaries given corrupted shares and all Feldman VSS commitments
     in the AGM + ROM. Proving full concurrent interactive multi-session threshold signing security
     of `FROST` (defeating parallel ROS/Wagner attacks across concurrent signing sessions)
     additionally requires two-nonce binding under the Algebraic One-More Discrete Logarithm (AOMDL)
     assumption (Komlo–Goldberg, SAC 2020; Bellare–Crites–Komlo–Mallikarjun–Tessaro, CRYPTO 2022).

4. **Concrete `Secp256k1.n` Closure (`secp256k1_taproot_frost_concrete_bounds`):**
   * Both key-only (`qS = 0`) `BIP-341` TapTweak (any `qT`, `qH ≤ 2¹²⁸`) and key-only (`qS = 0`)
     `FROST` `(t - 1)`-corruption (`1 ≤ t ≤ n` for non-vacuous inhabitance of `corrupted : Finset (ZMod n)`
     with `0 ∉ corrupted`, `qH ≤ 2¹²⁸`) achieve exact AGM reduction slack **`< 2⁻¹²⁷`** on `Secp256k1.n`. -/

@[expose] public section

namespace RhoFloor.TaprootTweakAndFrost

open RhoFloor.Secp256k1
open RhoFloor.AlgebraicGroupModel
open RhoFloor.ProtocolBIP340
open RhoFloor.MultiSigTaproot
open Polynomial

/-! ## Private Arithmetic, Fintype & Causality-Counting Helpers -/

private theorem two_lt_n : 2 < n := by decide

private theorem evenYSign_ne_zero (P : Subgroup) : evenYSign P ≠ 0 := by
  intro h0
  have h1 := evenYSign_mul_self P
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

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

private theorem card_filter_eq_of_equiv_pred {α β : Type*}
    {instA : Fintype α} {instB : Fintype β}
    (P : α → Prop) (Q : β → Prop)
    {dP : DecidablePred P} {dQ : DecidablePred Q}
    (e : α ≃ β) (hiff : ∀ a : α, P a ↔ Q (e a)) :
    (@Finset.filter α P dP (@Finset.univ α instA)).card =
      (@Finset.filter β Q dQ (@Finset.univ β instB)).card := by
  let _ : Fintype α := instA
  let _ : Fintype β := instB
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr
    { toFun := fun a => ⟨e a.1, (hiff a.1).mp a.2⟩
      invFun := fun b =>
        ⟨e.symm b.1, (hiff (e.symm b.1)).mpr (by rw [e.apply_symm_apply]; exact b.2)⟩
      left_inv := fun a => Subtype.ext (e.symm_apply_apply a.1)
      right_inv := fun b => Subtype.ext (e.apply_symm_apply b.1) }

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

private theorem natDegree_lt_of_degree_lt {f : (ZMod n)[X]} {t : ℕ}
    (ht : 1 ≤ t) (hdeg : f.degree < (t : WithBot ℕ)) : f.natDegree < t := by
  by_cases hf : f = 0
  · subst hf
    simp only [Polynomial.natDegree_zero]
    omega
  · rw [Polynomial.degree_eq_natDegree hf] at hdeg
    exact WithBot.coe_lt_coe.mp hdeg

/-! ## 1. Exact `BIP-341` Taproot Key Tweaking, Unhashed-Tweak Attack, & Tight AGM Reduction -/

/-! ### 1a. `BIP-341` Key Tweaking & Key-Path Completeness -/

/-- **BIP-341 Taproot Public-Key Tweaking:**
Normalizes the internal key `P` to its even-`Y` representative `evenYRep P` and adds `t • gen`,
yielding the Taproot output key `Q = evenYRep P + t • gen`. -/
def tapTweakPubKey (P : Subgroup) (t : ZMod n) : Subgroup :=
  evenYRep P + t • gen

/-- **BIP-341 Taproot Secret-Key Tweaking:**
Normalizes the internal secret `x` by `evenYSign (x • gen)` and adds the tweak scalar `t`. -/
def tapTweakSecKey (x t : ZMod n) : ZMod n :=
  evenYSign (x • gen) * x + t

/-- **BIP-341 Discrete-Log Consistency:**
For every internal secret `x : ZMod n` and tweak `t : ZMod n`, tweaking the public key `x • gen`
matches scalar multiplication by the tweaked secret key `tapTweakSecKey x t`. -/
theorem tapTweakPubKey_eq_smul (x t : ZMod n) :
    tapTweakPubKey (x • gen) t = (tapTweakSecKey x t) • gen := by
  unfold tapTweakPubKey tapTweakSecKey
  rw [evenYRep_eq_sign_smul, smul_smul, add_smul]

/-- Algebraic representation of `tapTweakPubKey P t` relative to `{gen, P}`:
`tapTweakPubKey P t = t • gen + evenYSign P • P`. -/
theorem tapTweakPubKey_algRep (P : Subgroup) (t : ZMod n) :
    AlgRep P (tapTweakPubKey P t) t (evenYSign P) := by
  unfold AlgRep tapTweakPubKey
  rw [evenYRep_eq_sign_smul, add_comm]

/-- Algebraic representation of the even-`Y` normalized Taproot output key `evenYRep (tapTweakPubKey P t)`
relative to `{gen, P}`: its `P`-coefficient is `evenYSign Q * evenYSign P ∈ {1, -1}` (always nonzero). -/
theorem evenYRep_tapTweakPubKey_algRep (P : Subgroup) (t : ZMod n) :
    let Q := tapTweakPubKey P t
    AlgRep P (evenYRep Q) (evenYSign Q * t) (evenYSign Q * evenYSign P) ∧
    evenYSign Q * evenYSign P ≠ 0 := by
  intro Q
  refine ⟨?_, mul_ne_zero (evenYSign_ne_zero Q) (evenYSign_ne_zero P)⟩
  unfold AlgRep
  rw [evenYRep_eq_sign_smul]
  have hQ : Q = t • gen + evenYSign P • P := tapTweakPubKey_algRep P t
  calc evenYSign Q • Q
      = evenYSign Q • (t • gen + evenYSign P • P) := congrArg (evenYSign Q • ·) hQ
    _ = (evenYSign Q * t) • gen + (evenYSign Q * evenYSign P) • P := by
        rw [smul_add, smul_smul, smul_smul]

/-- **Exact `BIP-341` Taproot Key-Path Spending Completeness:**
For any internal secret `x`, tweak `t`, nonce `k ≠ 0`, and challenge `c`: whenever the tweaked
Taproot output key `Q := tapTweakPubKey (x • gen) t` is nonzero, signing with the tweaked secret
`x_q := tapTweakSecKey x t` (normalized by `evenYSign Q`) yields a valid BIP-340 signature passing
`Bip340Verify (evenYRep Q) r s c` unconditionally. -/
theorem bip341_keypath_completeness (x t k c : ZMod n)
    (hQ_ne : tapTweakPubKey (x • gen) t ≠ 0) (hk : k ≠ 0)
    (r : ZMod p) (hr : pointX (evenYRep (k • gen)) = some r) :
    let Q := tapTweakPubKey (x • gen) t
    let x_q := tapTweakSecKey x t
    let d := evenYSign Q * x_q
    let k' := evenYSign (k • gen) * k
    let s := k' + c * d
    Bip340Verify (evenYRep Q) r s c := by
  intro Q x_q d k' s
  have hQ_eq : Q = x_q • gen := tapTweakPubKey_eq_smul x t
  have hx_q_ne : x_q ≠ 0 := by
    intro h0
    apply hQ_ne
    change Q = 0
    rw [hQ_eq, h0, zero_smul]
  have hBip := bip340_completeness x_q k c hx_q_ne hk r hr
  simpa only [Q, x_q, d, k', s, hQ_eq] using hBip

/-! ### 1b. Unhashed-Tweak Commitment-Binding / Cancellation Attack Witnesses -/

/-- **Explicit `BIP-341` Unhashed-Tweak Commitment-Cancel Witness:**
If the tweak `t` is not cryptographically bound to the internal key `P` via `H_TapTweak(P || m)`,
then for any even-`Y` internal key `P₁`, tweak `t₁`, and nonzero shift `δ ≠ 0` such that
`P₂ := P₁ + δ • gen` also has even `Y`, setting `t₂ := t₁ - δ` produces a strictly distinct pair
`(P₁, t₁) ≠ (P₂, t₂)` that maps to the **exact same Taproot output key `Q`**. -/
theorem bip341_unhashed_tweak_cancel_witness
    (P₁ : Subgroup) (t₁ δ : ZMod n)
    (hE₁ : hasEvenY P₁ = true) (hδ : δ ≠ 0)
    (hE₂ : hasEvenY (P₁ + δ • gen) = true) :
    let P₂ := P₁ + δ • gen
    let t₂ := t₁ - δ
    P₁ ≠ P₂ ∧ t₁ ≠ t₂ ∧ (P₁, t₁) ≠ (P₂, t₂) ∧
    tapTweakPubKey P₁ t₁ = tapTweakPubKey P₂ t₂ := by
  intro P₂ t₂
  have hP_ne : P₁ ≠ P₂ := by
    intro heq
    have h0 : δ • gen = 0 := by
      have hsub := congrArg (fun Q : Subgroup => Q - P₁) heq.symm
      dsimp only [P₂] at hsub
      simpa only [add_sub_cancel_left, sub_self] using hsub
    rcases smul_eq_zero.mp h0 with hδ0 | hg0
    · exact hδ hδ0
    · exact gen_ne_zero hg0
  have ht_ne : t₁ ≠ t₂ := by
    intro heq
    apply hδ
    linear_combination heq
  have hpair_ne : (P₁, t₁) ≠ (P₂, t₂) := fun h => hP_ne (congrArg Prod.fst h)
  have hQ_eq : tapTweakPubKey P₁ t₁ = tapTweakPubKey P₂ t₂ := by
    dsimp only [P₂, t₂]
    unfold tapTweakPubKey evenYRep
    simp only [hE₁, hE₂, ↓reduceIte]
    rw [sub_smul]
    abel
  exact ⟨hP_ne, ht_ne, hpair_ne, hQ_eq⟩

/-- **Unconditional Existence of Distinct Unhashed-Tweak Openings on `Secp256k1`:**
Because `Secp256k1` has more than `2 ^ 254` even-`Y` points, for **EVERY** even-`Y` internal key
`P₁` and **EVERY** tweak `t₁ : ZMod n`, there exists a distinct even-`Y` internal key `P₂ ≠ P₁`
and distinct tweak `t₂ ≠ t₁` producing the exact same Taproot output key `Q`. -/
theorem bip341_unhashed_tweak_exists_collision
    (P₁ : Subgroup) (t₁ : ZMod n) (hE₁ : hasEvenY P₁ = true) :
    ∃ (P₂ : Subgroup) (t₂ : ZMod n),
      hasEvenY P₂ = true ∧ P₁ ≠ P₂ ∧ t₁ ≠ t₂ ∧ (P₁, t₁) ≠ (P₂, t₂) ∧
      tapTweakPubKey P₁ t₁ = tapTweakPubKey P₂ t₂ := by
  classical
  have hcard_gt : 1 < evenYPointSet.card := by
    have hgt := secp256k1_evenY_card_gt
    omega
  have hmem₁ : P₁ ∈ evenYPointSet := by
    simp only [evenYPointSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hE₁
  have herase_pos : 0 < (evenYPointSet.erase P₁).card := by
    rw [Finset.card_erase_of_mem hmem₁]
    omega
  obtain ⟨P₂, hP₂⟩ := Finset.card_pos.mp herase_pos
  have hP₂_ne : P₂ ≠ P₁ := Finset.ne_of_mem_erase hP₂
  have hE₂ : hasEvenY P₂ = true := by
    have hmem₂ := Finset.mem_of_mem_erase hP₂
    simp only [evenYPointSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem₂
    exact hmem₂
  let δ : ZMod n := scalarEquiv.symm (P₂ - P₁)
  have hδ_smul : δ • gen = P₂ - P₁ := scalarEquiv.apply_symm_apply (P₂ - P₁)
  have hP₂_eq : P₁ + δ • gen = P₂ := by
    rw [hδ_smul, add_sub_cancel]
  have hδ_ne : δ ≠ 0 := by
    intro h0
    apply hP₂_ne
    rw [← hP₂_eq, h0, zero_smul, add_zero]
  have hE₂' : hasEvenY (P₁ + δ • gen) = true := by rwa [hP₂_eq]
  have hw := bip341_unhashed_tweak_cancel_witness P₁ t₁ δ hE₁ hδ_ne hE₂'
  refine ⟨P₂, t₁ - δ, hE₂, ?_, hw.2.1, ?_, ?_⟩
  · simpa only [hP₂_eq] using hw.1
  · simpa only [hP₂_eq] using hw.2.2.1
  · simpa only [hP₂_eq] using hw.2.2.2

/-- **Unhashed-Tweak Arbitrary-Key Override Witness:**
If an attacker knows `x` (or obtains an unhashed tweak `t := x' - evenYSign (x • gen) * x`), the
output key becomes an arbitrary chosen `x' • gen`, passing BIP-340 verification under `x'`. -/
theorem bip341_unhashed_tweak_key_replace (x x' k c : ZMod n) (hx' : x' ≠ 0) (hk : k ≠ 0) :
    let t := x' - evenYSign (x • gen) * x
    let Q := tapTweakPubKey (x • gen) t
    let R := evenYRep (k • gen)
    let s := evenYSign (k • gen) * k + c * (evenYSign (x' • gen) * x')
    Q = x' • gen ∧
    ∃ r : ZMod p, pointX R = some r ∧ Bip340Verify (evenYRep Q) r s c := by
  intro t Q R s
  have hQ_eq : Q = x' • gen := by
    dsimp only [Q, t]
    rw [tapTweakPubKey_eq_smul]
    unfold tapTweakSecKey
    rw [add_sub_cancel]
  have hk_ne : k • gen ≠ 0 := by
    intro h0
    rcases smul_eq_zero.mp h0 with hk0 | hg0
    · exact hk hk0
    · exact gen_ne_zero hg0
  rcases exists_pointX_of_ne_zero (evenYRep_ne_zero hk_ne) with ⟨r, hr⟩
  refine ⟨hQ_eq, r, hr, ?_⟩
  rw [hQ_eq]
  exact bip340_completeness x' k c hx' hk r hr

/-! ### 1c. Tight Zero-Rewinding `BIP-341` TapTweak AGM Security Reduction (Zero `qT` Loss!) -/

/-- Multi-input TapTweak basis collapse: any algebraic commitment over
`{gen, P, tapTweakPubKey P (ts 0), …, tapTweakPubKey P (ts (qT - 1))}` collapses directly into
an `AlgRep P` representation over `{gen, P}` with zero extra loss. -/
theorem tapTweak_basis_collapse {qT : ℕ} {P R : Subgroup}
    {ts : Fin qT → ZMod n} {a₀ b₀ : ZMod n} {γ : Fin qT → ZMod n}
    (hRep : R = a₀ • gen + b₀ • P + ∑ i : Fin qT, γ i • tapTweakPubKey P (ts i)) :
    AlgRep P R (a₀ + ∑ i : Fin qT, γ i * ts i) (b₀ + ∑ i : Fin qT, γ i * evenYSign P) := by
  unfold AlgRep
  rw [hRep, add_smul, add_smul, Finset.sum_smul, Finset.sum_smul]
  have hsum :
      (∑ i : Fin qT, γ i • tapTweakPubKey P (ts i)) =
        (∑ i : Fin qT, (γ i * ts i) • gen) + (∑ i : Fin qT, (γ i * evenYSign P) • P) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tapTweakPubKey_algRep P (ts i), smul_add, smul_smul, smul_smul]
  rw [hsum]
  abel

/-- Explicit zero-rewinding AGM discrete-log extractor for `BIP-341` TapTweak forgeries. -/
def tapTweakAgmExtract (t sgnP sgnQ a b sgnR c s : ZMod n) : ZMod n :=
  (s - sgnR * a - c * sgnQ * t) * (c * sgnQ * sgnP + sgnR * b)⁻¹

/-- **Tight Zero-Rewinding `BIP-341` TapTweak AGM Extraction (`Secp256k1`):**
Given internal key `P = x • gen`, ANY tweak `t : ZMod n`, output key `Q = tapTweakPubKey P t`,
algebraic nonce commitment `R = a • gen + b • P` (`R ≠ 0`, `pointX R = some r`), and a valid
BIP-340 signature `Bip340Verify (evenYRep Q) r s c`:
whenever `c * evenYSign Q * evenYSign P + evenYSign R * b ≠ 0`, `tapTweakAgmExtract` recovers the
exact internal secret key `x` in a **single algebraic division** with **zero rewinding**. -/
theorem secp256k1_bip341_taptweak_extract
    {x t a b c s : ZMod n} {R : Subgroup}
    (hR : AlgRep (x • gen) R a b)
    (hR_ne : R ≠ 0) {r : ZMod p} (hXR : pointX R = some r)
    (hVer : Bip340Verify (evenYRep (tapTweakPubKey (x • gen) t)) r s c)
    (hden : c * evenYSign (tapTweakPubKey (x • gen) t) * evenYSign (x • gen) +
      evenYSign R * b ≠ 0) :
    tapTweakAgmExtract t (evenYSign (x • gen)) (evenYSign (tapTweakPubKey (x • gen) t))
      a b (evenYSign R) c s = x := by
  exact secp256k1_musig2_keyagg_extract (tapTweakPubKey_algRep (x • gen) t) hR hR_ne hXR hVer hden

/-- **Adaptive `BIP-341` TapTweak Algebraic Adversary (`qT` Tweaked Keys, `qH` Hash Queries):**
Attacking internal key `P = x • gen`, the adversary receives `qT` Taproot tweaks `ts : Fin qT → ZMod n`
(defining output keys `Q_i = tapTweakPubKey P (ts i)`), makes `qH` causal adaptive BIP-340 hash
queries `(idx_j, R_j)` committing to tweak index `idx_j` and algebraic nonce `R_j = a_j • gen + b_j • P`
before seeing challenge `cs j`, and outputs a forgery index `j*` and scalar `s*`. -/
structure TapTweakAlgAdversary (qT qH : ℕ) where
  queryTweakIdx : Subgroup → (Fin qT → ZMod n) → Fin qH → (Fin qH → ZMod n) → Option (Fin qT)
  commit : Subgroup → (Fin qT → ZMod n) → Fin qH → (Fin qH → ZMod n) → Subgroup
  coeffG : Subgroup → (Fin qT → ZMod n) → Fin qH → (Fin qH → ZMod n) → ZMod n
  coeffP : Subgroup → (Fin qT → ZMod n) → Fin qH → (Fin qH → ZMod n) → ZMod n
  /-- Causality: hash query `j` depends only on `(P, ts)` and strictly earlier challenges `i < j`. -/
  causal : ∀ (P : Subgroup) (ts : Fin qT → ZMod n) (j : Fin qH) (cs₁ cs₂ : Fin qH → ZMod n),
    (∀ i : Fin qH, i.val < j.val → cs₁ i = cs₂ i) →
    queryTweakIdx P ts j cs₁ = queryTweakIdx P ts j cs₂ ∧
    commit P ts j cs₁ = commit P ts j cs₂ ∧
    coeffG P ts j cs₁ = coeffG P ts j cs₂ ∧
    coeffP P ts j cs₁ = coeffP P ts j cs₂
  /-- Algebraic validity of every nonce commitment relative to `{gen, P}`. -/
  isAlg : ∀ (P : Subgroup) (ts : Fin qT → ZMod n) (j : Fin qH) (cs : Fin qH → ZMod n),
    AlgRep P (commit P ts j cs) (coeffG P ts j cs) (coeffP P ts j cs)
  /-- Chosen forgery hash-query index (or `none` to abort). -/
  chooseHashIdx : Subgroup → (Fin qT → ZMod n) → (Fin qH → ZMod n) → Option (Fin qH)
  /-- Final BIP-340 forgery response scalar `s*`. -/
  respond : Subgroup → (Fin qT → ZMod n) → (Fin qH → ZMod n) → ZMod n

namespace TapTweakAlgAdversary

/-- Event that `A` produces a valid BIP-340 forgery under ANY of the `qT` tweaked Taproot output
keys `evenYRep (tapTweakPubKey (x • gen) (ts idx))`. -/
def forgesAt {qT qH : ℕ} (A : TapTweakAlgAdversary qT qH)
    (x : ZMod n) (ts : Fin qT → ZMod n) (cs : Fin qH → ZMod n) : Prop :=
  let P := x • gen
  ∃ (j : Fin qH) (idx : Fin qT) (r : ZMod p),
    A.chooseHashIdx P ts cs = some j ∧
    A.queryTweakIdx P ts j cs = some idx ∧
    A.commit P ts j cs ≠ 0 ∧
    pointX (A.commit P ts j cs) = some r ∧
    Bip340Verify (evenYRep (tapTweakPubKey P (ts idx))) r (A.respond P ts cs) (cs j)

/-- **Zero-Rewinding `BIP-341` TapTweak AGM Extractor:**
Uses ONLY the public internal key `P = x • gen` (never `x`), tweak vector `ts`, and hash challenges `cs`. -/
def extract {qT qH : ℕ} (A : TapTweakAlgAdversary qT qH)
    (P : Subgroup) (ts : Fin qT → ZMod n) (cs : Fin qH → ZMod n) : ZMod n :=
  match A.chooseHashIdx P ts cs with
  | none => 0
  | some j =>
    match A.queryTweakIdx P ts j cs with
    | none => 0
    | some idx =>
      let Q := tapTweakPubKey P (ts idx)
      let R := A.commit P ts j cs
      tapTweakAgmExtract (ts idx) (evenYSign P) (evenYSign Q)
        (A.coeffG P ts j cs) (A.coeffP P ts j cs) (evenYSign R)
        (cs j) (A.respond P ts cs)

/-- Challenge transcripts `cs` on which `A` forges for fixed `(x, ts)`. -/
noncomputable def forgeSetAt {qT qH : ℕ} (A : TapTweakAlgAdversary qT qH)
    (x : ZMod n) (ts : Fin qT → ZMod n) : Finset (Fin qH → ZMod n) :=
  open Classical in
  Finset.univ.filter fun cs => A.forgesAt x ts cs

/-- Challenge transcripts `cs` on which `A.extract` recovers `x` for fixed `(x, ts)`. -/
noncomputable def extractSetAt {qT qH : ℕ} (A : TapTweakAlgAdversary qT qH)
    (x : ZMod n) (ts : Fin qT → ZMod n) : Finset (Fin qH → ZMod n) :=
  open Classical in
  Finset.univ.filter fun cs => A.extract (x • gen) ts cs = x

/-- Challenge transcripts `cs` on which `A` forges without extraction for fixed `(x, ts)`. -/
noncomputable def badSetAt {qT qH : ℕ} (A : TapTweakAlgAdversary qT qH)
    (x : ZMod n) (ts : Fin qT → ZMod n) : Finset (Fin qH → ZMod n) :=
  open Classical in
  Finset.univ.filter fun cs => A.forgesAt x ts cs ∧ A.extract (x • gen) ts cs ≠ x

/-- Full-space forging pairs `(x ≠ 0, cs)` for any public-key-dependent tweak assignment
`tsOf : Subgroup → Fin qT → ZMod n` (modeling e.g. `H_TapTweak(P || merkle_root_i)`). -/
noncomputable def forgePairSetOf {qT qH : ℕ} (A : TapTweakAlgAdversary qT qH)
    (tsOf : Subgroup → Fin qT → ZMod n) :
    Finset ({x : ZMod n // x ≠ 0} × (Fin qH → ZMod n)) :=
  open Classical in
  Finset.univ.filter fun xcs => A.forgesAt xcs.1.1 (tsOf (xcs.1.1 • gen)) xcs.2

/-- Full-space extracting pairs `(x ≠ 0, cs)` for `tsOf : Subgroup → Fin qT → ZMod n`. -/
noncomputable def extractPairSetOf {qT qH : ℕ} (A : TapTweakAlgAdversary qT qH)
    (tsOf : Subgroup → Fin qT → ZMod n) :
    Finset ({x : ZMod n // x ≠ 0} × (Fin qH → ZMod n)) :=
  open Classical in
  Finset.univ.filter fun xcs => A.extract (xcs.1.1 • gen) (tsOf (xcs.1.1 • gen)) xcs.2 = xcs.1.1

end TapTweakAlgAdversary

/-- **Per-Key & Per-Tweak-Vector Exact Counting Bound for `BIP-341` TapTweak (Zero `qT` Loss):**
For EVERY internal secret `x : ZMod n`, EVERY tweak vector `ts : Fin qT → ZMod n`, and EVERY
adaptive adversary `A : TapTweakAlgAdversary qT qH`:
1. `n * (A.badSetAt x ts).card ≤ qH * n ^ qH`, and
2. `n * (A.forgeSetAt x ts).card ≤ n * (A.extractSetAt x ts).card + qH * n ^ qH`. -/
theorem secp256k1_bip341_taptweak_counting_at {qT qH : ℕ}
    (A : TapTweakAlgAdversary qT qH) (x : ZMod n) (ts : Fin qT → ZMod n) :
    n * (A.badSetAt x ts).card ≤ qH * n ^ qH ∧
    n * (A.forgeSetAt x ts).card ≤ n * (A.extractSetAt x ts).card + qH * n ^ qH := by
  classical
  set P : Subgroup := x • gen
  let target : Fin qH → (Fin qH → ZMod n) → ZMod n := fun j cs =>
    match A.queryTweakIdx P ts j cs with
    | none => 0
    | some idx =>
      -(evenYSign (A.commit P ts j cs) * A.coeffP P ts j cs) *
        (evenYSign (tapTweakPubKey P (ts idx)) * evenYSign P)
  let hitSet : Fin qH → Finset (Fin qH → ZMod n) := fun j =>
    Finset.univ.filter fun cs => cs j = target j cs
  have hbad_sub : A.badSetAt x ts ⊆ (Finset.univ : Finset (Fin qH)).biUnion hitSet := by
    intro cs hcs
    unfold TapTweakAlgAdversary.badSetAt at hcs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcs
    rcases hcs with ⟨⟨j, idx, r, hj_idx, hidx, hR_ne, hXR, hVer⟩, hExt_ne⟩
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
    simp only [hitSet, Finset.mem_filter, Finset.mem_univ, true_and]
    have hden0 :
        cs j * evenYSign (tapTweakPubKey P (ts idx)) * evenYSign P +
          evenYSign (A.commit P ts j cs) * A.coeffP P ts j cs = 0 := by
      by_contra hden
      apply hExt_ne
      unfold TapTweakAlgAdversary.extract
      rw [hj_idx]
      dsimp only
      rw [hidx]
      dsimp only
      exact secp256k1_bip341_taptweak_extract (A.isAlg P ts j cs) hR_ne hXR hVer hden
    dsimp only [target]
    rw [hidx]
    have hsqQ : evenYSign (tapTweakPubKey P (ts idx)) * evenYSign (tapTweakPubKey P (ts idx)) = 1 :=
      evenYSign_mul_self _
    have hsqP : evenYSign P * evenYSign P = 1 := evenYSign_mul_self P
    linear_combination
      (evenYSign (tapTweakPubKey P (ts idx)) * evenYSign P) * hden0 -
      cs j * evenYSign P * evenYSign P * hsqQ - cs j * hsqP
  have hhit_card : ∀ j : Fin qH, n * (hitSet j).card ≤ n ^ qH := fun j =>
    card_causal_hit_le j (target j) fun cs₁ cs₂ hlt => by
      have hc := A.causal P ts j cs₁ cs₂ hlt
      dsimp only [target]
      rw [hc.1, hc.2.1, hc.2.2.2]
  have hbad_le : n * (A.badSetAt x ts).card ≤ qH * n ^ qH := by
    calc n * (A.badSetAt x ts).card
        ≤ n * ((Finset.univ : Finset (Fin qH)).biUnion hitSet).card :=
          Nat.mul_le_mul_left n (Finset.card_le_card hbad_sub)
      _ ≤ n * ∑ j : Fin qH, (hitSet j).card :=
          Nat.mul_le_mul_left n Finset.card_biUnion_le
      _ = ∑ j : Fin qH, n * (hitSet j).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _j : Fin qH, n ^ qH := Finset.sum_le_sum fun j _ => hhit_card j
      _ = qH * n ^ qH := by simp
  have hforge_sub : A.forgeSetAt x ts ⊆ A.extractSetAt x ts ∪ A.badSetAt x ts := by
    intro cs hcs
    unfold TapTweakAlgAdversary.forgeSetAt at hcs
    unfold TapTweakAlgAdversary.extractSetAt TapTweakAlgAdversary.badSetAt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcs
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hExt : A.extract P ts cs = x
    · left; exact hExt
    · right; exact ⟨hcs, hExt⟩
  have hforge_le :
      n * (A.forgeSetAt x ts).card ≤ n * (A.extractSetAt x ts).card + qH * n ^ qH := by
    have h1 : (A.forgeSetAt x ts).card ≤ (A.extractSetAt x ts).card + (A.badSetAt x ts).card :=
      (Finset.card_le_card hforge_sub).trans (Finset.card_union_le _ _)
    calc n * (A.forgeSetAt x ts).card
        ≤ n * ((A.extractSetAt x ts).card + (A.badSetAt x ts).card) :=
          Nat.mul_le_mul_left n h1
      _ = n * (A.extractSetAt x ts).card + n * (A.badSetAt x ts).card := Nat.mul_add _ _ _
      _ ≤ n * (A.extractSetAt x ts).card + qH * n ^ qH := Nat.add_le_add_left hbad_le _
  exact ⟨hbad_le, hforge_le⟩

/-- Exact cardinality of the `BIP-341` TapTweak full sample space
`{x ≠ 0} × (ZMod n) ^ qH`. -/
theorem card_tapTweakSpace (qH : ℕ) :
    Fintype.card ({x : ZMod n // x ≠ 0} × (Fin qH → ZMod n)) = (n - 1) * n ^ qH := by
  rw [Fintype.card_prod, card_nonzero_zmod_n_of, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- **Tight Full-Space `BIP-341` TapTweak AGM Security Reduction (`Secp256k1`, Zero `qT` Loss!):**
For ANY number `qT` of Taproot script-tree tweaks (via ANY public-key-dependent tweak assignment
`tsOf : Subgroup → Fin qT → ZMod n`), ANY adaptive algebraic adversary
`A : TapTweakAlgAdversary qT qH`, over `totalSpace := (n - 1) * n ^ qH`:
1. Exact multiplication-only `ℕ` bound:
   `n * forgeCount ≤ n * extractCount + qH * totalSpace`.
2. Exact `ℚ` probability bound (zero rewinding, **zero `qT` loss**):
   $$\Pr[\text{TapTweak forge across } q_T \text{ tweaked keys}] \le \Pr[\text{extract } x] + \frac{q_H}{n}.$$ -/
theorem secp256k1_bip341_taptweak_agm_bound {qT qH : ℕ}
    (A : TapTweakAlgAdversary qT qH) (tsOf : Subgroup → Fin qT → ZMod n) :
    let totalSpace : ℕ := (n - 1) * n ^ qH
    n * (A.forgePairSetOf tsOf).card ≤
      n * (A.extractPairSetOf tsOf).card + qH * totalSpace ∧
    ((A.forgePairSetOf tsOf).card : ℚ) / (totalSpace : ℚ) ≤
      ((A.extractPairSetOf tsOf).card : ℚ) / (totalSpace : ℚ) + (qH : ℚ) / (n : ℚ) := by
  classical
  intro totalSpace
  have hforge_sum :
      (A.forgePairSetOf tsOf).card =
        ∑ x : {x : ZMod n // x ≠ 0}, (A.forgeSetAt x.1 (tsOf (x.1 • gen))).card := by
    unfold TapTweakAlgAdversary.forgePairSetOf TapTweakAlgAdversary.forgeSetAt
    exact card_filter_prod_eq_sum _
  have hextract_sum :
      (A.extractPairSetOf tsOf).card =
        ∑ x : {x : ZMod n // x ≠ 0}, (A.extractSetAt x.1 (tsOf (x.1 • gen))).card := by
    unfold TapTweakAlgAdversary.extractPairSetOf TapTweakAlgAdversary.extractSetAt
    exact card_filter_prod_eq_sum _
  have hnat :
      n * (A.forgePairSetOf tsOf).card ≤
        n * (A.extractPairSetOf tsOf).card + qH * totalSpace := by
    rw [hforge_sum, hextract_sum, Finset.mul_sum, Finset.mul_sum]
    calc ∑ x : {x : ZMod n // x ≠ 0}, n * (A.forgeSetAt x.1 (tsOf (x.1 • gen))).card
        ≤ ∑ x : {x : ZMod n // x ≠ 0},
            (n * (A.extractSetAt x.1 (tsOf (x.1 • gen))).card + qH * n ^ qH) :=
          Finset.sum_le_sum fun x _ =>
            (secp256k1_bip341_taptweak_counting_at A x.1 (tsOf (x.1 • gen))).2
      _ = (∑ x : {x : ZMod n // x ≠ 0}, n * (A.extractSetAt x.1 (tsOf (x.1 • gen))).card) +
            ∑ _x : {x : ZMod n // x ≠ 0}, qH * n ^ qH := Finset.sum_add_distrib
      _ = (∑ x : {x : ZMod n // x ≠ 0}, n * (A.extractSetAt x.1 (tsOf (x.1 • gen))).card) +
            (n - 1) * (qH * n ^ qH) := by
          rw [Finset.sum_const, Finset.card_univ, card_nonzero_zmod_n_of, smul_eq_mul]
      _ = (∑ x : {x : ZMod n // x ≠ 0}, n * (A.extractSetAt x.1 (tsOf (x.1 • gen))).card) +
            qH * totalSpace := by dsimp only [totalSpace]; ring
  refine ⟨hnat, ?_⟩
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr n_prime.pos
  have hgt := two_lt_n
  have hts_pos_nat : 0 < totalSpace := by
    dsimp only [totalSpace]
    exact Nat.mul_pos (by omega) (Nat.pow_pos n_prime.pos)
  have hts_pos : (0 : ℚ) < (totalSpace : ℚ) := Nat.cast_pos.mpr hts_pos_nat
  have hcnt :
      (n : ℚ) * ((A.forgePairSetOf tsOf).card : ℚ) ≤
        (n : ℚ) * ((A.extractPairSetOf tsOf).card : ℚ) + (qH : ℚ) * (totalSpace : ℚ) := by
    exact_mod_cast hnat
  exact rat_div_le_of_mul_le hn_pos hts_pos hcnt

/-! ## 2. Exact Shamir Secret Sharing, Information-Theoretic `(t - 1)`-Privacy, & Feldman VSS -/

/-! ### 2a. Lagrange Interpolation & Shamir Reconstruction -/

/-- Lagrange basis polynomial `L_{S, xᵢ}(X) ∈ (ZMod n)[X]` evaluating to `1` at `xᵢ` and `0` at
all `xⱼ ∈ S \ {xᵢ}`. -/
noncomputable def lagrangeBasis (S : Finset (ZMod n)) (xᵢ : ZMod n) : (ZMod n)[X] :=
  Lagrange.basis S id xᵢ

/-- Lagrange basis coefficient at `0`:
`λ_{S, xᵢ} = ∏ xⱼ ∈ S.erase xᵢ, (-xⱼ) * (xᵢ - xⱼ)⁻¹`. -/
def lagrangeAtZero (S : Finset (ZMod n)) (xᵢ : ZMod n) : ZMod n :=
  ∏ xⱼ ∈ S.erase xᵢ, (-xⱼ) * (xᵢ - xⱼ)⁻¹

/-- Evaluating `lagrangeBasis S xᵢ` at `0` yields `lagrangeAtZero S xᵢ`. -/
theorem lagrangeBasis_eval_zero (S : Finset (ZMod n)) (xᵢ : ZMod n) :
    (lagrangeBasis S xᵢ).eval 0 = lagrangeAtZero S xᵢ := by
  unfold lagrangeBasis lagrangeAtZero Lagrange.basis
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun xⱼ _ => ?_
  simp only [Lagrange.basisDivisor, id_eq, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, zero_sub, mul_comm]

/-- **Exact Shamir Secret Reconstruction over `ZMod Secp256k1.n`:**
For EVERY polynomial `f : (ZMod n)[X]` with `f.natDegree < t` and EVERY subset `S : Finset (ZMod n)`
of cardinality `S.card = t`, the Lagrange-weighted sum of shares reconstructs `f(0)` exactly:
`∑ xᵢ ∈ S, lagrangeAtZero S xᵢ * f.eval xᵢ = f.eval 0`. -/
theorem shamir_reconstruct {t : ℕ} (f : (ZMod n)[X]) (hf : f.natDegree < t)
    (S : Finset (ZMod n)) (hS : S.card = t) :
    ∑ xᵢ ∈ S, lagrangeAtZero S xᵢ * f.eval xᵢ = f.eval 0 := by
  have hdeg : f.degree < (S.card : WithBot ℕ) := by
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    rw [hS]
    exact WithBot.coe_lt_coe.mpr hf
  have hinterp : f = Lagrange.interpolate S id (fun x => f.eval x) :=
    Lagrange.eq_interpolate Function.injective_id.injOn hdeg
  have heval := congrArg (Polynomial.eval 0) hinterp
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at heval
  rw [heval]
  refine Finset.sum_congr rfl fun xᵢ _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  change lagrangeAtZero S xᵢ * f.eval xᵢ = f.eval xᵢ * (lagrangeBasis S xᵢ).eval 0
  rw [lagrangeBasis_eval_zero, mul_comm]

/-- Indexed form of `shamir_reconstruct` for any `t`-subset `S ⊆ Fin m` of participants with
injective identifiers `ids : Fin m → ZMod n`. -/
theorem shamir_reconstruct_indexed {m t : ℕ} (S : Finset (Fin m)) (hS : S.card = t)
    (ids : Fin m → ZMod n) (hInj : Function.Injective ids)
    (f : (ZMod n)[X]) (hf : f.natDegree < t) :
    ∑ i ∈ S, lagrangeAtZero (S.image ids) (ids i) * f.eval (ids i) = f.eval 0 := by
  have hcard : (S.image ids).card = t := (Finset.card_image_of_injective S hInj).trans hS
  have hsum :
      ∑ i ∈ S, lagrangeAtZero (S.image ids) (ids i) * f.eval (ids i) =
        ∑ xᵢ ∈ S.image ids, lagrangeAtZero (S.image ids) xᵢ * f.eval xᵢ :=
    (Finset.sum_image (f := fun x => lagrangeAtZero (S.image ids) x * f.eval x)
      (fun a _ b _ h => hInj h)).symm
  rw [hsum]
  exact shamir_reconstruct f hf (S.image ids) hcard

/-! ### 2b. Degree-`< t` Coefficient Encoding & Information-Theoretic `(t - 1)`-Privacy -/

/-- Converts a coefficient vector `coeffs : Fin t → ZMod n` into the polynomial
`∑ k : Fin t, C (coeffs k) * X ^ k.val : (ZMod n)[X]`. -/
noncomputable def polyOfCoeffs {t : ℕ} (coeffs : Fin t → ZMod n) : (ZMod n)[X] :=
  ∑ k : Fin t, Polynomial.C (coeffs k) * Polynomial.X ^ k.val

theorem coeff_polyOfCoeffs {t : ℕ} (coeffs : Fin t → ZMod n) (m : ℕ) :
    (polyOfCoeffs coeffs).coeff m = if hm : m < t then coeffs ⟨m, hm⟩ else 0 := by
  unfold polyOfCoeffs
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hm
  · rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro k _ hkne
      have hne : m ≠ k.val := fun h => hkne (Fin.ext h.symm)
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · refine Finset.sum_eq_zero fun k _ => ?_
    have hne : m ≠ k.val := fun h => hm (h ▸ k.isLt)
    simp [hne]

theorem natDegree_polyOfCoeffs_lt {t : ℕ} (ht : 1 ≤ t) (coeffs : Fin t → ZMod n) :
    (polyOfCoeffs coeffs).natDegree < t := by
  have hle : (polyOfCoeffs coeffs).natDegree ≤ t - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_polyOfCoeffs]
    have hnot : ¬ k < t := by omega
    simp [hnot]
  omega

theorem eval_polyOfCoeffs {t : ℕ} (coeffs : Fin t → ZMod n) (z : ZMod n) :
    (polyOfCoeffs coeffs).eval z = ∑ k : Fin t, coeffs k * z ^ k.val := by
  unfold polyOfCoeffs
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp

theorem eval_zero_polyOfCoeffs {t : ℕ} (ht : 1 ≤ t) (coeffs : Fin t → ZMod n) :
    (polyOfCoeffs coeffs).eval 0 = coeffs ⟨0, ht⟩ := by
  have h0 : 0 < t := by omega
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_polyOfCoeffs]
  simp only [h0, ↓reduceDIte]

theorem polyOfCoeffs_coeff_eq {t : ℕ} {f : (ZMod n)[X]} (hf : f.natDegree < t) :
    polyOfCoeffs (fun k : Fin t => f.coeff k.val) = f := by
  ext m
  rw [coeff_polyOfCoeffs]
  split_ifs with hm
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- Canonical Shamir interpolating polynomial of degree `< t` with `f(0) = x` and
`f(z) = vals z` for every `z ∈ C` (`0 ∉ C`). -/
noncomputable def shamirInterpPoly (C : Finset (ZMod n)) (vals : C → ZMod n) (x : ZMod n) :
    (ZMod n)[X] :=
  Lagrange.interpolate (insert (0 : ZMod n) C) id
    (fun z => if hz : z ∈ C then vals ⟨z, hz⟩ else x)

theorem shamirInterpPoly_eval_zero {C : Finset (ZMod n)} (h0 : (0 : ZMod n) ∉ C)
    (vals : C → ZMod n) (x : ZMod n) :
    (shamirInterpPoly C vals x).eval 0 = x := by
  unfold shamirInterpPoly
  have h := Lagrange.eval_interpolate_at_node
    (fun z => if hz : z ∈ C then vals ⟨z, hz⟩ else x)
    Function.injective_id.injOn (Finset.mem_insert_self (0 : ZMod n) C)
  simpa only [id_eq, h0, ↓reduceDIte] using h

theorem shamirInterpPoly_eval_mem (C : Finset (ZMod n)) (vals : C → ZMod n) (x : ZMod n)
    (z : C) :
    (shamirInterpPoly C vals x).eval z.1 = vals z := by
  unfold shamirInterpPoly
  have h := Lagrange.eval_interpolate_at_node
    (fun w => if hw : w ∈ C then vals ⟨w, hw⟩ else x)
    Function.injective_id.injOn (Finset.mem_insert_of_mem (b := (0 : ZMod n)) z.2)
  simpa only [id_eq, z.2, ↓reduceDIte] using h

theorem shamirInterpPoly_natDegree_lt {t : ℕ} (ht : 1 ≤ t)
    {C : Finset (ZMod n)} (hC_card : C.card = t - 1) (h0 : (0 : ZMod n) ∉ C)
    (vals : C → ZMod n) (x : ZMod n) :
    (shamirInterpPoly C vals x).natDegree < t := by
  have hdeg : (shamirInterpPoly C vals x).degree < ((insert (0 : ZMod n) C).card : WithBot ℕ) :=
    Lagrange.degree_interpolate_lt _ Function.injective_id.injOn
  rw [Finset.card_insert_of_notMem h0, hC_card, Nat.sub_add_cancel ht] at hdeg
  exact natDegree_lt_of_degree_lt ht hdeg

theorem shamir_eq_interpPoly {t : ℕ}
    {C : Finset (ZMod n)} (hC_card : C.card = t - 1) (h0 : (0 : ZMod n) ∉ C)
    {vals : C → ZMod n} {x : ZMod n} {f : (ZMod n)[X]}
    (hf_deg : f.natDegree < t) (hf0 : f.eval 0 = x)
    (hfC : ∀ z : C, f.eval z.1 = vals z) :
    f = shamirInterpPoly C vals x := by
  have ht : 1 ≤ t := by omega
  have hdeg : f.degree < ((insert (0 : ZMod n) C).card : WithBot ℕ) := by
    rw [Finset.card_insert_of_notMem h0, hC_card, Nat.sub_add_cancel ht]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hf_deg)
  refine Lagrange.eq_interpolate_of_eval_eq _ Function.injective_id.injOn hdeg ?_
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hzC
  · simp [h0, hf0]
  · simp [hzC, hfC ⟨z, hzC⟩]

/-- **Existence & Uniqueness of Shamir Polynomials Consistent with `(t - 1)` Shares:**
For EVERY threshold `t ≥ 1`, EVERY `(t - 1)`-subset `C` with `0 ∉ C`, EVERY target share vector
`vals : C → ZMod n`, and EVERY candidate secret `x : ZMod n`, there exists a **UNIQUE**
polynomial `f : (ZMod n)[X]` with `f.natDegree < t`, `f.eval 0 = x`, and `∀ z : C, f.eval z.1 = vals z`. -/
theorem shamir_unique_poly {t : ℕ} (ht : 1 ≤ t)
    (C : Finset (ZMod n)) (hC_card : C.card = t - 1) (h0 : (0 : ZMod n) ∉ C)
    (vals : C → ZMod n) (x : ZMod n) :
    ∃! f : (ZMod n)[X],
      f.natDegree < t ∧ f.eval 0 = x ∧ ∀ z : C, f.eval z.1 = vals z := by
  refine ⟨shamirInterpPoly C vals x,
    ⟨shamirInterpPoly_natDegree_lt ht hC_card h0 vals x,
     shamirInterpPoly_eval_zero h0 vals x,
     shamirInterpPoly_eval_mem C vals x⟩,
    fun f ⟨hdeg, hf0, hfC⟩ => shamir_eq_interpPoly hC_card h0 hdeg hf0 hfC⟩

/-- **Information-Theoretic `(t - 1)`-Privacy Bijection:**
For any threshold `t ≥ 1` and any `(t - 1)`-subset `C` (`0 ∉ C`), the coefficient space
`Fin t → ZMod n` of all `n ^ t` degree-`< t` Shamir polynomials is in **exact bijection** with
`ZMod n × (C → ZMod n)` via `coeffs ↦ (f(0), fun z => f(z))` — proving that the secret `f(0)` and
any `t - 1` shares are **statistically independent**! -/
noncomputable def shamir_privacy_bijection {t : ℕ} (ht : 1 ≤ t)
    (C : Finset (ZMod n)) (hC_card : C.card = t - 1) (h0 : (0 : ZMod n) ∉ C) :
    (Fin t → ZMod n) ≃ ZMod n × (C → ZMod n) where
  toFun coeffs := ((polyOfCoeffs coeffs).eval 0, fun z => (polyOfCoeffs coeffs).eval z.1)
  invFun xvals := fun k => (shamirInterpPoly C xvals.2 xvals.1).coeff k.val
  left_inv coeffs := by
    have hpoly :
        shamirInterpPoly C (fun z : C => (polyOfCoeffs coeffs).eval z.1)
          ((polyOfCoeffs coeffs).eval 0) = polyOfCoeffs coeffs :=
      (shamir_eq_interpPoly hC_card h0 (natDegree_polyOfCoeffs_lt ht coeffs) rfl
        (fun _ => rfl)).symm
    funext k
    dsimp only
    rw [hpoly, coeff_polyOfCoeffs]
    simp only [k.isLt, ↓reduceDIte]
  right_inv xvals := by
    have hpoly :
        polyOfCoeffs (fun k : Fin t => (shamirInterpPoly C xvals.2 xvals.1).coeff k.val) =
          shamirInterpPoly C xvals.2 xvals.1 :=
      polyOfCoeffs_coeff_eq (shamirInterpPoly_natDegree_lt ht hC_card h0 xvals.2 xvals.1)
    dsimp only
    rw [hpoly, shamirInterpPoly_eval_zero h0]
    exact Prod.ext rfl (funext fun z => shamirInterpPoly_eval_mem C xvals.2 xvals.1 z)

/-- **Perfect Information-Theoretic `(t - 1)`-Privacy Counting Theorem:**
For EVERY threshold `t ≥ 1`, EVERY `(t - 1)`-subset `C` with `0 ∉ C`, EVERY observed share vector
`vals : C → ZMod n`, and EVERY candidate secret `x : ZMod n`:
1. The number of degree-`< t` Shamir polynomials consistent with `(x, vals)` is **identically `1`**.
2. Consequently, any two candidate secrets `x₁, x₂ : ZMod n` have the exact same consistent-polynomial
   count (zero information leakage to any `t - 1` colluding parties). -/
theorem shamir_privacy_card_eq {t : ℕ} (ht : 1 ≤ t)
    (C : Finset (ZMod n)) (hC_card : C.card = t - 1) (h0 : (0 : ZMod n) ∉ C)
    (vals : C → ZMod n) :
    (∀ x : ZMod n,
      (open Classical in
        (Finset.univ.filter fun coeffs : Fin t → ZMod n =>
          (polyOfCoeffs coeffs).eval 0 = x ∧
          ∀ z : C, (polyOfCoeffs coeffs).eval z.1 = vals z).card) = 1) ∧
    (∀ x₁ x₂ : ZMod n,
      (open Classical in
        (Finset.univ.filter fun coeffs : Fin t → ZMod n =>
          (polyOfCoeffs coeffs).eval 0 = x₁ ∧
          ∀ z : C, (polyOfCoeffs coeffs).eval z.1 = vals z).card) =
      (open Classical in
        (Finset.univ.filter fun coeffs : Fin t → ZMod n =>
          (polyOfCoeffs coeffs).eval 0 = x₂ ∧
          ∀ z : C, (polyOfCoeffs coeffs).eval z.1 = vals z).card)) := by
  classical
  have hone : ∀ x : ZMod n,
      (Finset.univ.filter fun coeffs : Fin t → ZMod n =>
        (polyOfCoeffs coeffs).eval 0 = x ∧
        ∀ z : C, (polyOfCoeffs coeffs).eval z.1 = vals z).card = 1 := by
    intro x
    let e := shamir_privacy_bijection ht C hC_card h0
    have hfilt :
        (Finset.univ.filter fun coeffs : Fin t → ZMod n =>
          (polyOfCoeffs coeffs).eval 0 = x ∧
          ∀ z : C, (polyOfCoeffs coeffs).eval z.1 = vals z) = {e.symm (x, vals)} := by
      ext coeffs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨h0eq, hCeq⟩
        have he : e coeffs = (x, vals) := Prod.ext h0eq (funext hCeq)
        rw [← he, e.symm_apply_apply]
      · intro heq
        subst heq
        have he := e.apply_symm_apply (x, vals)
        exact ⟨congrArg Prod.fst he, fun z => congrFun (congrArg Prod.snd he) z⟩
    rw [hfilt, Finset.card_singleton]
  exact ⟨hone, fun x₁ x₂ => (hone x₁).trans (hone x₂).symm⟩

/-! ### 2c. Feldman Verifiable Secret Sharing (VSS) -/

/-- **Feldman VSS Coefficient Commitment:** `C_k = (f.coeff k) • gen`. -/
noncomputable def vssCommit (f : (ZMod n)[X]) (k : ℕ) : Subgroup :=
  (f.coeff k) • gen

/-- **Feldman VSS Public Evaluation at `z`:**
`vssEvalCommit Cs z = ∑ k : Fin t, (z ^ k.val) • Cs k` (the public verification share `Y_z`). -/
def vssEvalCommit {t : ℕ} (Cs : Fin t → Subgroup) (z : ZMod n) : Subgroup :=
  ∑ k : Fin t, (z ^ k.val) • Cs k

/-- **Feldman VSS Share-Verification Completeness:**
For every polynomial `f : (ZMod n)[X]` with `f.natDegree < t` and every participant identifier
`z : ZMod n`, the share `f.eval z` satisfies `(f.eval z) • gen = vssEvalCommit (fun k => vssCommit f k.val) z`. -/
theorem feldman_vss_complete {t : ℕ} (f : (ZMod n)[X]) (hf : f.natDegree < t) (z : ZMod n) :
    (f.eval z) • gen = vssEvalCommit (fun k : Fin t => vssCommit f k.val) z := by
  have heq : f = polyOfCoeffs (fun k : Fin t => f.coeff k.val) := (polyOfCoeffs_coeff_eq hf).symm
  conv_lhs => rw [heq, eval_polyOfCoeffs]
  rw [Finset.sum_smul]
  unfold vssEvalCommit vssCommit
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, smul_smul]

/-- **Feldman VSS Lagrange Reconstruction in the Exponent:**
For ANY `t` group commitments `Cs : Fin t → Subgroup` (`t ≥ 1`) and ANY `t`-subset
`S : Finset (ZMod n)`, Lagrange interpolation in the exponent recovers `Cs 0` directly without
knowing any discrete logarithms. -/
theorem feldman_vss_lagrange_in_exponent {t : ℕ} (ht : 0 < t)
    (Cs : Fin t → Subgroup) (S : Finset (ZMod n)) (hS : S.card = t) :
    ∑ xᵢ ∈ S, lagrangeAtZero S xᵢ • vssEvalCommit Cs xᵢ = Cs ⟨0, ht⟩ := by
  unfold vssEvalCommit
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hinner : ∀ k : Fin t,
      (∑ xᵢ ∈ S, (lagrangeAtZero S xᵢ * xᵢ ^ k.val) • Cs k) =
        ((0 : ZMod n) ^ k.val) • Cs k := by
    intro k
    rw [← Finset.sum_smul]
    congr 1
    have hdeg : (Polynomial.X ^ k.val : (ZMod n)[X]).natDegree < t := by
      rw [Polynomial.natDegree_X_pow]
      exact k.isLt
    have hrec := shamir_reconstruct (Polynomial.X ^ k.val) hdeg S hS
    simpa only [Polynomial.eval_pow, Polynomial.eval_X] using hrec
  simp_rw [hinner]
  rw [Finset.sum_eq_single ⟨0, ht⟩]
  · simp
  · intro k _ hkne
    have hk_ne0 : k.val ≠ 0 := fun h0 => hkne (Fin.ext h0)
    rw [zero_pow hk_ne0, zero_smul]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

/-! ## 3. `FROST` (`RFC 9591`) `t`-of-`m` Threshold Schnorr Completeness & `(t - 1)`-Corruption AGM Security -/

/-! ### 3a. `FROST` Two-Round Threshold Signing & Taproot BIP-340 Completeness -/

/-- `FROST` (`RFC 9591`) per-signer bound nonce commitment `R_i = D_i + ρ_i • E_i`. -/
def frostNonceCommitment (d e ρ : ZMod n) : Subgroup :=
  d • gen + ρ • (e • gen)

theorem frostNonceCommitment_eq_smul (d e ρ : ZMod n) :
    frostNonceCommitment d e ρ = (d + ρ * e) • gen := by
  unfold frostNonceCommitment
  rw [smul_smul, ← add_smul]

/-- `FROST` (`RFC 9591`) group nonce commitment `R = ∑ i ∈ S, (d_i + ρ_i * e_i) • gen`. -/
def frostGroupCommitment {m : ℕ} (S : Finset (Fin m)) (d e ρ : Fin m → ZMod n) : Subgroup :=
  ∑ i ∈ S, (d i + ρ i * e i) • gen

theorem frostGroupCommitment_eq_sum_nonces {m : ℕ} (S : Finset (Fin m)) (d e ρ : Fin m → ZMod n) :
    frostGroupCommitment S d e ρ = ∑ i ∈ S, frostNonceCommitment (d i) (e i) (ρ i) := by
  unfold frostGroupCommitment
  refine Finset.sum_congr rfl fun i _ => (frostNonceCommitment_eq_smul (d i) (e i) (ρ i)).symm

/-- `FROST` (`RFC 9591`) signer `i`'s partial signature:
`z_i = sgnR * (d_i + ρ_i * e_i) + c * sgnP * λ_i * s_i`. -/
def frostPartialSig {m : ℕ} (S : Finset (Fin m)) (ids : Fin m → ZMod n)
    (d e ρ share : Fin m → ZMod n) (sgnP sgnR c : ZMod n) (i : Fin m) : ZMod n :=
  sgnR * (d i + ρ i * e i) + c * sgnP * lagrangeAtZero (S.image ids) (ids i) * share i

/-- `FROST` (`RFC 9591`) aggregate signature scalar `z = ∑ i ∈ S, z_i`. -/
def frostAggregateSig {m : ℕ} (S : Finset (Fin m)) (zs : Fin m → ZMod n) : ZMod n :=
  ∑ i ∈ S, zs i

/-- **`FROST` (`RFC 9591` §5.3) Partial-Signature Verification Against Feldman VSS Commitments:**
Each honest signer `i`'s partial signature `z_i` verifies publicly against `(D_i, E_i)` and their
Feldman VSS public share `Y_i = vssEvalCommit Cs (ids i)`. -/
theorem frost_partial_sig_verify {m t : ℕ}
    (S : Finset (Fin m)) (ids : Fin m → ZMod n)
    (f : (ZMod n)[X]) (hf_deg : f.natDegree < t)
    (d e ρ : Fin m → ZMod n) (sgnP sgnR c : ZMod n) (i : Fin m) :
    let Cs := fun k : Fin t => vssCommit f k.val
    let z_i := frostPartialSig S ids d e ρ (fun j => f.eval (ids j)) sgnP sgnR c i
    z_i • gen =
      sgnR • frostNonceCommitment (d i) (e i) (ρ i) +
      (c * sgnP * lagrangeAtZero (S.image ids) (ids i)) • vssEvalCommit Cs (ids i) := by
  intro Cs z_i
  dsimp only [z_i, frostPartialSig, Cs]
  rw [frostNonceCommitment_eq_smul, ← feldman_vss_complete f hf_deg (ids i),
    add_smul, smul_smul, smul_smul]

/-- **Exact `FROST` (`RFC 9591`) `t`-of-`m` Threshold Schnorr Completeness (`Secp256k1` Taproot):**
For ANY threshold `t`, ANY `t`-subset `S ⊆ Fin m` of signers with distinct identifiers `ids`,
ANY degree-`< t` Shamir polynomial `f` with nonzero group key `P := f(0) • gen ≠ 0`, ANY round-1
nonce pairs `(d_i, e_i)` and binding factors `ρ_i` with nonzero group commitment `R ≠ 0`, and ANY
BIP-340 challenge `c`:
aggregating the `t` partial signatures `z_i` yields a **100% standard BIP-340 Taproot signature**
passing `Bip340Verify (evenYRep P) r z c` — completely indistinguishable on-chain from single-key
`BIP-340` AND `MuSig2` signatures! -/
theorem frost_completeness {m t : ℕ}
    (S : Finset (Fin m)) (hS_card : S.card = t)
    (ids : Fin m → ZMod n) (hIds_inj : Function.Injective ids)
    (f : (ZMod n)[X]) (hf_deg : f.natDegree < t)
    (d e ρ : Fin m → ZMod n) (c : ZMod n)
    (hP_ne : f.eval 0 • gen ≠ 0)
    (hR_ne : frostGroupCommitment S d e ρ ≠ 0)
    (r : ZMod p) (hr : pointX (evenYRep (frostGroupCommitment S d e ρ)) = some r) :
    let P := f.eval 0 • gen
    let R := frostGroupCommitment S d e ρ
    let sgnP := evenYSign P
    let sgnR := evenYSign R
    let z := frostAggregateSig S (frostPartialSig S ids d e ρ (fun i => f.eval (ids i)) sgnP sgnR c)
    Bip340Verify (evenYRep P) r z c := by
  intro P R sgnP sgnR z
  have hR_scalar : R = (∑ i ∈ S, (d i + ρ i * e i)) • gen := by
    dsimp only [R, frostGroupCommitment]
    rw [Finset.sum_smul]
  have hP_even : evenYRep P = (sgnP * f.eval 0) • gen := by
    dsimp only [P, sgnP]
    rw [evenYRep_eq_sign_smul, smul_smul]
  have hR_even : evenYRep R = (sgnR * ∑ i ∈ S, (d i + ρ i * e i)) • gen := by
    dsimp only [sgnR]
    rw [evenYRep_eq_sign_smul, hR_scalar, smul_smul]
  have hrec :
      ∑ i ∈ S, lagrangeAtZero (S.image ids) (ids i) * f.eval (ids i) = f.eval 0 :=
    shamir_reconstruct_indexed S hS_card ids hIds_inj f hf_deg
  have hz_sum :
      z = sgnR * (∑ i ∈ S, (d i + ρ i * e i)) + c * (sgnP * f.eval 0) := by
    dsimp only [z, frostAggregateSig, frostPartialSig]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    calc ∑ i ∈ S, c * sgnP * lagrangeAtZero (S.image ids) (ids i) * f.eval (ids i)
        = ∑ i ∈ S, (c * sgnP) * (lagrangeAtZero (S.image ids) (ids i) * f.eval (ids i)) := by
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = (c * sgnP) * ∑ i ∈ S, lagrangeAtZero (S.image ids) (ids i) * f.eval (ids i) :=
          (Finset.mul_sum _ _ _).symm
      _ = (c * sgnP) * f.eval 0 := by rw [hrec]
      _ = c * (sgnP * f.eval 0) := by ring
  have hrecon : z • gen - c • evenYRep P = evenYRep R := by
    rw [hz_sum, hP_even, hR_even, add_smul, smul_smul, add_sub_cancel_right]
  refine ⟨evenYRep_ne_zero hP_ne, evenYRep_hasEvenY hP_ne, ?_⟩
  dsimp only
  rw [hrecon]
  exact ⟨evenYRep_ne_zero hR_ne, evenYRep_hasEvenY hR_ne, hr⟩

/-! ### 3b. Zero-Knowledge Simulated Feldman VSS Commitments in the Exponent -/

/-- Simulated Feldman VSS `gen`-coefficient `α_k` for degree `k` (depends ONLY on `C` and `shares`,
requiring zero knowledge of the secret `x`). -/
noncomputable def frostSimVssAlpha (C : Finset (ZMod n)) (shares : C → ZMod n) (k : ℕ) : ZMod n :=
  ∑ z ∈ C.attach, shares z * (lagrangeBasis (insert (0 : ZMod n) C) z.1).coeff k

/-- Simulated Feldman VSS `P`-coefficient `β_k` for degree `k` (depends ONLY on `C`, requiring
zero knowledge of the secret `x`). -/
noncomputable def frostSimVssBeta (C : Finset (ZMod n)) (k : ℕ) : ZMod n :=
  (lagrangeBasis (insert (0 : ZMod n) C) 0).coeff k

/-- **Zero-Knowledge Simulated Feldman VSS Commitments in the Exponent:**
Given ONLY the challenge group public key `P` (never its discrete log `x`!), corrupted participant
set `C` (`0 ∉ C`, `C.card = t - 1`), and arbitrary simulated corrupted shares `shares : C → ZMod n`,
constructs all `t` Feldman VSS commitments `C_0, …, C_{t - 1}` purely in the exponent via Lagrange
basis polynomials over `insert 0 C`. -/
noncomputable def frostSimVssCommit {t : ℕ} (P : Subgroup) (C : Finset (ZMod n))
    (shares : C → ZMod n) : Fin t → Subgroup :=
  fun k => frostSimVssAlpha C shares k.val • gen + frostSimVssBeta C k.val • P

/-- Coefficient decomposition of `shamirInterpPoly C shares x` into `frostSimVssAlpha` and
`frostSimVssBeta`. -/
theorem shamirInterpPoly_coeff {C : Finset (ZMod n)} (h0 : (0 : ZMod n) ∉ C)
    (shares : C → ZMod n) (x : ZMod n) (k : ℕ) :
    (shamirInterpPoly C shares x).coeff k =
      frostSimVssAlpha C shares k + frostSimVssBeta C k * x := by
  unfold shamirInterpPoly frostSimVssAlpha frostSimVssBeta
  rw [Lagrange.interpolate_apply, Finset.sum_insert h0, Polynomial.coeff_add,
    Polynomial.finsetSum_coeff]
  have h0_term :
      (Polynomial.C (if hz : (0 : ZMod n) ∈ C then shares ⟨0, hz⟩ else x) *
        Lagrange.basis (insert (0 : ZMod n) C) id 0).coeff k =
      (lagrangeBasis (insert (0 : ZMod n) C) 0).coeff k * x := by
    simp only [h0, ↓reduceDIte, Polynomial.coeff_C_mul]
    unfold lagrangeBasis
    ring
  have hC_sum :
      ∑ z ∈ C,
          (Polynomial.C (if hz : z ∈ C then shares ⟨z, hz⟩ else x) *
            Lagrange.basis (insert (0 : ZMod n) C) id z).coeff k =
        ∑ z ∈ C.attach, shares z * (lagrangeBasis (insert (0 : ZMod n) C) z.1).coeff k := by
    rw [← Finset.sum_attach C]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [z.2, ↓reduceDIte, Polynomial.coeff_C_mul]
    rfl
  rw [h0_term, hC_sum, add_comm]

/-- **Explicit `{gen, P}` Algebraic Representation of Every Simulated Feldman VSS Commitment:**
Every `frostSimVssCommit P C shares k` satisfies `AlgRep P C_k α_k β_k` with zero knowledge of `x`. -/
theorem frostSimVssCommit_algRep {t : ℕ} (P : Subgroup) (C : Finset (ZMod n))
    (shares : C → ZMod n) (k : Fin t) :
    AlgRep P (frostSimVssCommit P C shares k)
      (frostSimVssAlpha C shares k.val) (frostSimVssBeta C k.val) :=
  rfl

/-- **Exact Constant-Term Property of Simulated Feldman VSS (`C_0 = P`):**
For every `P : Subgroup`, every `C` with `0 ∉ C`, and every `shares : C → ZMod n`, the degree-`0`
simulated VSS commitment equals `P` identically. -/
theorem frostSimVssCommit_zero {t : ℕ} (ht : 0 < t) (P : Subgroup)
    (C : Finset (ZMod n)) (h0 : (0 : ZMod n) ∉ C) (shares : C → ZMod n) :
    frostSimVssCommit P C shares ⟨0, ht⟩ = P := by
  unfold frostSimVssCommit frostSimVssAlpha frostSimVssBeta
  have hα : ∑ z ∈ C.attach, shares z * (lagrangeBasis (insert (0 : ZMod n) C) z.1).coeff 0 = 0 := by
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [Polynomial.coeff_zero_eq_eval_zero]
    have hne : z.1 ≠ 0 := fun hz0 => h0 (hz0 ▸ z.2)
    have hev : (lagrangeBasis (insert (0 : ZMod n) C) z.1).eval 0 = 0 :=
      Lagrange.eval_basis_of_ne (v := id) hne (Finset.mem_insert_self 0 C)
    rw [hev, mul_zero]
  have hβ : (lagrangeBasis (insert (0 : ZMod n) C) 0).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact Lagrange.eval_basis_self (v := id) Function.injective_id.injOn (Finset.mem_insert_self 0 C)
  simp only [hα, hβ, zero_smul, one_smul, zero_add]

/-- **Exact `0`-Distance Perfect Simulation of Feldman VSS Commitments:**
For ANY polynomial `f : (ZMod n)[X]` with `f.natDegree < t`, `f.eval 0 = x`, and
`∀ z : C, f.eval z.1 = shares z` (`C.card = t - 1`, `0 ∉ C`), the simulated commitments
`frostSimVssCommit (x • gen) C shares` are **IDENTICALLY EQUAL** to the real Feldman VSS commitments
`fun k => (f.coeff k.val) • gen` (zero statistical distance!). -/
theorem frostSimVssCommit_eq_real {t : ℕ}
    {C : Finset (ZMod n)} (hC_card : C.card = t - 1) (h0 : (0 : ZMod n) ∉ C)
    {shares : C → ZMod n} {x : ZMod n} {f : (ZMod n)[X]}
    (hf_deg : f.natDegree < t) (hf0 : f.eval 0 = x)
    (hfC : ∀ z : C, f.eval z.1 = shares z) :
    frostSimVssCommit (x • gen) C shares = fun k : Fin t => vssCommit f k.val := by
  have hf_eq : f = shamirInterpPoly C shares x := shamir_eq_interpPoly hC_card h0 hf_deg hf0 hfC
  funext k
  unfold frostSimVssCommit vssCommit
  rw [hf_eq, shamirInterpPoly_coeff h0 shares x k.val, add_smul, smul_smul]

/-- Every corrupted participant `z ∈ C`'s simulated share `shares z` passes Feldman VSS verification
against `frostSimVssCommit P C shares` unconditionally! -/
theorem frostSimVssCommit_eval_corrupted {t : ℕ} (ht : 1 ≤ t) (P : Subgroup)
    {C : Finset (ZMod n)} (hC_card : C.card = t - 1) (h0 : (0 : ZMod n) ∉ C)
    (shares : C → ZMod n) (z : C) :
    vssEvalCommit (frostSimVssCommit (t := t) P C shares) z.1 = shares z • gen := by
  let x : ZMod n := scalarEquiv.symm P
  have hx : x • gen = P := scalarEquiv.apply_symm_apply P
  let f := shamirInterpPoly C shares x
  have hreal : frostSimVssCommit P C shares = fun k : Fin t => vssCommit f k.val := by
    rw [← hx]
    exact frostSimVssCommit_eq_real hC_card h0
      (shamirInterpPoly_natDegree_lt ht hC_card h0 shares x)
      (shamirInterpPoly_eval_zero h0 shares x)
      (shamirInterpPoly_eval_mem C shares x)
  rw [hreal, ← feldman_vss_complete f (shamirInterpPoly_natDegree_lt ht hC_card h0 shares x) z.1,
    shamirInterpPoly_eval_mem]

/-! ### 3c. Tight `(t - 1)`-Corruption `FROST` Key-Only AGM Security Reduction -/

/-- Multi-input Feldman-VSS basis collapse: any algebraic nonce commitment `R` over
`{gen, P, C_0, …, C_{t - 1}}` (where `C_k = frostSimVssCommit P C shares k`) collapses directly
into an `AlgRep P` representation over `{gen, P}`. -/
theorem frost_vss_basis_collapse {t : ℕ} {P R : Subgroup}
    {C : Finset (ZMod n)} {shares : C → ZMod n}
    {a₀ b₀ : ZMod n} {γ : Fin t → ZMod n}
    (hRep : R = a₀ • gen + b₀ • P + ∑ k : Fin t, γ k • frostSimVssCommit P C shares k) :
    AlgRep P R
      (a₀ + ∑ k : Fin t, γ k * frostSimVssAlpha C shares k.val)
      (b₀ + ∑ k : Fin t, γ k * frostSimVssBeta C k.val) := by
  unfold AlgRep
  rw [hRep, add_smul, add_smul, Finset.sum_smul, Finset.sum_smul]
  have hsum :
      (∑ k : Fin t, γ k • frostSimVssCommit P C shares k) =
        (∑ k : Fin t, (γ k * frostSimVssAlpha C shares k.val) • gen) +
        (∑ k : Fin t, (γ k * frostSimVssBeta C k.val) • P) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [frostSimVssCommit_algRep P C shares k, smul_add, smul_smul, smul_smul]
  rw [hsum]
  abel

/-- Explicit zero-rewinding AGM discrete-log extractor for `FROST` `(t - 1)`-corruption forgeries. -/
def frostAgmExtract (sgnP a b sgnR c s : ZMod n) : ZMod n :=
  (s - sgnR * a) * (c * sgnP + sgnR * b)⁻¹

/-- **Tight Zero-Rewinding `FROST` `(t - 1)`-Corruption AGM Extraction (`Secp256k1`):**
Given group public key `P = x • gen`, simulated (or identically equal real) Feldman VSS commitments
`vssCs = frostSimVssCommit P C shares`, an algebraic nonce commitment
`R = a₀ • gen + b₀ • P + ∑ k, γ k • vssCs k` (`R ≠ 0`, `pointX R = some r`), and a valid BIP-340
signature `Bip340Verify (evenYRep P) r s c`:
whenever `c * evenYSign P + evenYSign R * b' ≠ 0`, `frostAgmExtract` recovers the exact secret `x`
in a **single algebraic division** with **zero rewinding**. -/
theorem secp256k1_frost_corruption_extract {t : ℕ}
    {x a₀ b₀ c s : ZMod n} {C : Finset (ZMod n)} {shares : C → ZMod n}
    {γ : Fin t → ZMod n} {R : Subgroup}
    (hRep : R = a₀ • gen + b₀ • (x • gen) +
      ∑ k : Fin t, γ k • frostSimVssCommit (x • gen) C shares k)
    (hR_ne : R ≠ 0) {r : ZMod p} (hXR : pointX R = some r)
    (hVer : Bip340Verify (evenYRep (x • gen)) r s c)
    (hden : c * evenYSign (x • gen) +
      evenYSign R * (b₀ + ∑ k : Fin t, γ k * frostSimVssBeta C k.val) ≠ 0) :
    frostAgmExtract (evenYSign (x • gen))
      (a₀ + ∑ k : Fin t, γ k * frostSimVssAlpha C shares k.val)
      (b₀ + ∑ k : Fin t, γ k * frostSimVssBeta C k.val)
      (evenYSign R) c s = x := by
  have hCol := frost_vss_basis_collapse hRep
  have hP_rep : (x • gen : Subgroup) = (0 : ZMod n) • gen + (1 : ZMod n) • (x • gen) := by
    rw [zero_smul, one_smul, zero_add]
  have hden' :
      c * evenYSign (x • gen) * 1 +
        evenYSign R * (b₀ + ∑ k : Fin t, γ k * frostSimVssBeta C k.val) ≠ 0 := by
    simpa only [mul_one] using hden
  have hExt := secp256k1_musig2_keyagg_extract hP_rep hCol hR_ne hXR hVer hden'
  unfold musig2AgmExtract at hExt
  unfold frostAgmExtract
  simpa only [mul_zero, sub_zero, mul_one] using hExt

/-- **Adaptive `(t - 1)`-Corruption `FROST` Key-Only Algebraic Adversary (`t` Threshold, `qH` Queries):**
Statically corrupts any `(t - 1)`-subset `corrupted : Finset (ZMod n)` (`0 ∉ corrupted`), receives
the group public key `P = f(0) • gen`, all `t - 1` corrupted Shamir shares `shares`, and all `t`
Feldman VSS commitments `vssCs : Fin t → Subgroup`, then makes `qH` causal adaptive BIP-340 hash
queries over the **entire** group basis `{gen, P, C_0, …, C_{t - 1}}` before outputting a BIP-340
forgery `(j*, s*)` under `evenYRep P`. -/
structure FrostCorruptionAlgAdversary (t qH : ℕ) where
  corrupted : Finset (ZMod n)
  card_corrupted : corrupted.card = t - 1
  zero_not_mem : (0 : ZMod n) ∉ corrupted
  commit : Subgroup → (corrupted → ZMod n) → (Fin t → Subgroup) →
    Fin qH → (Fin qH → ZMod n) → Subgroup
  coeffG : Subgroup → (corrupted → ZMod n) → (Fin t → Subgroup) →
    Fin qH → (Fin qH → ZMod n) → ZMod n
  coeffP : Subgroup → (corrupted → ZMod n) → (Fin t → Subgroup) →
    Fin qH → (Fin qH → ZMod n) → ZMod n
  coeffVss : Subgroup → (corrupted → ZMod n) → (Fin t → Subgroup) →
    Fin qH → (Fin qH → ZMod n) → (Fin t → ZMod n)
  /-- Causality: hash query `j` depends only on `(P, shares, vssCs)` and earlier challenges `i < j`. -/
  causal : ∀ (P : Subgroup) (shares : corrupted → ZMod n) (vssCs : Fin t → Subgroup)
      (j : Fin qH) (cs₁ cs₂ : Fin qH → ZMod n),
    (∀ i : Fin qH, i.val < j.val → cs₁ i = cs₂ i) →
    commit P shares vssCs j cs₁ = commit P shares vssCs j cs₂ ∧
    coeffG P shares vssCs j cs₁ = coeffG P shares vssCs j cs₂ ∧
    coeffP P shares vssCs j cs₁ = coeffP P shares vssCs j cs₂ ∧
    coeffVss P shares vssCs j cs₁ = coeffVss P shares vssCs j cs₂
  /-- Full multi-input AGM validity over `{gen, P, C_0, …, C_{t - 1}}`. -/
  isAlg : ∀ (P : Subgroup) (shares : corrupted → ZMod n) (vssCs : Fin t → Subgroup)
      (j : Fin qH) (cs : Fin qH → ZMod n),
    commit P shares vssCs j cs =
      coeffG P shares vssCs j cs • gen +
      coeffP P shares vssCs j cs • P +
      ∑ k : Fin t, coeffVss P shares vssCs j cs k • vssCs k
  /-- Chosen forgery hash-query index (or `none` to abort). -/
  chooseIdx : Subgroup → (corrupted → ZMod n) → (Fin t → Subgroup) →
    (Fin qH → ZMod n) → Option (Fin qH)
  /-- Final BIP-340 forgery response scalar `s*`. -/
  respond : Subgroup → (corrupted → ZMod n) → (Fin t → Subgroup) →
    (Fin qH → ZMod n) → ZMod n

namespace FrostCorruptionAlgAdversary

/-- Collapsed `gen`-coefficient `a'_j = a_j + ∑ k, γ_j k * α_k` against simulated VSS commitments. -/
noncomputable def collapsedG {t qH : ℕ} (A : FrostCorruptionAlgAdversary t qH)
    (P : Subgroup) (shares : A.corrupted → ZMod n) (j : Fin qH)
    (cs : Fin qH → ZMod n) : ZMod n :=
  let vssCs := frostSimVssCommit P A.corrupted shares
  A.coeffG P shares vssCs j cs +
    ∑ k : Fin t, A.coeffVss P shares vssCs j cs k * frostSimVssAlpha A.corrupted shares k.val

/-- Collapsed `P`-coefficient `b'_j = b_j + ∑ k, γ_j k * β_k` against simulated VSS commitments. -/
noncomputable def collapsedP {t qH : ℕ} (A : FrostCorruptionAlgAdversary t qH)
    (P : Subgroup) (shares : A.corrupted → ZMod n) (j : Fin qH)
    (cs : Fin qH → ZMod n) : ZMod n :=
  let vssCs := frostSimVssCommit P A.corrupted shares
  A.coeffP P shares vssCs j cs +
    ∑ k : Fin t, A.coeffVss P shares vssCs j cs k * frostSimVssBeta A.corrupted k.val

/-- Event that `A` forges a BIP-340 signature under `evenYRep P` in the simulated-VSS view
(for challenge `P = x • gen` and corrupted shares `shares`). -/
def simForgesAt {t qH : ℕ} (A : FrostCorruptionAlgAdversary t qH)
    (x : ZMod n) (shares : A.corrupted → ZMod n) (cs : Fin qH → ZMod n) : Prop :=
  let P := x • gen
  let vssCs := frostSimVssCommit P A.corrupted shares
  ∃ (j : Fin qH) (r : ZMod p),
    A.chooseIdx P shares vssCs cs = some j ∧
    A.commit P shares vssCs j cs ≠ 0 ∧
    pointX (A.commit P shares vssCs j cs) = some r ∧
    Bip340Verify (evenYRep P) r (A.respond P shares vssCs cs) (cs j)

/-- Event that `A` forges a BIP-340 signature in the **REAL Shamir + Feldman VSS** game, given
actual polynomial coefficients `coeffs : Fin t → ZMod n` (with real polynomial `f := polyOfCoeffs coeffs`,
real shares `f.eval z`, and real Feldman VSS commitments `vssCommit f k`). -/
def realForgesAt {t qH : ℕ} (A : FrostCorruptionAlgAdversary t qH)
    (coeffs : Fin t → ZMod n) (cs : Fin qH → ZMod n) : Prop :=
  let f := polyOfCoeffs coeffs
  let P := f.eval 0 • gen
  let shares : A.corrupted → ZMod n := fun z => f.eval z.1
  let vssCs : Fin t → Subgroup := fun k => vssCommit f k.val
  ∃ (j : Fin qH) (r : ZMod p),
    A.chooseIdx P shares vssCs cs = some j ∧
    A.commit P shares vssCs j cs ≠ 0 ∧
    pointX (A.commit P shares vssCs j cs) = some r ∧
    Bip340Verify (evenYRep P) r (A.respond P shares vssCs cs) (cs j)

/-- **Standalone Zero-Knowledge `FROST` `(t - 1)`-Corruption ECDLP Extractor:**
Takes ONLY the public challenge `P = x • gen` (never `x`, never a secret polynomial `f`!),
uniformly sampled dummy corrupted shares `shares : A.corrupted → ZMod n`, and hash challenges `cs`.
Simulates all `t` Feldman VSS commitments in the exponent via `frostSimVssCommit` and extracts `x`. -/
noncomputable def extract {t qH : ℕ} (A : FrostCorruptionAlgAdversary t qH)
    (P : Subgroup) (shares : A.corrupted → ZMod n) (cs : Fin qH → ZMod n) : ZMod n :=
  let vssCs := frostSimVssCommit P A.corrupted shares
  match A.chooseIdx P shares vssCs cs with
  | none => 0
  | some j =>
    let R := A.commit P shares vssCs j cs
    frostAgmExtract (evenYSign P)
      (A.collapsedG P shares j cs) (A.collapsedP P shares j cs)
      (evenYSign R) (cs j) (A.respond P shares vssCs cs)

/-- Challenge transcripts `cs` on which `A` forges for fixed `(x, shares)`. -/
noncomputable def forgeSetAt {t qH : ℕ} (A : FrostCorruptionAlgAdversary t qH)
    (x : ZMod n) (shares : A.corrupted → ZMod n) : Finset (Fin qH → ZMod n) :=
  open Classical in
  Finset.univ.filter fun cs => A.simForgesAt x shares cs

/-- Challenge transcripts `cs` on which `A.extract` recovers `x` for fixed `(x, shares)`. -/
noncomputable def extractSetAt {t qH : ℕ} (A : FrostCorruptionAlgAdversary t qH)
    (x : ZMod n) (shares : A.corrupted → ZMod n) : Finset (Fin qH → ZMod n) :=
  open Classical in
  Finset.univ.filter fun cs => A.extract (x • gen) shares cs = x

/-- Challenge transcripts `cs` on which `A` forges without extraction for fixed `(x, shares)`. -/
noncomputable def badSetAt {t qH : ℕ} (A : FrostCorruptionAlgAdversary t qH)
    (x : ZMod n) (shares : A.corrupted → ZMod n) : Finset (Fin qH → ZMod n) :=
  open Classical in
  Finset.univ.filter fun cs => A.simForgesAt x shares cs ∧ A.extract (x • gen) shares cs ≠ x

/-- Full sample-space forging set in the **REAL Shamir + Feldman VSS** game over all nonzero-secret
degree-`< t` polynomials (`coeffs ⟨0, ht⟩ ≠ 0`) and hash challenges `cs`. -/
noncomputable def realForgeSpaceSet {t qH : ℕ} (A : FrostCorruptionAlgAdversary t qH)
    (ht : 1 ≤ t) :
    Finset ({coeffs : Fin t → ZMod n // coeffs ⟨0, ht⟩ ≠ 0} × (Fin qH → ZMod n)) :=
  open Classical in
  Finset.univ.filter fun ccs => A.realForgesAt ccs.1.1 ccs.2

/-- Full sample-space forging set in the simulated `(x ≠ 0, shares, cs)` view. -/
noncomputable def simForgeSpaceSet {t qH : ℕ} (A : FrostCorruptionAlgAdversary t qH) :
    Finset (({x : ZMod n // x ≠ 0} × (A.corrupted → ZMod n)) × (Fin qH → ZMod n)) :=
  open Classical in
  Finset.univ.filter fun xscs => A.simForgesAt xscs.1.1.1 xscs.1.2 xscs.2

/-- Full sample-space ECDLP extraction set of the standalone zero-knowledge extractor `A.extract`
over all `(x ≠ 0, shares, cs)`. -/
noncomputable def extractSpaceSet {t qH : ℕ} (A : FrostCorruptionAlgAdversary t qH) :
    Finset (({x : ZMod n // x ≠ 0} × (A.corrupted → ZMod n)) × (Fin qH → ZMod n)) :=
  open Classical in
  Finset.univ.filter fun xscs => A.extract (xscs.1.1.1 • gen) xscs.1.2 xscs.2 = xscs.1.1.1

end FrostCorruptionAlgAdversary

/-- **Per-`(x, shares)` Exact Counting Bound for `FROST` `(t - 1)`-Corruption in the AGM:**
For EVERY secret `x : ZMod n`, EVERY corrupted share vector `shares : A.corrupted → ZMod n`, and
EVERY adaptive adversary `A : FrostCorruptionAlgAdversary t qH`:
1. `n * (A.badSetAt x shares).card ≤ qH * n ^ qH`, and
2. `n * (A.forgeSetAt x shares).card ≤ n * (A.extractSetAt x shares).card + qH * n ^ qH`. -/
theorem secp256k1_frost_corruption_counting_at {t qH : ℕ}
    (A : FrostCorruptionAlgAdversary t qH) (x : ZMod n) (shares : A.corrupted → ZMod n) :
    n * (A.badSetAt x shares).card ≤ qH * n ^ qH ∧
    n * (A.forgeSetAt x shares).card ≤ n * (A.extractSetAt x shares).card + qH * n ^ qH := by
  classical
  set P : Subgroup := x • gen
  set vssCs : Fin t → Subgroup := frostSimVssCommit P A.corrupted shares
  let target : Fin qH → (Fin qH → ZMod n) → ZMod n := fun j cs =>
    -(evenYSign (A.commit P shares vssCs j cs) * A.collapsedP P shares j cs) * evenYSign P
  let hitSet : Fin qH → Finset (Fin qH → ZMod n) := fun j =>
    Finset.univ.filter fun cs => cs j = target j cs
  have hbad_sub : A.badSetAt x shares ⊆ (Finset.univ : Finset (Fin qH)).biUnion hitSet := by
    intro cs hcs
    unfold FrostCorruptionAlgAdversary.badSetAt at hcs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcs
    rcases hcs with ⟨⟨j, r, hj_idx, hR_ne, hXR, hVer⟩, hExt_ne⟩
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
    simp only [hitSet, Finset.mem_filter, Finset.mem_univ, true_and]
    have hden0 :
        cs j * evenYSign P +
          evenYSign (A.commit P shares vssCs j cs) * A.collapsedP P shares j cs = 0 := by
      by_contra hden
      apply hExt_ne
      unfold FrostCorruptionAlgAdversary.extract
      dsimp only
      change (match A.chooseIdx P shares vssCs cs with
        | none => 0
        | some j' =>
          frostAgmExtract (evenYSign P)
            (A.collapsedG P shares j' cs) (A.collapsedP P shares j' cs)
            (evenYSign (A.commit P shares vssCs j' cs)) (cs j')
            (A.respond P shares vssCs cs)) = x
      rw [hj_idx]
      unfold FrostCorruptionAlgAdversary.collapsedG FrostCorruptionAlgAdversary.collapsedP at hden ⊢
      exact secp256k1_frost_corruption_extract (A.isAlg P shares vssCs j cs)
        hR_ne hXR hVer hden
    dsimp only [target]
    have hsqP : evenYSign P * evenYSign P = 1 := evenYSign_mul_self P
    linear_combination evenYSign P * hden0 - cs j * hsqP
  have hhit_card : ∀ j : Fin qH, n * (hitSet j).card ≤ n ^ qH := fun j =>
    card_causal_hit_le j (target j) fun cs₁ cs₂ hlt => by
      have hc := A.causal P shares vssCs j cs₁ cs₂ hlt
      dsimp only [target]
      unfold FrostCorruptionAlgAdversary.collapsedP
      dsimp only
      change -(evenYSign (A.commit P shares vssCs j cs₁) *
          (A.coeffP P shares vssCs j cs₁ +
            ∑ k : Fin t, A.coeffVss P shares vssCs j cs₁ k *
              frostSimVssBeta A.corrupted k.val)) * evenYSign P =
        -(evenYSign (A.commit P shares vssCs j cs₂) *
          (A.coeffP P shares vssCs j cs₂ +
            ∑ k : Fin t, A.coeffVss P shares vssCs j cs₂ k *
              frostSimVssBeta A.corrupted k.val)) * evenYSign P
      rw [hc.1, hc.2.2.1, hc.2.2.2]
  have hbad_le : n * (A.badSetAt x shares).card ≤ qH * n ^ qH := by
    calc n * (A.badSetAt x shares).card
        ≤ n * ((Finset.univ : Finset (Fin qH)).biUnion hitSet).card :=
          Nat.mul_le_mul_left n (Finset.card_le_card hbad_sub)
      _ ≤ n * ∑ j : Fin qH, (hitSet j).card :=
          Nat.mul_le_mul_left n Finset.card_biUnion_le
      _ = ∑ j : Fin qH, n * (hitSet j).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _j : Fin qH, n ^ qH := Finset.sum_le_sum fun j _ => hhit_card j
      _ = qH * n ^ qH := by simp
  have hforge_sub : A.forgeSetAt x shares ⊆ A.extractSetAt x shares ∪ A.badSetAt x shares := by
    intro cs hcs
    unfold FrostCorruptionAlgAdversary.forgeSetAt at hcs
    unfold FrostCorruptionAlgAdversary.extractSetAt FrostCorruptionAlgAdversary.badSetAt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcs
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hExt : A.extract P shares cs = x
    · left; exact hExt
    · right; exact ⟨hcs, hExt⟩
  have hforge_le :
      n * (A.forgeSetAt x shares).card ≤
        n * (A.extractSetAt x shares).card + qH * n ^ qH := by
    have h1 : (A.forgeSetAt x shares).card ≤
        (A.extractSetAt x shares).card + (A.badSetAt x shares).card :=
      (Finset.card_le_card hforge_sub).trans (Finset.card_union_le _ _)
    calc n * (A.forgeSetAt x shares).card
        ≤ n * ((A.extractSetAt x shares).card + (A.badSetAt x shares).card) :=
          Nat.mul_le_mul_left n h1
      _ = n * (A.extractSetAt x shares).card + n * (A.badSetAt x shares).card := Nat.mul_add _ _ _
      _ ≤ n * (A.extractSetAt x shares).card + qH * n ^ qH := Nat.add_le_add_left hbad_le _
  exact ⟨hbad_le, hforge_le⟩

private noncomputable def shamirNonzeroEquiv {t : ℕ} (ht : 1 ≤ t)
    (C : Finset (ZMod n)) (hC_card : C.card = t - 1) (h0 : (0 : ZMod n) ∉ C) :
    {coeffs : Fin t → ZMod n // coeffs ⟨0, ht⟩ ≠ 0} ≃
      {x : ZMod n // x ≠ 0} × (C → ZMod n) where
  toFun c :=
    (⟨(shamir_privacy_bijection ht C hC_card h0 c.1).1, by
      have h : (shamir_privacy_bijection ht C hC_card h0 c.1).1 = c.1 ⟨0, ht⟩ :=
        eval_zero_polyOfCoeffs ht c.1
      rw [h]
      exact c.2⟩,
     (shamir_privacy_bijection ht C hC_card h0 c.1).2)
  invFun xs :=
    ⟨(shamir_privacy_bijection ht C hC_card h0).symm (xs.1.1, xs.2), by
      have he := (shamir_privacy_bijection ht C hC_card h0).apply_symm_apply (xs.1.1, xs.2)
      have h : (shamir_privacy_bijection ht C hC_card h0
          ((shamir_privacy_bijection ht C hC_card h0).symm (xs.1.1, xs.2))).1 = xs.1.1 :=
        congrArg Prod.fst he
      have h0' :
          (shamir_privacy_bijection ht C hC_card h0
            ((shamir_privacy_bijection ht C hC_card h0).symm (xs.1.1, xs.2))).1 =
          ((shamir_privacy_bijection ht C hC_card h0).symm (xs.1.1, xs.2)) ⟨0, ht⟩ :=
        eval_zero_polyOfCoeffs ht _
      rw [← h0', h]
      exact xs.1.2⟩
  left_inv c := Subtype.ext ((shamir_privacy_bijection ht C hC_card h0).symm_apply_apply c.1)
  right_inv xs := by
    have he := (shamir_privacy_bijection ht C hC_card h0).apply_symm_apply (xs.1.1, xs.2)
    have h1 : (shamir_privacy_bijection ht C hC_card h0
        ((shamir_privacy_bijection ht C hC_card h0).symm (xs.1.1, xs.2))).1 = xs.1.1 :=
      congrArg Prod.fst he
    have h2 : (shamir_privacy_bijection ht C hC_card h0
        ((shamir_privacy_bijection ht C hC_card h0).symm (xs.1.1, xs.2))).2 = xs.2 :=
      congrArg Prod.snd he
    exact Prod.ext (Subtype.ext h1) h2

private theorem frost_realForgesAt_iff_sim {t qH : ℕ}
    (A : FrostCorruptionAlgAdversary t qH) (ht : 1 ≤ t)
    (c : {coeffs : Fin t → ZMod n // coeffs ⟨0, ht⟩ ≠ 0}) (cs : Fin qH → ZMod n) :
    A.realForgesAt c.1 cs ↔
      A.simForgesAt
        (shamirNonzeroEquiv ht A.corrupted A.card_corrupted A.zero_not_mem c).1.1
        (shamirNonzeroEquiv ht A.corrupted A.card_corrupted A.zero_not_mem c).2 cs := by
  have hdeg := natDegree_polyOfCoeffs_lt ht c.1
  have hvss :
      frostSimVssCommit ((polyOfCoeffs c.1).eval 0 • gen) A.corrupted
        (fun z : A.corrupted => (polyOfCoeffs c.1).eval z.1) =
        fun k : Fin t => vssCommit (polyOfCoeffs c.1) k.val :=
    frostSimVssCommit_eq_real A.card_corrupted A.zero_not_mem hdeg rfl (fun _ => rfl)
  change A.realForgesAt c.1 cs ↔
    A.simForgesAt ((polyOfCoeffs c.1).eval 0) (fun z : A.corrupted => (polyOfCoeffs c.1).eval z.1) cs
  unfold FrostCorruptionAlgAdversary.realForgesAt FrostCorruptionAlgAdversary.simForgesAt
  dsimp only
  rw [hvss]

/-- **Exact `0`-Distance Equivalence Between Real Shamir/Feldman-VSS Forgeries and Simulated-VSS
Forgeries:** `(A.realForgeSpaceSet ht).card = A.simForgeSpaceSet.card`. -/
theorem card_frost_realForgeSpaceSet_eq_sim {t qH : ℕ}
    (A : FrostCorruptionAlgAdversary t qH) (ht : 1 ≤ t) :
    (A.realForgeSpaceSet ht).card = A.simForgeSpaceSet.card := by
  unfold FrostCorruptionAlgAdversary.realForgeSpaceSet FrostCorruptionAlgAdversary.simForgeSpaceSet
  refine card_filter_eq_of_equiv_pred _ _
    (Equiv.prodCongr (shamirNonzeroEquiv ht A.corrupted A.card_corrupted A.zero_not_mem)
      (Equiv.refl (Fin qH → ZMod n))) ?_
  rintro ⟨c, cs⟩
  exact frost_realForgesAt_iff_sim A ht c cs

/-- Exact cardinality of the simulated `FROST` `(t - 1)`-corruption sample space
`({x ≠ 0} × (C → ZMod n)) × (ZMod n) ^ qH`. -/
theorem card_frostSimSpace {t : ℕ} (C : Finset (ZMod n)) (hC : C.card = t - 1) (qH : ℕ) :
    Fintype.card (({x : ZMod n // x ≠ 0} × (C → ZMod n)) × (Fin qH → ZMod n)) =
      (n - 1) * n ^ (t - 1) * n ^ qH := by
  rw [Fintype.card_prod, Fintype.card_prod, card_nonzero_zmod_n_of, Fintype.card_fun, ZMod.card,
    Fintype.card_coe, hC, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Exact cardinality of the real Shamir/Feldman-VSS `FROST` sample space
`{coeffs : Fin t → ZMod n // coeffs 0 ≠ 0} × (ZMod n) ^ qH`. -/
theorem card_frostRealSpace {t : ℕ} (ht : 1 ≤ t) (qH : ℕ) :
    Fintype.card ({coeffs : Fin t → ZMod n // coeffs ⟨0, ht⟩ ≠ 0} × (Fin qH → ZMod n)) =
      (n - 1) * n ^ (t - 1) * n ^ qH := by
  let k0 : Fin t := ⟨0, ht⟩
  let e : {coeffs : Fin t → ZMod n // coeffs k0 ≠ 0} ≃
      {x : ZMod n // x ≠ 0} × ({k : Fin t // k ≠ k0} → ZMod n) :=
    { toFun := fun c => (⟨c.1 k0, c.2⟩, fun k => c.1 k.1)
      invFun := fun xr =>
        ⟨fun k => if hk : k = k0 then xr.1.1 else xr.2 ⟨k, hk⟩, by
          simp only [↓reduceDIte]
          exact xr.1.2⟩
      left_inv := fun c => by
        apply Subtype.ext
        funext k
        by_cases hk : k = k0
        · subst hk; simp
        · simp [hk]
      right_inv := fun xr => by
        refine Prod.ext (Subtype.ext ?_) ?_
        · simp
        · funext k
          simp [k.2] }
  rw [Fintype.card_prod, Fintype.card_congr e, Fintype.card_prod, card_nonzero_zmod_n_of,
    Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- **Tight Full-Space `(t - 1)`-Corruption `FROST` (`RFC 9591`) AGM Security Reduction (`Secp256k1`):**
For EVERY threshold `t ≥ 1`, EVERY adaptive algebraic adversary `A : FrostCorruptionAlgAdversary t qH`
corrupting ANY `t - 1` participants (`0 ∉ A.corrupted`) and observing their real Shamir shares AND
all `t` real Feldman VSS commitments `C_0 = P, C_1, …, C_{t - 1}`:
over `totalSpace := (n - 1) * n ^ (t - 1) * n ^ qH` (the exact size of the real nonzero-secret
Shamir-polynomial × RO-challenge space AND the simulated extractor space):
1. Exact multiplication-only `ℕ` bound:
   `n * realForgeCount ≤ n * standaloneExtractCount + qH * totalSpace`.
2. Tight `ℚ` probability bound (zero rewinding, zero statistical error, zero `t` loss):
   $$\Pr_{\text{real VSS}}[\text{FROST } (t-1)\text{-corruption forge}]
     \le \Pr_{\text{sim}}[\text{extract } x] + \frac{q_H}{n}.$$ -/
theorem secp256k1_frost_corruption_agm_bound {t qH : ℕ} (ht : 1 ≤ t)
    (A : FrostCorruptionAlgAdversary t qH) :
    let totalSpace : ℕ := (n - 1) * n ^ (t - 1) * n ^ qH
    n * (A.realForgeSpaceSet ht).card ≤
      n * A.extractSpaceSet.card + qH * totalSpace ∧
    ((A.realForgeSpaceSet ht).card : ℚ) / (totalSpace : ℚ) ≤
      (A.extractSpaceSet.card : ℚ) / (totalSpace : ℚ) + (qH : ℚ) / (n : ℚ) := by
  classical
  intro totalSpace
  have hreal_eq : (A.realForgeSpaceSet ht).card = A.simForgeSpaceSet.card :=
    card_frost_realForgeSpaceSet_eq_sim A ht
  have hforge_sum :
      A.simForgeSpaceSet.card =
        ∑ xs : {x : ZMod n // x ≠ 0} × (A.corrupted → ZMod n),
          (A.forgeSetAt xs.1.1 xs.2).card := by
    unfold FrostCorruptionAlgAdversary.simForgeSpaceSet FrostCorruptionAlgAdversary.forgeSetAt
    exact card_filter_prod_eq_sum _
  have hextract_sum :
      A.extractSpaceSet.card =
        ∑ xs : {x : ZMod n // x ≠ 0} × (A.corrupted → ZMod n),
          (A.extractSetAt xs.1.1 xs.2).card := by
    unfold FrostCorruptionAlgAdversary.extractSpaceSet FrostCorruptionAlgAdversary.extractSetAt
    exact card_filter_prod_eq_sum _
  have hxs_card :
      Fintype.card ({x : ZMod n // x ≠ 0} × (A.corrupted → ZMod n)) = (n - 1) * n ^ (t - 1) := by
    rw [Fintype.card_prod, card_nonzero_zmod_n_of, Fintype.card_fun, ZMod.card,
      Fintype.card_coe, A.card_corrupted]
  have hnat :
      n * (A.realForgeSpaceSet ht).card ≤ n * A.extractSpaceSet.card + qH * totalSpace := by
    rw [hreal_eq, hforge_sum, hextract_sum, Finset.mul_sum, Finset.mul_sum]
    calc ∑ xs : {x : ZMod n // x ≠ 0} × (A.corrupted → ZMod n),
            n * (A.forgeSetAt xs.1.1 xs.2).card
        ≤ ∑ xs : {x : ZMod n // x ≠ 0} × (A.corrupted → ZMod n),
            (n * (A.extractSetAt xs.1.1 xs.2).card + qH * n ^ qH) :=
          Finset.sum_le_sum fun xs _ =>
            (secp256k1_frost_corruption_counting_at A xs.1.1 xs.2).2
      _ = (∑ xs : {x : ZMod n // x ≠ 0} × (A.corrupted → ZMod n),
            n * (A.extractSetAt xs.1.1 xs.2).card) +
            ∑ _xs : {x : ZMod n // x ≠ 0} × (A.corrupted → ZMod n), qH * n ^ qH :=
          Finset.sum_add_distrib
      _ = (∑ xs : {x : ZMod n // x ≠ 0} × (A.corrupted → ZMod n),
            n * (A.extractSetAt xs.1.1 xs.2).card) +
            ((n - 1) * n ^ (t - 1)) * (qH * n ^ qH) := by
          rw [Finset.sum_const, Finset.card_univ, hxs_card, smul_eq_mul]
      _ = (∑ xs : {x : ZMod n // x ≠ 0} × (A.corrupted → ZMod n),
            n * (A.extractSetAt xs.1.1 xs.2).card) +
            qH * totalSpace := by dsimp only [totalSpace]; ring
  refine ⟨hnat, ?_⟩
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr n_prime.pos
  have hgt := two_lt_n
  have hts_pos_nat : 0 < totalSpace := by
    dsimp only [totalSpace]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos n_prime.pos)) (Nat.pow_pos n_prime.pos)
  have hts_pos : (0 : ℚ) < (totalSpace : ℚ) := Nat.cast_pos.mpr hts_pos_nat
  have hcnt :
      (n : ℚ) * ((A.realForgeSpaceSet ht).card : ℚ) ≤
        (n : ℚ) * (A.extractSpaceSet.card : ℚ) + (qH : ℚ) * (totalSpace : ℚ) := by
    exact_mod_cast hnat
  exact rat_div_le_of_mul_le hn_pos hts_pos hcnt

/-! ## 4. Concrete `Secp256k1.n` Taproot Key-Tweak & `FROST` Security Closure -/

/-- **Concrete `Secp256k1.n` Taproot TapTweak & `FROST` Security Instantiation:**
Instantiates the complete Taproot key-tweaking and threshold-Schnorr protocol stack on Bitcoin's
exact 256-bit group order `Secp256k1.n > 2 ^ 255`:
1. **`BIP-341` TapTweak AGM Bound** (for ANY number `qT` of Taproot script-tree tweaks and any
   hash budget `qH ≤ 2¹²⁸`): `forgeProb < extractProb + 2⁻¹²⁷` (zero `qT` loss!).
2. **`FROST` (`RFC 9591`) `(t - 1)`-Corruption Real-VSS AGM Bound** (for ANY threshold `t ≥ 1` and
   any hash budget `qH ≤ 2¹²⁸`): `realForgeProb < standaloneExtractProb + 2⁻¹²⁷` (zero statistical
   error, zero `t` loss!).
3. **Unconditional `BIP-341` Unhashed-Tweak Commitment-Collision Witness** (sharpness): every
   even-`Y` internal key `P₁` and tweak `t₁` admits a distinct even-`Y` `(P₂, t₂) ≠ (P₁, t₁)`
   producing the exact same Taproot output key `Q`.
4. **Perfect Information-Theoretic `(t - 1)`-Privacy of Shamir Secret Sharing**: for every `t ≥ 1`,
   every `(t - 1)`-subset `C` (`0 ∉ C`), every share vector `vals`, and every candidate secret `x`,
   exactly `1` degree-`< t` polynomial matches `(x, vals)`.

*Model scope note:* Items (1)–(2) are proved in the static-corruption / key-only AGM + ROM
(`qS = 0`). Full concurrent interactive multi-session threshold signing security for `FROST`
(against parallel ROS attacks) additionally requires AOMDL on top of two-nonce binding. -/
theorem secp256k1_taproot_frost_concrete_bounds :
    (∀ (qT qH : ℕ) (_hqH : qH ≤ 2 ^ 128) (A : TapTweakAlgAdversary qT qH)
        (tsOf : Subgroup → Fin qT → ZMod n),
      let totalSpace : ℕ := (n - 1) * n ^ qH
      ((A.forgePairSetOf tsOf).card : ℚ) / (totalSpace : ℚ) <
        ((A.extractPairSetOf tsOf).card : ℚ) / (totalSpace : ℚ) + 1 / (2 ^ 127 : ℚ)) ∧
    (∀ (t qH : ℕ) (ht : 1 ≤ t) (_hqH : qH ≤ 2 ^ 128) (A : FrostCorruptionAlgAdversary t qH),
      let totalSpace : ℕ := (n - 1) * n ^ (t - 1) * n ^ qH
      ((A.realForgeSpaceSet ht).card : ℚ) / (totalSpace : ℚ) <
        (A.extractSpaceSet.card : ℚ) / (totalSpace : ℚ) + 1 / (2 ^ 127 : ℚ)) ∧
    (∀ (P₁ : Subgroup) (t₁ : ZMod n), hasEvenY P₁ = true →
      ∃ (P₂ : Subgroup) (t₂ : ZMod n),
        hasEvenY P₂ = true ∧ P₁ ≠ P₂ ∧ t₁ ≠ t₂ ∧ (P₁, t₁) ≠ (P₂, t₂) ∧
        tapTweakPubKey P₁ t₁ = tapTweakPubKey P₂ t₂) ∧
    (∀ (t : ℕ) (_ht : 1 ≤ t) (C : Finset (ZMod n)) (_hC : C.card = t - 1) (_h0 : (0 : ZMod n) ∉ C)
        (vals : C → ZMod n) (x : ZMod n),
      (open Classical in
        (Finset.univ.filter fun coeffs : Fin t → ZMod n =>
          (polyOfCoeffs coeffs).eval 0 = x ∧
          ∀ z : C, (polyOfCoeffs coeffs).eval z.1 = vals z).card) = 1) := by
  refine ⟨?_, ?_, fun P₁ t₁ hE₁ => bip341_unhashed_tweak_exists_collision P₁ t₁ hE₁,
    fun _ ht C hC h0 vals x => (shamir_privacy_card_eq ht C hC h0 vals).1 x⟩
  · intro qT qH hqH A tsOf totalSpace
    have h1 := (secp256k1_bip341_taptweak_agm_bound A tsOf).2
    have h2 := secp256k1_slack_lt_inv_pow127 hqH
    linarith
  · intro t qH ht hqH A totalSpace
    have h1 := (secp256k1_frost_corruption_agm_bound ht A).2
    have h2 := secp256k1_slack_lt_inv_pow127 hqH
    linarith

end RhoFloor.TaprootTweakAndFrost
