module

public import RhoFloor.Secp256k1
public import RhoFloor.SmallBiasExtractorFloor
public import Mathlib.Data.Fintype.Pi

/-!
# Zero-Knowledge Sigma Protocols, CDS `OR`-Composition, Schnorr ID, Chaum–Pedersen DLEQ & Pedersen Commitments on Bitcoin's `secp256k1`

This module formalizes the mathematical theory of 3-move interactive Zero-Knowledge Sigma protocols
and cryptographic commitments directly over Bitcoin's prime-order cyclic subgroup
`Secp256k1.Subgroup`, using exact finite probability distributions (`SubmodularEntropyFloor.FinDist`)
and total variation distance (`SmallBiasExtractorFloor.tvDist`):

1. **Section 1 — General 3-Move Sigma Protocol Framework (`SigmaProtocol`):**
   * `SigmaProtocol Stmt Wit Comm Chal Resp` with witness relation `R`, prover first-move `commit`,
     prover response `respond`, and verifier `verify : Stmt → Comm → Chal → Resp → Bool`.
   * Core security properties:
     - **Perfect Completeness (`IsComplete`)**: every valid `(x, w)` with `R x w` accepts for all
       prover nonces and all verifier challenges.
     - **`2`-Special Soundness (`HasSpecialSoundness`)**: explicit extractor `extract` recovering a
       valid witness `R x w` from any two accepting transcripts `(a, e₁, z₁)` and `(a, e₂, z₂)`
       with `e₁ ≠ e₂`.
     - **Perfect Honest-Verifier Zero-Knowledge (`IsPerfectHVZK`)**: explicit simulator `sim`
       always producing accepting transcripts such that for every valid `(x, w)` and every
       challenge `e`, the real and simulated transcript distributions have exact `0` total
       variation distance (`TV = 0`), plus joint-transcript `HVZK` over uniform challenges.
   * **Soundness & Knowledge-Extraction Bounds**:
     - `sigma_false_stmt_at_most_one_challenge` & `sigma_cheating_prover_prob_le`: on any false
       statement `¬ ∃ w, R x w` and any cheating first message `a`, at most `1` challenge accepts,
       so cheating success probability is `≤ 1 / |Chal|` (extended to arbitrary randomized cheating
       provers in `sigma_randomized_cheating_prover_prob_le`).
     - `sigma_knowledge_soundness_dichotomy`, `sigma_rewinding_extraction_prob`, and
       `sigma_randomized_rewinding_extraction_prob`: exact rewinding extraction bound
       `ε · (ε - 1 / |Chal|) ≤ Pr[rewinding extracts valid witness]` for every (possibly true)
       statement and every deterministic or randomized prover.
   * **Parallel Repetition (`sigmaParallelRep`)**: `k`-fold parallel repetition preserves
     completeness, `2`-special soundness (`0 < k`), and perfect `HVZK` (`TV = 0`), driving
     cheating soundness down to `≤ 1 / |Chal|^k`.
   * **General Sigma Composers (`sigmaAND` & Cramer–Damgård–Schoenmakers `sigmaOR`)**:
     - `sigmaAND` proves `R₁ x₁ w₁ ∧ R₂ x₂ w₂` simultaneously, preserving completeness, `2`-special
       soundness, and perfect `HVZK` (`TV = 0`).
     - `sigmaOR` (CDS 1994) proves `R₁ x₁ w₁ ∨ R₂ x₂ w₂` over any additive challenge group `Chal`
       without revealing which witness is known: preserves completeness, `2`-special soundness,
       perfect `HVZK` (`TV = 0`), and **exact Witness Indistinguishability**
       (`sigmaOR_witness_indistinguishable`: transcripts using `w₁` vs `w₂` have `TV = 0`).

2. **Section 2 — Schnorr Identification Protocol & 1-of-2 Ring Proof on `Secp256k1.Subgroup`:**
   * `schnorrSigma` for `k • gen = Q`, proving `schnorrSigma_complete`,
     `schnorrSigma_specialSound`, `schnorrSigma_perfectHVZK` (via explicit bijection
     `r ↦ r + e * k`, giving `TV = 0`), and `schnorrSigma_cheating_prob_lt_2pow_neg255`
     (soundness error `1 / Secp256k1.n < 2⁻²⁵⁵`, knowledge-soundness dichotomy, and exact
     rewinding extraction bound).
   * Concrete 1-of-2 ring proof `secp256k1_oneOfTwo_dlog_zk` via `sigmaOR schnorrSigma schnorrSigma`
     proving knowledge of the discrete log of either `Q₁` or `Q₂` with exact witness
     indistinguishability (`TV = 0`) and soundness `< 2⁻²⁵⁵`.

3. **Section 3 — Chaum–Pedersen DLEQ Protocol on `Secp256k1.Subgroup`:**
   * `chaumPedersenSigma` proving `k • G₁ = H₁ ∧ k • G₂ = H₂` ("same secret clock shift across
     two clocks" — the core Sigma protocol underlying Bitcoin Silent Payments, VRFs, and adaptor
     signatures): `chaumPedersen_complete`, `chaumPedersen_specialSound`,
     `chaumPedersen_perfectHVZK` (`TV = 0`), `chaumPedersen_cheating_prob_lt_2pow_neg255`,
     and non-vacuous false-statement soundness `chaumPedersen_false_stmt_soundness`.

4. **Section 4 — Pedersen Commitments on `Secp256k1.Subgroup`:**
   * `pedersenCommit H m r := m • gen + r • H`.
   * **Information-Theoretic Perfect Hiding (`pedersen_perfectly_hiding`,
     `pedersen_perfect_secrecy_indep`)**: for every `H ≠ 0` and any `m₁, m₂`, the commitment
     distribution is exact uniform on `Secp256k1.Subgroup` (`TV = 0`) and statistically independent
     of any message prior.
   * **Exact ECDLP Computational Binding (`pedersen_binding_extracts_dlog`,
     `pedersen_dlog_breaks_binding`)**: any collision `C(m₁, r₁) = C(m₂, r₂)` with `m₁ ≠ m₂`
     forces `r₁ ≠ r₂` and explicitly computes `((m₁ - m₂) * (r₂ - r₁)⁻¹) • gen = H`.
   * **Homomorphic Addition (`pedersen_add`, `pedersen_sum`)** for Confidential Transactions /
     Mimblewimble, plus the **Okamoto / Pedersen Opening Sigma Protocol** (`pedersenOpeningSigma`):
     complete, `2`-special sound, perfect `HVZK` (`TV = 0`), witness-indistinguishable (`TV = 0`),
     and soundness `< 2⁻²⁵⁵`.
-/

@[expose] public section
noncomputable section

namespace RhoFloor.ZeroKnowledgeSigmaFloor

open RhoFloor.Secp256k1
open RhoFloor.SubmodularEntropyFloor
open RhoFloor.SmallBiasExtractorFloor
open scoped BigOperators

/-! ## Section 0 — Finite Distribution & Bijection Toolkit -/

/-- Mapping the uniform distribution through an explicit bijection `e : Ω₁ ≃ Ω₂` before `f`
leaves `sampleDist` completely unchanged. -/
theorem sampleDist_comp_equiv {Ω₁ Ω₂ α : Type*} [Fintype Ω₁] [Nonempty Ω₁]
    [Fintype Ω₂] [Nonempty Ω₂] [Fintype α]
    (e : Ω₁ ≃ Ω₂) (f : Ω₂ → α) :
    sampleDist (f ∘ e) = sampleDist f := by
  classical
  apply finDist_ext
  intro x
  rw [sampleDist_p, sampleDist_p, Fintype.card_congr e]
  congr 1
  norm_cast
  refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hw ⊢
    exact hw
  · intro w₁ _ w₂ _ h
    exact e.injective h
  · intro w₂ hw₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₂
    refine ⟨e.symm w₂, ?_, e.apply_symm_apply w₂⟩
    simp [hw₂]

/-- If an explicit bijection `e : Ω₁ ≃ Ω₂` intertwines `f` and `g` (`g (e ω) = f ω`), then
`sampleDist f = sampleDist g` and their total variation distance is exact `0`. -/
theorem sampleDist_eq_of_equiv {Ω₁ Ω₂ α : Type*} [Fintype Ω₁] [Nonempty Ω₁]
    [Fintype Ω₂] [Nonempty Ω₂] [Fintype α]
    {f : Ω₁ → α} {g : Ω₂ → α} (e : Ω₁ ≃ Ω₂) (h : ∀ ω : Ω₁, g (e ω) = f ω) :
    sampleDist f = sampleDist g := by
  have hcomp : f = g ∘ e := funext fun ω => (h ω).symm
  rw [hcomp]
  exact sampleDist_comp_equiv e g

theorem tvDist_sampleDist_eq_zero_of_equiv {Ω₁ Ω₂ α : Type*} [Fintype Ω₁] [Nonempty Ω₁]
    [Fintype Ω₂] [Nonempty Ω₂] [Fintype α]
    {f : Ω₁ → α} {g : Ω₂ → α} (e : Ω₁ ≃ Ω₂) (h : ∀ ω : Ω₁, g (e ω) = f ω) :
    tvDist (sampleDist f) (sampleDist g) = 0 :=
  (tvDist_eq_zero_iff _ _).mpr (sampleDist_eq_of_equiv e h)

/-- Sampling uniformly through any bijection `f : Ω → α` yields the exact uniform distribution on `α`. -/
theorem sampleDist_eq_uniform_of_bijective {Ω α : Type*} [Fintype Ω] [Nonempty Ω]
    [Fintype α] [Nonempty α] {f : Ω → α} (hf : Function.Bijective f) :
    sampleDist f = uniform α := by
  let e : Ω ≃ α := Equiv.ofBijective f hf
  have h1 : sampleDist f = sampleDist (id : α → α) :=
    sampleDist_eq_of_equiv e (fun _ => rfl)
  rw [h1]
  classical
  apply finDist_ext
  intro x
  rw [sampleDist_p, uniform_p]
  have hcard : (Finset.univ.filter fun w : α => w = x).card = 1 := by
    have hfilt : (Finset.univ.filter fun w : α => w = x) = {x} := by
      ext w
      simp
    rw [hfilt, Finset.card_singleton]
  simp [hcard, div_eq_mul_inv]

/-- Product distribution commutes with componentwise maps:
`prodDist (D₁.map f₁) (D₂.map f₂) = (prodDist D₁ D₂).map (Prod.map f₁ f₂)`. -/
theorem prodDist_map_pair {Ω₁ Ω₂ α₁ α₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    [Fintype α₁] [Fintype α₂]
    (D₁ : FinDist Ω₁) (D₂ : FinDist Ω₂) (f₁ : Ω₁ → α₁) (f₂ : Ω₂ → α₂) :
    (prodDist D₁ D₂).map (fun p => (f₁ p.1, f₂ p.2)) = prodDist (D₁.map f₁) (D₂.map f₂) := by
  classical
  apply finDist_ext
  rintro ⟨y₁, y₂⟩
  rw [finDist_map_p, prodDist_p, finDist_map_p, finDist_map_p]
  simp only [prodDist_p]
  have hfilt :
      Finset.univ.filter (fun p : Ω₁ × Ω₂ => (f₁ p.1, f₂ p.2) = (y₁, y₂)) =
        (Finset.univ.filter fun x₁ : Ω₁ => f₁ x₁ = y₁) ×ˢ
          (Finset.univ.filter fun x₂ : Ω₂ => f₂ x₂ = y₂) := by
    ext ⟨x₁, x₂⟩
    simp
  rw [hfilt, Finset.sum_product, Finset.sum_mul_sum]

/-- Independent product sampling of two maps equals `prodDist` of their `sampleDist`s. -/
theorem sampleDist_prod_map {Ω₁ Ω₂ α₁ α₂ : Type*} [Fintype Ω₁] [Nonempty Ω₁]
    [Fintype Ω₂] [Nonempty Ω₂] [Fintype α₁] [Fintype α₂]
    (f₁ : Ω₁ → α₁) (f₂ : Ω₂ → α₂) :
    sampleDist (fun p : Ω₁ × Ω₂ => (f₁ p.1, f₂ p.2)) = prodDist (sampleDist f₁) (sampleDist f₂) := by
  unfold sampleDist
  rw [← uniform_prod_eq Ω₁ Ω₂]
  exact prodDist_map_pair (uniform Ω₁) (uniform Ω₂) f₁ f₂

/-- Post-composing a product of independent samples preserves distributional equality. -/
theorem sampleDist_prod_map_post {Ω₁ Ω₂ Ω₁' Ω₂' α₁ α₂ β : Type*}
    [Fintype Ω₁] [Nonempty Ω₁] [Fintype Ω₂] [Nonempty Ω₂]
    [Fintype Ω₁'] [Nonempty Ω₁'] [Fintype Ω₂'] [Nonempty Ω₂']
    [Fintype α₁] [Fintype α₂] [Fintype β]
    {f₁ : Ω₁ → α₁} {g₁ : Ω₁' → α₁} {f₂ : Ω₂ → α₂} {g₂ : Ω₂' → α₂}
    (h₁ : sampleDist f₁ = sampleDist g₁) (h₂ : sampleDist f₂ = sampleDist g₂)
    (post : α₁ × α₂ → β) :
    sampleDist (fun p : Ω₁ × Ω₂ => post (f₁ p.1, f₂ p.2)) =
      sampleDist (fun q : Ω₁' × Ω₂' => post (g₁ q.1, g₂ q.2)) := by
  change (uniform (Ω₁ × Ω₂)).map (post ∘ fun p : Ω₁ × Ω₂ => (f₁ p.1, f₂ p.2)) =
    (uniform (Ω₁' × Ω₂')).map (post ∘ fun q : Ω₁' × Ω₂' => (g₁ q.1, g₂ q.2))
  rw [← finDist_map_comp, ← finDist_map_comp]
  change (sampleDist (fun p : Ω₁ × Ω₂ => (f₁ p.1, f₂ p.2))).map post =
    (sampleDist (fun q : Ω₁' × Ω₂' => (g₁ q.1, g₂ q.2))).map post
  rw [sampleDist_prod_map, sampleDist_prod_map, h₁, h₂]

/-- Unused independent randomness on the second coordinate integrates out of `sampleDist`. -/
theorem sampleDist_ignore_snd {Ω₁ Ω₂ α : Type*} [Fintype Ω₁] [Nonempty Ω₁]
    [Fintype Ω₂] [Nonempty Ω₂] [Fintype α] (f : Ω₁ → α) :
    sampleDist (fun p : Ω₁ × Ω₂ => f p.1) = sampleDist f := by
  classical
  apply finDist_ext
  intro y
  rw [sampleDist_p, sampleDist_p, Fintype.card_prod]
  have hfilt :
      Finset.univ.filter (fun p : Ω₁ × Ω₂ => f p.1 = y) =
        (Finset.univ.filter fun x : Ω₁ => f x = y) ×ˢ (Finset.univ : Finset Ω₂) := by
    ext ⟨x, z⟩
    simp
  rw [hfilt, Finset.card_product, Finset.card_univ]
  have hpos : (Fintype.card Ω₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  push_cast
  field_simp [hpos]

/-- Fiberwise decomposition of `sampleDist` on a product space `A × B`. -/
theorem sampleDist_prod_p {A B α : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    [Fintype α] [DecidableEq α] (F : A × B → α) (y : α) :
    (sampleDist F).p y =
      (Fintype.card A : ℝ)⁻¹ * ∑ a : A, (sampleDist (fun b => F (a, b))).p y := by
  rw [sampleDist_p, Fintype.card_prod]
  have hcard :
      (Finset.univ.filter fun p : A × B => F p = y).card =
        ∑ a : A, (Finset.univ.filter fun b : B => F (a, b) = y).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.card_filter]
  rw [hcard]
  simp_rw [sampleDist_p]
  rw [← Finset.sum_div]
  push_cast
  ring

/-- If two functions on `A × B` and `A × C` induce identical distributions on every fiber `a : A`,
then they induce identical distributions overall. -/
theorem sampleDist_prod_fiber_eq {A B C α : Type*} [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] [Fintype C] [Nonempty C] [Fintype α]
    {F : A × B → α} {G : A × C → α}
    (h : ∀ a : A, sampleDist (fun b => F (a, b)) = sampleDist (fun c => G (a, c))) :
    sampleDist F = sampleDist G := by
  classical
  apply finDist_ext
  intro y
  rw [sampleDist_prod_p, sampleDist_prod_p]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h a]

/-- Pointwise mass of a coordinatewise `Pi`-map under uniform product randomness. -/
theorem sampleDist_pi_p {ι Ω α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Ω] [Nonempty Ω] [Fintype α] [DecidableEq α]
    (f : ι → Ω → α) (y : ι → α) :
    (sampleDist (fun r : ι → Ω => fun i => f i (r i))).p y =
      ∏ i : ι, (sampleDist (f i)).p (y i) := by
  rw [sampleDist_p]
  have hfilt :
      Finset.univ.filter (fun r : ι → Ω => (fun i => f i (r i)) = y) =
        Fintype.piFinset (fun i : ι => Finset.univ.filter fun w : Ω => f i w = y i) := by
    ext r
    simp [Fintype.mem_piFinset, funext_iff]
  rw [hfilt, Fintype.card_piFinset, Fintype.card_fun]
  simp_rw [sampleDist_p]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  push_cast
  rfl

/-- Coordinatewise `Pi`-sampling preserves distributional equality across every coordinate. -/
theorem sampleDist_pi_eq {ι Ω₁ Ω₂ α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Ω₁] [Nonempty Ω₁] [Fintype Ω₂] [Nonempty Ω₂] [Fintype α]
    {f : ι → Ω₁ → α} {g : ι → Ω₂ → α}
    (h : ∀ i : ι, sampleDist (f i) = sampleDist (g i)) :
    sampleDist (fun r : ι → Ω₁ => fun i => f i (r i)) =
      sampleDist (fun s : ι → Ω₂ => fun i => g i (s i)) := by
  classical
  apply finDist_ext
  intro y
  rw [sampleDist_pi_p, sampleDist_pi_p]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [h i]

/-- Variance nonnegativity / Jensen inequality for `expect`: `(𝔼[f])² ≤ 𝔼[f²]`. -/
theorem expect_sq_le {Ω : Type*} [Fintype Ω] (D : FinDist Ω) (f : Ω → ℝ) :
    (expect D f) ^ 2 ≤ expect D (fun ω => (f ω) ^ 2) := by
  set μ : ℝ := expect D f
  have hnonneg : 0 ≤ ∑ ω : Ω, D.p ω * (f ω - μ) ^ 2 :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (D.nonneg ω) (sq_nonneg _)
  have hexpand :
      ∑ ω : Ω, D.p ω * (f ω - μ) ^ 2 =
        expect D (fun ω => (f ω) ^ 2) - μ ^ 2 := by
    have hterm : ∀ ω : Ω,
        D.p ω * (f ω - μ) ^ 2 =
          D.p ω * (f ω) ^ 2 - (2 * μ) * (D.p ω * f ω) + μ ^ 2 * D.p ω := fun ω => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change expect D (fun ω => (f ω) ^ 2) - 2 * μ * expect D f + μ ^ 2 * (∑ ω : Ω, D.p ω) = _
    rw [D.sum_eq_one]
    ring
  linarith

/-! ## Section 1 — General 3-Move Sigma Protocol Framework -/

/-- A 3-move public-coin Sigma protocol for an NP relation `R : Stmt → Wit → Prop`.
1. Prover samples uniform nonce `r : Rand` and sends commitment `a = commit x w r`.
2. Verifier sends uniform challenge `e : Chal`.
3. Prover sends response `z = respond x w r e`.
4. Verifier accepts iff `verify x a e z = true`. -/
structure SigmaProtocol (Stmt Wit Comm Chal Resp : Type) where
  Rand : Type
  [fintypeRand : Fintype Rand]
  [nonemptyRand : Nonempty Rand]
  R : Stmt → Wit → Prop
  commit : Stmt → Wit → Rand → Comm
  respond : Stmt → Wit → Rand → Chal → Resp
  verify : Stmt → Comm → Chal → Resp → Bool

attribute [instance] SigmaProtocol.fintypeRand SigmaProtocol.nonemptyRand

/-- A full 3-move Sigma protocol transcript `(a, e, z)`. -/
abbrev Transcript (Comm Chal Resp : Type) := Comm × Chal × Resp

/-- Deterministic transcript produced by the honest prover on `(x, w, e, r)`. -/
def SigmaProtocol.realTranscript {Stmt Wit Comm Chal Resp : Type}
    (P : SigmaProtocol Stmt Wit Comm Chal Resp)
    (x : Stmt) (w : Wit) (e : Chal) (r : P.Rand) : Transcript Comm Chal Resp :=
  (P.commit x w r, e, P.respond x w r e)

/-- Distribution of honest-prover transcripts for fixed `(x, w, e)` over uniform `r : P.Rand`. -/
def SigmaProtocol.realTranscriptDist {Stmt Wit Comm Chal Resp : Type}
    [Fintype Comm] [Fintype Chal] [Fintype Resp]
    (P : SigmaProtocol Stmt Wit Comm Chal Resp)
    (x : Stmt) (w : Wit) (e : Chal) : FinDist (Transcript Comm Chal Resp) :=
  sampleDist (P.realTranscript x w e)

/-- Joint transcript distribution of the honest prover over uniform `(r, e) : P.Rand × Chal`. -/
def SigmaProtocol.realJointTranscriptDist {Stmt Wit Comm Chal Resp : Type}
    [Fintype Comm] [Fintype Chal] [Nonempty Chal] [Fintype Resp]
    (P : SigmaProtocol Stmt Wit Comm Chal Resp)
    (x : Stmt) (w : Wit) : FinDist (Transcript Comm Chal Resp) :=
  sampleDist (fun p : P.Rand × Chal => P.realTranscript x w p.2 p.1)

/-- Transcript produced by a simulator `sim : Stmt → Chal → SimRand → Comm × Resp`. -/
def simTranscript {Stmt Comm Chal Resp SimRand : Type}
    (sim : Stmt → Chal → SimRand → Comm × Resp)
    (x : Stmt) (e : Chal) (s : SimRand) : Transcript Comm Chal Resp :=
  let p := sim x e s
  (p.1, e, p.2)

/-- Distribution of simulated transcripts for fixed `(x, e)` over uniform `s : SimRand`. -/
def simTranscriptDist {Stmt Comm Chal Resp SimRand : Type}
    [Fintype SimRand] [Nonempty SimRand] [Fintype Comm] [Fintype Chal] [Fintype Resp]
    (sim : Stmt → Chal → SimRand → Comm × Resp)
    (x : Stmt) (e : Chal) : FinDist (Transcript Comm Chal Resp) :=
  sampleDist (simTranscript sim x e)

/-- Joint simulated transcript distribution over uniform `(s, e) : SimRand × Chal`. -/
def simJointTranscriptDist {Stmt Comm Chal Resp SimRand : Type}
    [Fintype SimRand] [Nonempty SimRand] [Fintype Comm] [Fintype Chal] [Nonempty Chal] [Fintype Resp]
    (sim : Stmt → Chal → SimRand → Comm × Resp)
    (x : Stmt) : FinDist (Transcript Comm Chal Resp) :=
  sampleDist (fun p : SimRand × Chal => simTranscript sim x p.2 p.1)

/-- **Perfect Completeness**: every valid `(x, w)` with `P.R x w` yields an accepting transcript
for every prover nonce `r` and every verifier challenge `e`. -/
def IsComplete {Stmt Wit Comm Chal Resp : Type}
    (P : SigmaProtocol Stmt Wit Comm Chal Resp) : Prop :=
  ∀ x w, P.R x w → ∀ (r : P.Rand) (e : Chal),
    P.verify x (P.commit x w r) e (P.respond x w r e) = true

/-- **`2`-Special Soundness**: explicit extractor `extract` recovering a valid witness `P.R x w`
from any two accepting transcripts `(a, e₁, z₁)` and `(a, e₂, z₂)` with the same commitment `a`
and distinct challenges `e₁ ≠ e₂`. -/
def HasSpecialSoundness {Stmt Wit Comm Chal Resp : Type}
    (P : SigmaProtocol Stmt Wit Comm Chal Resp)
    (extract : Stmt → Comm → Chal → Resp → Chal → Resp → Wit) : Prop :=
  ∀ x a e₁ z₁ e₂ z₂,
    e₁ ≠ e₂ →
    P.verify x a e₁ z₁ = true →
    P.verify x a e₂ z₂ = true →
    P.R x (extract x a e₁ z₁ e₂ z₂)

/-- **Perfect Honest-Verifier Zero-Knowledge (`HVZK`)**: explicit simulator `sim` that
1. always outputs accepting transcripts for every `(x, e, s)` (supporting CDS `OR`-composition
   even on false branches), and
2. matches the real honest-prover transcript distribution with **exact `0` total variation distance**
   (`TV = 0`) for every valid `(x, w)` and every challenge `e`. -/
def IsPerfectHVZK {Stmt Wit Comm Chal Resp SimRand : Type}
    [Fintype SimRand] [Nonempty SimRand] [Fintype Comm] [Fintype Chal] [Fintype Resp]
    (P : SigmaProtocol Stmt Wit Comm Chal Resp)
    (sim : Stmt → Chal → SimRand → Comm × Resp) : Prop :=
  (∀ x e s, P.verify x (sim x e s).1 e (sim x e s).2 = true) ∧
  (∀ x w, P.R x w → ∀ e : Chal,
    tvDist (P.realTranscriptDist x w e) (simTranscriptDist sim x e) = 0)

/-- Dropping the fixed challenge `e` preserves exact equality of transcript distributions. -/
theorem realTranscriptDist_eq_sim_iff {Stmt Wit Comm Chal Resp SimRand : Type}
    [Fintype SimRand] [Nonempty SimRand] [Fintype Comm] [Fintype Chal] [Fintype Resp]
    (P : SigmaProtocol Stmt Wit Comm Chal Resp)
    (sim : Stmt → Chal → SimRand → Comm × Resp)
    (x : Stmt) (w : Wit) (e : Chal) :
    P.realTranscriptDist x w e = simTranscriptDist sim x e ↔
      sampleDist (fun r : P.Rand => (P.commit x w r, P.respond x w r e)) =
        sampleDist (sim x e) := by
  let embed : Comm × Resp → Transcript Comm Chal Resp := fun p => (p.1, e, p.2)
  have hreal :
      P.realTranscriptDist x w e =
        (sampleDist (fun r : P.Rand => (P.commit x w r, P.respond x w r e))).map embed := by
    unfold SigmaProtocol.realTranscriptDist sampleDist
    rw [finDist_map_comp]
    rfl
  have hsim :
      simTranscriptDist sim x e = (sampleDist (sim x e)).map embed := by
    unfold simTranscriptDist sampleDist
    rw [finDist_map_comp]
    rfl
  constructor
  · intro heq
    let proj : Transcript Comm Chal Resp → Comm × Resp := fun t => (t.1, t.2.2)
    have h1 := congrArg (fun D => D.map proj) heq
    rw [hreal, hsim, finDist_map_comp, finDist_map_comp] at h1
    have hcomp : proj ∘ embed = id := rfl
    rw [hcomp] at h1
    simpa [sampleDist, finDist_map_comp] using h1
  · intro heq
    rw [hreal, hsim, heq]

/-- Convenience constructor for `IsPerfectHVZK` via an explicit bijection `φ : P.Rand ≃ SimRand`
for every valid `(x, w)` and challenge `e`. -/
theorem isPerfectHVZK_of_equiv {Stmt Wit Comm Chal Resp SimRand : Type}
    [Fintype SimRand] [Nonempty SimRand] [Fintype Comm] [Fintype Chal] [Fintype Resp]
    (P : SigmaProtocol Stmt Wit Comm Chal Resp)
    (sim : Stmt → Chal → SimRand → Comm × Resp)
    (hacc : ∀ x e s, P.verify x (sim x e s).1 e (sim x e s).2 = true)
    (hbij : ∀ x w, P.R x w → ∀ e : Chal,
      ∃ φ : P.Rand ≃ SimRand,
        ∀ r : P.Rand, sim x e (φ r) = (P.commit x w r, P.respond x w r e)) :
    IsPerfectHVZK P sim := by
  refine ⟨hacc, fun x w hR e => ?_⟩
  obtain ⟨φ, hφ⟩ := hbij x w hR e
  rw [tvDist_eq_zero_iff, realTranscriptDist_eq_sim_iff]
  exact sampleDist_eq_of_equiv φ hφ

/-- Perfect `HVZK` implies exact `0` total variation distance for the full joint transcript
distribution over uniform verifier challenge `e ~ U(Chal)`. -/
theorem isPerfectHVZK_joint_tv_zero {Stmt Wit Comm Chal Resp SimRand : Type}
    [Fintype SimRand] [Nonempty SimRand] [Fintype Comm] [Fintype Chal] [Nonempty Chal] [Fintype Resp]
    {P : SigmaProtocol Stmt Wit Comm Chal Resp}
    {sim : Stmt → Chal → SimRand → Comm × Resp}
    (hzk : IsPerfectHVZK P sim) {x : Stmt} {w : Wit} (hR : P.R x w) :
    tvDist (P.realJointTranscriptDist x w) (simJointTranscriptDist sim x) = 0 := by
  rw [tvDist_eq_zero_iff]
  unfold SigmaProtocol.realJointTranscriptDist simJointTranscriptDist
  have hreal :
      sampleDist (fun p : P.Rand × Chal => P.realTranscript x w p.2 p.1) =
        sampleDist (fun p : Chal × P.Rand => P.realTranscript x w p.1 p.2) :=
    sampleDist_eq_of_equiv (Equiv.prodComm P.Rand Chal) (fun _ => rfl)
  have hsim :
      sampleDist (fun p : SimRand × Chal => simTranscript sim x p.2 p.1) =
        sampleDist (fun p : Chal × SimRand => simTranscript sim x p.1 p.2) :=
    sampleDist_eq_of_equiv (Equiv.prodComm SimRand Chal) (fun _ => rfl)
  rw [hreal, hsim]
  refine sampleDist_prod_fiber_eq fun e => ?_
  exact (tvDist_eq_zero_iff _ _).mp (hzk.2 x w hR e)

/-! ### Soundness Error Bound & Rewinding Knowledge Extraction -/

/-- Set of challenges `e` for which SOME accepting response `z` exists for `(x, a)`. -/
def acceptingChallenges {Stmt Wit Comm Chal Resp : Type} [Fintype Chal]
    (P : SigmaProtocol Stmt Wit Comm Chal Resp) (x : Stmt) (a : Comm) : Finset Chal := by
  classical
  exact Finset.univ.filter fun e => ∃ z : Resp, P.verify x a e z = true

/-- Maximum probability over uniform `e : Chal` that any accepting response exists for `(x, a)`. -/
def cheatingMaxProb {Stmt Wit Comm Chal Resp : Type} [Fintype Chal] [Nonempty Chal]
    (P : SigmaProtocol Stmt Wit Comm Chal Resp) (x : Stmt) (a : Comm) : ℝ :=
  ((acceptingChallenges P x a).card : ℝ) / (Fintype.card Chal : ℝ)

/-- Exact acceptance probability of a cheating prover strategy `(a, resp)` over uniform `e : Chal`. -/
def cheatingSuccessProb {Stmt Wit Comm Chal Resp : Type} [Fintype Chal] [Nonempty Chal]
    (P : SigmaProtocol Stmt Wit Comm Chal Resp) (x : Stmt) (a : Comm) (resp : Chal → Resp) : ℝ := by
  classical
  exact ((Finset.univ.filter fun e : Chal => P.verify x a e (resp e) = true).card : ℝ) /
    (Fintype.card Chal : ℝ)

theorem cheatingSuccessProb_nonneg {Stmt Wit Comm Chal Resp : Type} [Fintype Chal] [Nonempty Chal]
    (P : SigmaProtocol Stmt Wit Comm Chal Resp) (x : Stmt) (a : Comm) (resp : Chal → Resp) :
    0 ≤ cheatingSuccessProb P x a resp := by
  classical
  unfold cheatingSuccessProb
  positivity

theorem cheatingSuccessProb_eq_map_true {Stmt Wit Comm Chal Resp : Type}
    [Fintype Chal] [Nonempty Chal]
    (P : SigmaProtocol Stmt Wit Comm Chal Resp) (x : Stmt) (a : Comm) (resp : Chal → Resp) :
    cheatingSuccessProb P x a resp =
      ((uniform Chal).map fun e => P.verify x a e (resp e)).p true := by
  classical
  change _ = (sampleDist fun e => P.verify x a e (resp e)).p true
  rw [sampleDist_p]
  unfold cheatingSuccessProb
  congr 2

theorem cheatingSuccessProb_le_max {Stmt Wit Comm Chal Resp : Type}
    [Fintype Chal] [Nonempty Chal]
    (P : SigmaProtocol Stmt Wit Comm Chal Resp) (x : Stmt) (a : Comm) (resp : Chal → Resp) :
    cheatingSuccessProb P x a resp ≤ cheatingMaxProb P x a := by
  classical
  unfold cheatingSuccessProb cheatingMaxProb acceptingChallenges
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  norm_cast
  refine Finset.card_le_card fun e he => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  exact ⟨resp e, he⟩

/-- **Unique Bad Challenge on False Statements**: Under `2`-special soundness, for any false
statement `¬ ∃ w, P.R x w` and any first message `a`, at most `1` challenge `e ∈ Chal` admits
an accepting response `z`. -/
theorem sigma_false_stmt_at_most_one_challenge {Stmt Wit Comm Chal Resp : Type} [Fintype Chal]
    {P : SigmaProtocol Stmt Wit Comm Chal Resp}
    {extract : Stmt → Comm → Chal → Resp → Chal → Resp → Wit}
    (hsound : HasSpecialSoundness P extract)
    {x : Stmt} (hfalse : ¬ ∃ w : Wit, P.R x w) (a : Comm) :
    (acceptingChallenges P x a).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro e₁ he₁ e₂ he₂
  by_contra hne
  simp only [acceptingChallenges, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
  rcases he₁ with ⟨z₁, hz₁⟩
  rcases he₂ with ⟨z₂, hz₂⟩
  exact hfalse ⟨extract x a e₁ z₁ e₂ z₂, hsound x a e₁ z₁ e₂ z₂ hne hz₁ hz₂⟩

/-- **Maximum Cheating Probability Bound (`≤ 1 / |Chal|`)**: Under `2`-special soundness, on any
false statement `¬ ∃ w, P.R x w` and any first message `a`, the fraction of challenges admitting
ANY accepting response is at most `1 / |Chal|`. -/
theorem sigma_cheating_max_prob_le {Stmt Wit Comm Chal Resp : Type}
    [Fintype Chal] [Nonempty Chal]
    {P : SigmaProtocol Stmt Wit Comm Chal Resp}
    {extract : Stmt → Comm → Chal → Resp → Chal → Resp → Wit}
    (hsound : HasSpecialSoundness P extract)
    {x : Stmt} (hfalse : ¬ ∃ w : Wit, P.R x w) (a : Comm) :
    cheatingMaxProb P x a ≤ 1 / (Fintype.card Chal : ℝ) := by
  unfold cheatingMaxProb
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast sigma_false_stmt_at_most_one_challenge hsound hfalse a

/-- **Soundness Error Bound (`≤ 1 / |Chal|`)**: Under `2`-special soundness, for any false statement
`¬ ∃ w, P.R x w`, any first message `a`, and any response function `resp : Chal → Resp`, the
cheating prover's acceptance probability is at most `1 / |Chal|`. -/
theorem sigma_cheating_prover_prob_le {Stmt Wit Comm Chal Resp : Type}
    [Fintype Chal] [Nonempty Chal]
    {P : SigmaProtocol Stmt Wit Comm Chal Resp}
    {extract : Stmt → Comm → Chal → Resp → Chal → Resp → Wit}
    (hsound : HasSpecialSoundness P extract)
    {x : Stmt} (hfalse : ¬ ∃ w : Wit, P.R x w) (a : Comm) (resp : Chal → Resp) :
    cheatingSuccessProb P x a resp ≤ 1 / (Fintype.card Chal : ℝ) :=
  (cheatingSuccessProb_le_max P x a resp).trans (sigma_cheating_max_prob_le hsound hfalse a)

/-- **Randomized Cheating Prover Soundness Error Bound (`≤ 1 / |Chal|`)**: Even if the cheating
prover samples its first message `a ω` and response strategy `resp ω` from an arbitrary finite
probability distribution `D : FinDist Ω`, its overall acceptance probability on any false statement
is at most `1 / |Chal|`. -/
theorem sigma_randomized_cheating_prover_prob_le {Stmt Wit Comm Chal Resp Ω : Type}
    [Fintype Chal] [Nonempty Chal] [Fintype Ω]
    {P : SigmaProtocol Stmt Wit Comm Chal Resp}
    {extract : Stmt → Comm → Chal → Resp → Chal → Resp → Wit}
    (hsound : HasSpecialSoundness P extract)
    {x : Stmt} (hfalse : ¬ ∃ w : Wit, P.R x w)
    (D : FinDist Ω) (a : Ω → Comm) (resp : Ω → Chal → Resp) :
    expect D (fun ω => cheatingSuccessProb P x (a ω) (resp ω)) ≤ 1 / (Fintype.card Chal : ℝ) := by
  calc expect D (fun ω => cheatingSuccessProb P x (a ω) (resp ω))
      ≤ expect D (fun _ => 1 / (Fintype.card Chal : ℝ)) := by
        unfold expect
        refine Finset.sum_le_sum fun ω _ => ?_
        exact mul_le_mul_of_nonneg_left
          (sigma_cheating_prover_prob_le hsound hfalse (a ω) (resp ω)) (D.nonneg ω)
    _ = 1 / (Fintype.card Chal : ℝ) := expect_const D _

/-- **Knowledge-Soundness Dichotomy (applies to TRUE statements too!)**: For ANY statement `x`
and ANY prover `(a, resp)`, either its acceptance probability is `≤ 1 / |Chal|`, or there exist
two distinct accepting challenges `(e₁, e₂)` from which `extract` recovers a valid witness `P.R x w`. -/
theorem sigma_knowledge_soundness_dichotomy {Stmt Wit Comm Chal Resp : Type}
    [Fintype Chal] [Nonempty Chal]
    {P : SigmaProtocol Stmt Wit Comm Chal Resp}
    {extract : Stmt → Comm → Chal → Resp → Chal → Resp → Wit}
    (hsound : HasSpecialSoundness P extract)
    (x : Stmt) (a : Comm) (resp : Chal → Resp) :
    cheatingSuccessProb P x a resp ≤ 1 / (Fintype.card Chal : ℝ) ∨
      ∃ e₁ e₂ : Chal,
        e₁ ≠ e₂ ∧
        P.verify x a e₁ (resp e₁) = true ∧
        P.verify x a e₂ (resp e₂) = true ∧
        P.R x (extract x a e₁ (resp e₁) e₂ (resp e₂)) := by
  classical
  set S : Finset Chal := Finset.univ.filter fun e : Chal => P.verify x a e (resp e) = true
  by_cases hcard : S.card ≤ 1
  · left
    unfold cheatingSuccessProb
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast hcard
  · right
    have hgt : 1 < S.card := Nat.lt_of_not_ge hcard
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp hgt
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    exact ⟨e₁, e₂, hne, he₁, he₂, hsound x a e₁ (resp e₁) e₂ (resp e₂) hne he₁ he₂⟩

/-- Probability over two independent uniform challenges `(e₁, e₂) ~ U(Chal × Chal)` that both
transcripts accept with `e₁ ≠ e₂` AND `extract` outputs a valid witness `P.R x w`. -/
def rewindingExtractProb {Stmt Wit Comm Chal Resp : Type} [Fintype Chal] [Nonempty Chal]
    (P : SigmaProtocol Stmt Wit Comm Chal Resp)
    (extract : Stmt → Comm → Chal → Resp → Chal → Resp → Wit)
    (x : Stmt) (a : Comm) (resp : Chal → Resp) : ℝ := by
  classical
  exact ((Finset.univ.filter fun p : Chal × Chal =>
      p.1 ≠ p.2 ∧
      P.verify x a p.1 (resp p.1) = true ∧
      P.verify x a p.2 (resp p.2) = true ∧
      P.R x (extract x a p.1 (resp p.1) p.2 (resp p.2))).card : ℝ) /
    ((Fintype.card Chal : ℝ) ^ 2)

/-- **Exact Rewinding Knowledge-Extraction Identity**: For any `2`-special-sound protocol and any
prover `(a, resp)` with acceptance probability `ε = cheatingSuccessProb P x a resp`, two-run
rewinding extracts a valid witness with exact probability `ε · (ε - 1 / |Chal|)`. -/
theorem sigma_rewinding_extraction_prob {Stmt Wit Comm Chal Resp : Type}
    [Fintype Chal] [Nonempty Chal]
    {P : SigmaProtocol Stmt Wit Comm Chal Resp}
    {extract : Stmt → Comm → Chal → Resp → Chal → Resp → Wit}
    (hsound : HasSpecialSoundness P extract)
    (x : Stmt) (a : Comm) (resp : Chal → Resp) :
    rewindingExtractProb P extract x a resp =
      cheatingSuccessProb P x a resp *
        (cheatingSuccessProb P x a resp - 1 / (Fintype.card Chal : ℝ)) := by
  classical
  set S : Finset Chal := Finset.univ.filter fun e : Chal => P.verify x a e (resp e) = true
  have hfilt :
      Finset.univ.filter (fun p : Chal × Chal =>
        p.1 ≠ p.2 ∧
        P.verify x a p.1 (resp p.1) = true ∧
        P.verify x a p.2 (resp p.2) = true ∧
        P.R x (extract x a p.1 (resp p.1) p.2 (resp p.2))) = S.offDiag := by
    ext ⟨e₁, e₂⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag, S]
    constructor
    · rintro ⟨hne, h1, h2, _⟩
      exact ⟨h1, h2, hne⟩
    · rintro ⟨h1, h2, hne⟩
      exact ⟨hne, h1, h2, hsound x a e₁ (resp e₁) e₂ (resp e₂) hne h1 h2⟩
  unfold rewindingExtractProb cheatingSuccessProb
  rw [hfilt, Finset.offDiag_card]
  have hcast : ((S.card * S.card - S.card : ℕ) : ℝ) = (S.card : ℝ) * ((S.card : ℝ) - 1) := by
    have hle : S.card ≤ S.card * S.card := Nat.le_mul_self S.card
    rw [Nat.cast_sub hle, Nat.cast_mul]
    ring
  rw [hcast]
  have hpos : (Fintype.card Chal : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change (S.card : ℝ) * ((S.card : ℝ) - 1) / (Fintype.card Chal : ℝ) ^ 2 =
    (S.card : ℝ) / (Fintype.card Chal : ℝ) *
      ((S.card : ℝ) / (Fintype.card Chal : ℝ) - 1 / (Fintype.card Chal : ℝ))
  field_simp [hpos]

/-- **Randomized Rewinding Knowledge-Extraction Floor (Damgård / Bellare–Goldreich)**:
For any randomized prover `(a, resp)` under any distribution `D : FinDist Ω` with overall
acceptance probability `ε = 𝔼_ω[cheatingSuccessProb P x (a ω) (resp ω)]`, rewinding on the same
randomness `ω` extracts a valid witness with probability at least `ε · (ε - 1 / |Chal|)`. -/
theorem sigma_randomized_rewinding_extraction_prob {Stmt Wit Comm Chal Resp Ω : Type}
    [Fintype Chal] [Nonempty Chal] [Fintype Ω]
    {P : SigmaProtocol Stmt Wit Comm Chal Resp}
    {extract : Stmt → Comm → Chal → Resp → Chal → Resp → Wit}
    (hsound : HasSpecialSoundness P extract)
    (x : Stmt) (D : FinDist Ω) (a : Ω → Comm) (resp : Ω → Chal → Resp) :
    let ε := expect D (fun ω => cheatingSuccessProb P x (a ω) (resp ω))
    ε * (ε - 1 / (Fintype.card Chal : ℝ)) ≤
      expect D (fun ω => rewindingExtractProb P extract x (a ω) (resp ω)) := by
  intro ε
  set f : Ω → ℝ := fun ω => cheatingSuccessProb P x (a ω) (resp ω)
  set c : ℝ := 1 / (Fintype.card Chal : ℝ)
  have hrew :
      expect D (fun ω => rewindingExtractProb P extract x (a ω) (resp ω)) =
        expect D (fun ω => (f ω) ^ 2) - c * expect D f := by
    unfold expect
    have hterm : ∀ ω : Ω,
        D.p ω * rewindingExtractProb P extract x (a ω) (resp ω) =
          D.p ω * (f ω) ^ 2 - c * (D.p ω * f ω) := by
      intro ω
      rw [sigma_rewinding_extraction_prob hsound x (a ω) (resp ω)]
      change D.p ω * (f ω * (f ω - c)) = _
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hrew]
  have hsq : (expect D f) ^ 2 ≤ expect D (fun ω => (f ω) ^ 2) := expect_sq_le D f
  change expect D f * (expect D f - c) ≤ _
  nlinarith

/-! ### Parallel Repetition (`sigmaParallelRep`) -/

/-- `k`-fold parallel repetition of a Sigma protocol `P`, running `k` independent instances with
independent nonces `Fin k → P.Rand` and independent challenges `Fin k → Chal`. -/
def sigmaParallelRep {Stmt Wit Comm Chal Resp : Type}
    (P : SigmaProtocol Stmt Wit Comm Chal Resp) (k : ℕ) :
    SigmaProtocol Stmt Wit (Fin k → Comm) (Fin k → Chal) (Fin k → Resp) where
  Rand := Fin k → P.Rand
  R := P.R
  commit x w rs := fun i => P.commit x w (rs i)
  respond x w rs es := fun i => P.respond x w (rs i) (es i)
  verify x as es zs := by
    classical
    exact decide (∀ i : Fin k, P.verify x (as i) (es i) (zs i) = true)

/-- Explicit `2`-special-soundness extractor for `k`-fold parallel repetition (`0 < k`): picks any
coordinate `i` where `es₁ i ≠ es₂ i` and runs the base extractor `extract`. -/
def parallelRepExtract {Stmt Wit Comm Chal Resp : Type}
    (extract : Stmt → Comm → Chal → Resp → Chal → Resp → Wit) {k : ℕ} (hk : 0 < k) :
    Stmt → (Fin k → Comm) → (Fin k → Chal) → (Fin k → Resp) →
      (Fin k → Chal) → (Fin k → Resp) → Wit := by
  classical
  exact fun x as es₁ zs₁ es₂ zs₂ =>
    if h : ∃ i : Fin k, es₁ i ≠ es₂ i then
      let i := Classical.choose h
      extract x (as i) (es₁ i) (zs₁ i) (es₂ i) (zs₂ i)
    else
      let i0 : Fin k := ⟨0, hk⟩
      extract x (as i0) (es₁ i0) (zs₁ i0) (es₂ i0) (zs₂ i0)

/-- Coordinatewise simulator for `k`-fold parallel repetition. -/
def parallelRepSim {Stmt Comm Chal Resp SimRand : Type}
    (sim : Stmt → Chal → SimRand → Comm × Resp) (k : ℕ) :
    Stmt → (Fin k → Chal) → (Fin k → SimRand) → (Fin k → Comm) × (Fin k → Resp) :=
  fun x es ss => (fun i => (sim x (es i) (ss i)).1, fun i => (sim x (es i) (ss i)).2)

theorem sigmaParallelRep_complete {Stmt Wit Comm Chal Resp : Type}
    {P : SigmaProtocol Stmt Wit Comm Chal Resp} (hc : IsComplete P) (k : ℕ) :
    IsComplete (sigmaParallelRep P k) := by
  intro x w hR rs es
  classical
  simp only [sigmaParallelRep, decide_eq_true_eq]
  intro i
  exact hc x w hR (rs i) (es i)

theorem sigmaParallelRep_specialSound {Stmt Wit Comm Chal Resp : Type}
    {P : SigmaProtocol Stmt Wit Comm Chal Resp}
    {extract : Stmt → Comm → Chal → Resp → Chal → Resp → Wit}
    (hsound : HasSpecialSoundness P extract) {k : ℕ} (hk : 0 < k) :
    HasSpecialSoundness (sigmaParallelRep P k) (parallelRepExtract extract hk) := by
  classical
  intro x as es₁ zs₁ es₂ zs₂ hne h1 h2
  simp only [sigmaParallelRep, decide_eq_true_eq] at h1 h2
  have hex : ∃ i : Fin k, es₁ i ≠ es₂ i := Function.ne_iff.mp hne
  unfold parallelRepExtract
  simp only [hex, ↓reduceDIte]
  exact hsound x (as (Classical.choose hex)) (es₁ (Classical.choose hex))
    (zs₁ (Classical.choose hex)) (es₂ (Classical.choose hex)) (zs₂ (Classical.choose hex))
    (Classical.choose_spec hex) (h1 _) (h2 _)

theorem sigmaParallelRep_perfectHVZK {Stmt Wit Comm Chal Resp SimRand : Type}
    [Fintype SimRand] [Nonempty SimRand] [Fintype Comm] [Fintype Chal] [Fintype Resp]
    {P : SigmaProtocol Stmt Wit Comm Chal Resp}
    {sim : Stmt → Chal → SimRand → Comm × Resp}
    (hzk : IsPerfectHVZK P sim) (k : ℕ) :
    IsPerfectHVZK (sigmaParallelRep P k) (parallelRepSim sim k) := by
  refine ⟨?_, ?_⟩
  · intro x es ss
    classical
    simp only [sigmaParallelRep, parallelRepSim, decide_eq_true_eq]
    intro i
    exact hzk.1 x (es i) (ss i)
  · intro x w hR es
    rw [tvDist_eq_zero_iff, realTranscriptDist_eq_sim_iff]
    let unzip : (Fin k → Comm × Resp) → (Fin k → Comm) × (Fin k → Resp) :=
      fun f => (fun i => (f i).1, fun i => (f i).2)
    have hreal :
        sampleDist (fun rs : Fin k → P.Rand =>
          ((sigmaParallelRep P k).commit x w rs, (sigmaParallelRep P k).respond x w rs es)) =
          (sampleDist (fun rs : Fin k → P.Rand =>
            fun i : Fin k => (P.commit x w (rs i), P.respond x w (rs i) (es i)))).map unzip := by
      unfold sampleDist
      rw [finDist_map_comp]
      rfl
    have hsim :
        sampleDist (parallelRepSim sim k x es) =
          (sampleDist (fun ss : Fin k → SimRand =>
            fun i : Fin k => sim x (es i) (ss i))).map unzip := by
      unfold sampleDist
      rw [finDist_map_comp]
      rfl
    trans (sampleDist (fun rs : Fin k → P.Rand =>
      ((sigmaParallelRep P k).commit x w rs, (sigmaParallelRep P k).respond x w rs es)))
    · rfl
    rw [hreal, hsim]
    exact congrArg (fun D => D.map unzip)
      (sampleDist_pi_eq (ι := Fin k) (α := Comm × Resp) fun i =>
        (realTranscriptDist_eq_sim_iff P sim x w (es i)).mp
          ((tvDist_eq_zero_iff _ _).mp (hzk.2 x w hR (es i))))

/-- Parallel repetition amplifies soundness error exponentially: on any false statement
`¬ ∃ w, P.R x w`, cheating success probability drops to `≤ 1 / |Chal|^k`. -/
theorem sigmaParallelRep_cheating_prob_le {Stmt Wit Comm Chal Resp : Type}
    [Fintype Chal] [Nonempty Chal]
    {P : SigmaProtocol Stmt Wit Comm Chal Resp}
    {extract : Stmt → Comm → Chal → Resp → Chal → Resp → Wit}
    (hsound : HasSpecialSoundness P extract) {k : ℕ} (hk : 0 < k)
    {x : Stmt} (hfalse : ¬ ∃ w : Wit, P.R x w)
    (as : Fin k → Comm) (resp : (Fin k → Chal) → (Fin k → Resp)) :
    cheatingSuccessProb (sigmaParallelRep P k) x as resp ≤ 1 / ((Fintype.card Chal : ℝ) ^ k) := by
  have h := sigma_cheating_prover_prob_le (sigmaParallelRep_specialSound hsound hk) hfalse as resp
  simpa [Fintype.card_fun, Fintype.card_fin] using h

/-! ### General Sigma Composers: `sigmaAND` & Cramer–Damgård–Schoenmakers `sigmaOR` -/

/-- **`AND`-Composition (`sigmaAND`)**: simultaneously proves `R₁ x₁ w₁ ∧ R₂ x₂ w₂` using the
same verifier challenge `e : Chal`. -/
def sigmaAND {Stmt₁ Wit₁ Comm₁ Resp₁ Stmt₂ Wit₂ Comm₂ Resp₂ Chal : Type}
    (P₁ : SigmaProtocol Stmt₁ Wit₁ Comm₁ Chal Resp₁)
    (P₂ : SigmaProtocol Stmt₂ Wit₂ Comm₂ Chal Resp₂) :
    SigmaProtocol (Stmt₁ × Stmt₂) (Wit₁ × Wit₂) (Comm₁ × Comm₂) Chal (Resp₁ × Resp₂) where
  Rand := P₁.Rand × P₂.Rand
  R x w := P₁.R x.1 w.1 ∧ P₂.R x.2 w.2
  commit x w r := (P₁.commit x.1 w.1 r.1, P₂.commit x.2 w.2 r.2)
  respond x w r e := (P₁.respond x.1 w.1 r.1 e, P₂.respond x.2 w.2 r.2 e)
  verify x a e z := P₁.verify x.1 a.1 e z.1 && P₂.verify x.2 a.2 e z.2

/-- Explicit `2`-special-soundness extractor for `sigmaAND`. -/
def andExtract {Stmt₁ Wit₁ Comm₁ Resp₁ Stmt₂ Wit₂ Comm₂ Resp₂ Chal : Type}
    (extract₁ : Stmt₁ → Comm₁ → Chal → Resp₁ → Chal → Resp₁ → Wit₁)
    (extract₂ : Stmt₂ → Comm₂ → Chal → Resp₂ → Chal → Resp₂ → Wit₂) :
    (Stmt₁ × Stmt₂) → (Comm₁ × Comm₂) → Chal → (Resp₁ × Resp₂) → Chal → (Resp₁ × Resp₂) →
      (Wit₁ × Wit₂) :=
  fun x a e₁ z₁ e₂ z₂ => (extract₁ x.1 a.1 e₁ z₁.1 e₂ z₂.1, extract₂ x.2 a.2 e₁ z₁.2 e₂ z₂.2)

/-- Explicit simulator for `sigmaAND`. -/
def andSim {Stmt₁ Comm₁ Resp₁ SimRand₁ Stmt₂ Comm₂ Resp₂ SimRand₂ Chal : Type}
    (sim₁ : Stmt₁ → Chal → SimRand₁ → Comm₁ × Resp₁)
    (sim₂ : Stmt₂ → Chal → SimRand₂ → Comm₂ × Resp₂) :
    (Stmt₁ × Stmt₂) → Chal → (SimRand₁ × SimRand₂) → (Comm₁ × Comm₂) × (Resp₁ × Resp₂) :=
  fun x e s =>
    let p₁ := sim₁ x.1 e s.1
    let p₂ := sim₂ x.2 e s.2
    ((p₁.1, p₂.1), (p₁.2, p₂.2))

theorem sigmaAND_complete {Stmt₁ Wit₁ Comm₁ Resp₁ Stmt₂ Wit₂ Comm₂ Resp₂ Chal : Type}
    {P₁ : SigmaProtocol Stmt₁ Wit₁ Comm₁ Chal Resp₁}
    {P₂ : SigmaProtocol Stmt₂ Wit₂ Comm₂ Chal Resp₂}
    (hc₁ : IsComplete P₁) (hc₂ : IsComplete P₂) :
    IsComplete (sigmaAND P₁ P₂) := by
  intro x w hR r e
  simp only [sigmaAND, Bool.and_eq_true]
  exact ⟨hc₁ x.1 w.1 hR.1 r.1 e, hc₂ x.2 w.2 hR.2 r.2 e⟩

theorem sigmaAND_specialSound {Stmt₁ Wit₁ Comm₁ Resp₁ Stmt₂ Wit₂ Comm₂ Resp₂ Chal : Type}
    {P₁ : SigmaProtocol Stmt₁ Wit₁ Comm₁ Chal Resp₁}
    {P₂ : SigmaProtocol Stmt₂ Wit₂ Comm₂ Chal Resp₂}
    {extract₁ : Stmt₁ → Comm₁ → Chal → Resp₁ → Chal → Resp₁ → Wit₁}
    {extract₂ : Stmt₂ → Comm₂ → Chal → Resp₂ → Chal → Resp₂ → Wit₂}
    (hs₁ : HasSpecialSoundness P₁ extract₁) (hs₂ : HasSpecialSoundness P₂ extract₂) :
    HasSpecialSoundness (sigmaAND P₁ P₂) (andExtract extract₁ extract₂) := by
  intro x a e₁ z₁ e₂ z₂ hne h1 h2
  simp only [sigmaAND, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨hs₁ x.1 a.1 e₁ z₁.1 e₂ z₂.1 hne h1.1 h2.1,
    hs₂ x.2 a.2 e₁ z₁.2 e₂ z₂.2 hne h1.2 h2.2⟩

theorem sigmaAND_perfectHVZK
    {Stmt₁ Wit₁ Comm₁ Resp₁ SimRand₁ Stmt₂ Wit₂ Comm₂ Resp₂ SimRand₂ Chal : Type}
    [Fintype SimRand₁] [Nonempty SimRand₁] [Fintype SimRand₂] [Nonempty SimRand₂]
    [Fintype Comm₁] [Fintype Resp₁] [Fintype Comm₂] [Fintype Resp₂] [Fintype Chal]
    {P₁ : SigmaProtocol Stmt₁ Wit₁ Comm₁ Chal Resp₁}
    {P₂ : SigmaProtocol Stmt₂ Wit₂ Comm₂ Chal Resp₂}
    {sim₁ : Stmt₁ → Chal → SimRand₁ → Comm₁ × Resp₁}
    {sim₂ : Stmt₂ → Chal → SimRand₂ → Comm₂ × Resp₂}
    (hzk₁ : IsPerfectHVZK P₁ sim₁) (hzk₂ : IsPerfectHVZK P₂ sim₂) :
    IsPerfectHVZK (sigmaAND P₁ P₂) (andSim sim₁ sim₂) := by
  refine ⟨?_, ?_⟩
  · intro x e s
    simp only [sigmaAND, andSim, Bool.and_eq_true]
    exact ⟨hzk₁.1 x.1 e s.1, hzk₂.1 x.2 e s.2⟩
  · intro x w hR e
    rw [tvDist_eq_zero_iff, realTranscriptDist_eq_sim_iff]
    have h1 := (realTranscriptDist_eq_sim_iff P₁ sim₁ x.1 w.1 e).mp
      ((tvDist_eq_zero_iff _ _).mp (hzk₁.2 x.1 w.1 hR.1 e))
    have h2 := (realTranscriptDist_eq_sim_iff P₂ sim₂ x.2 w.2 e).mp
      ((tvDist_eq_zero_iff _ _).mp (hzk₂.2 x.2 w.2 hR.2 e))
    let reorder : (Comm₁ × Resp₁) × (Comm₂ × Resp₂) → (Comm₁ × Comm₂) × (Resp₁ × Resp₂) :=
      fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
    exact sampleDist_prod_map_post h1 h2 reorder

/-- **Cramer–Damgård–Schoenmakers (1994) `OR`-Composition (`sigmaOR`)**:
Proves knowledge of a witness for EITHER `R₁ x₁ w₁` OR `R₂ x₂ w₂` (`Wit₁ ⊕ Wit₂`) over any finite
additive abelian challenge group `Chal`, splitting `e = e₁ + e₂` by simulating the unknown branch
and running the real prover on the known branch — without revealing which witness is held. -/
def sigmaOR {Stmt₁ Wit₁ Comm₁ Resp₁ SimRand₁ Stmt₂ Wit₂ Comm₂ Resp₂ SimRand₂ Chal : Type}
    [Fintype Chal] [Nonempty Chal] [AddCommGroup Chal] [DecidableEq Chal]
    [Fintype SimRand₁] [Nonempty SimRand₁] [Fintype SimRand₂] [Nonempty SimRand₂]
    (P₁ : SigmaProtocol Stmt₁ Wit₁ Comm₁ Chal Resp₁)
    (P₂ : SigmaProtocol Stmt₂ Wit₂ Comm₂ Chal Resp₂)
    (sim₁ : Stmt₁ → Chal → SimRand₁ → Comm₁ × Resp₁)
    (sim₂ : Stmt₂ → Chal → SimRand₂ → Comm₂ × Resp₂) :
    SigmaProtocol (Stmt₁ × Stmt₂) (Wit₁ ⊕ Wit₂) (Comm₁ × Comm₂) Chal (Chal × Chal × Resp₁ × Resp₂)
    where
  Rand := Chal × P₁.Rand × SimRand₁ × P₂.Rand × SimRand₂
  R x w := Sum.elim (P₁.R x.1) (P₂.R x.2) w
  commit x w r :=
    let (e_sim, r₁, s₁, r₂, s₂) := r
    match w with
    | Sum.inl w₁ => (P₁.commit x.1 w₁ r₁, (sim₂ x.2 e_sim s₂).1)
    | Sum.inr w₂ => ((sim₁ x.1 e_sim s₁).1, P₂.commit x.2 w₂ r₂)
  respond x w r e :=
    let (e_sim, r₁, s₁, r₂, s₂) := r
    match w with
    | Sum.inl w₁ => (e - e_sim, e_sim, P₁.respond x.1 w₁ r₁ (e - e_sim), (sim₂ x.2 e_sim s₂).2)
    | Sum.inr w₂ => (e_sim, e - e_sim, (sim₁ x.1 e_sim s₁).2, P₂.respond x.2 w₂ r₂ (e - e_sim))
  verify x a e z :=
    let (e₁, e₂, z₁, z₂) := z
    decide (e₁ + e₂ = e) && P₁.verify x.1 a.1 e₁ z₁ && P₂.verify x.2 a.2 e₂ z₂

/-- Explicit `2`-special-soundness extractor for CDS `sigmaOR`: from two accepting transcripts with
`e ≠ e'`, at least one split challenge differs (`e₁ ≠ e₁'` or `e₂ ≠ e₂'`), allowing witness
extraction on that branch. -/
def orExtract {Stmt₁ Wit₁ Comm₁ Resp₁ Stmt₂ Wit₂ Comm₂ Resp₂ Chal : Type} [DecidableEq Chal]
    (extract₁ : Stmt₁ → Comm₁ → Chal → Resp₁ → Chal → Resp₁ → Wit₁)
    (extract₂ : Stmt₂ → Comm₂ → Chal → Resp₂ → Chal → Resp₂ → Wit₂) :
    (Stmt₁ × Stmt₂) → (Comm₁ × Comm₂) → Chal → (Chal × Chal × Resp₁ × Resp₂) →
      Chal → (Chal × Chal × Resp₁ × Resp₂) → (Wit₁ ⊕ Wit₂) :=
  fun x a _ z _ z' =>
    let (e₁, e₂, z₁, z₂) := z
    let (e₁', e₂', z₁', z₂') := z'
    if e₁ ≠ e₁' then
      Sum.inl (extract₁ x.1 a.1 e₁ z₁ e₁' z₁')
    else
      Sum.inr (extract₂ x.2 a.2 e₂ z₂ e₂' z₂')

/-- Explicit simulator for CDS `sigmaOR`: chooses `e₂` uniformly, sets `e₁ = e - e₂`, and runs
`sim₁` on `e₁` and `sim₂` on `e₂`. -/
def orSim {Stmt₁ Comm₁ Resp₁ SimRand₁ Stmt₂ Comm₂ Resp₂ SimRand₂ Chal : Type} [AddCommGroup Chal]
    (sim₁ : Stmt₁ → Chal → SimRand₁ → Comm₁ × Resp₁)
    (sim₂ : Stmt₂ → Chal → SimRand₂ → Comm₂ × Resp₂) :
    (Stmt₁ × Stmt₂) → Chal → (Chal × SimRand₁ × SimRand₂) →
      (Comm₁ × Comm₂) × (Chal × Chal × Resp₁ × Resp₂) :=
  fun x e s =>
    let (e₂, s₁, s₂) := s
    let e₁ := e - e₂
    let p₁ := sim₁ x.1 e₁ s₁
    let p₂ := sim₂ x.2 e₂ s₂
    ((p₁.1, p₂.1), (e₁, e₂, p₁.2, p₂.2))

theorem sigmaOR_exists_witness_iff
    {Stmt₁ Wit₁ Comm₁ Resp₁ SimRand₁ Stmt₂ Wit₂ Comm₂ Resp₂ SimRand₂ Chal : Type}
    [Fintype Chal] [Nonempty Chal] [AddCommGroup Chal] [DecidableEq Chal]
    [Fintype SimRand₁] [Nonempty SimRand₁] [Fintype SimRand₂] [Nonempty SimRand₂]
    (P₁ : SigmaProtocol Stmt₁ Wit₁ Comm₁ Chal Resp₁)
    (P₂ : SigmaProtocol Stmt₂ Wit₂ Comm₂ Chal Resp₂)
    (sim₁ : Stmt₁ → Chal → SimRand₁ → Comm₁ × Resp₁)
    (sim₂ : Stmt₂ → Chal → SimRand₂ → Comm₂ × Resp₂)
    (x : Stmt₁ × Stmt₂) :
    (∃ w : Wit₁ ⊕ Wit₂, (sigmaOR P₁ P₂ sim₁ sim₂).R x w) ↔
      (∃ w₁ : Wit₁, P₁.R x.1 w₁) ∨ (∃ w₂ : Wit₂, P₂.R x.2 w₂) := by
  constructor
  · rintro ⟨w₁ | w₂, hw⟩
    · exact Or.inl ⟨w₁, hw⟩
    · exact Or.inr ⟨w₂, hw⟩
  · rintro (⟨w₁, hw₁⟩ | ⟨w₂, hw₂⟩)
    · exact ⟨Sum.inl w₁, hw₁⟩
    · exact ⟨Sum.inr w₂, hw₂⟩

theorem sigmaOR_complete
    {Stmt₁ Wit₁ Comm₁ Resp₁ SimRand₁ Stmt₂ Wit₂ Comm₂ Resp₂ SimRand₂ Chal : Type}
    [Fintype Chal] [Nonempty Chal] [AddCommGroup Chal] [DecidableEq Chal]
    [Fintype SimRand₁] [Nonempty SimRand₁] [Fintype SimRand₂] [Nonempty SimRand₂]
    {P₁ : SigmaProtocol Stmt₁ Wit₁ Comm₁ Chal Resp₁}
    {P₂ : SigmaProtocol Stmt₂ Wit₂ Comm₂ Chal Resp₂}
    {sim₁ : Stmt₁ → Chal → SimRand₁ → Comm₁ × Resp₁}
    {sim₂ : Stmt₂ → Chal → SimRand₂ → Comm₂ × Resp₂}
    (hc₁ : IsComplete P₁) (hc₂ : IsComplete P₂)
    (hacc₁ : ∀ x e s, P₁.verify x (sim₁ x e s).1 e (sim₁ x e s).2 = true)
    (hacc₂ : ∀ x e s, P₂.verify x (sim₂ x e s).1 e (sim₂ x e s).2 = true) :
    IsComplete (sigmaOR P₁ P₂ sim₁ sim₂) := by
  rintro ⟨x₁, x₂⟩ (w₁ | w₂) hR ⟨e_sim, r₁, s₁, r₂, s₂⟩ e
  · simp only [sigmaOR, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨sub_add_cancel e e_sim, hc₁ x₁ w₁ hR r₁ (e - e_sim)⟩, hacc₂ x₂ e_sim s₂⟩
  · simp only [sigmaOR, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨add_sub_cancel e_sim e, hacc₁ x₁ e_sim s₁⟩, hc₂ x₂ w₂ hR r₂ (e - e_sim)⟩

theorem sigmaOR_specialSound
    {Stmt₁ Wit₁ Comm₁ Resp₁ SimRand₁ Stmt₂ Wit₂ Comm₂ Resp₂ SimRand₂ Chal : Type}
    [Fintype Chal] [Nonempty Chal] [AddCommGroup Chal] [DecidableEq Chal]
    [Fintype SimRand₁] [Nonempty SimRand₁] [Fintype SimRand₂] [Nonempty SimRand₂]
    {P₁ : SigmaProtocol Stmt₁ Wit₁ Comm₁ Chal Resp₁}
    {P₂ : SigmaProtocol Stmt₂ Wit₂ Comm₂ Chal Resp₂}
    {sim₁ : Stmt₁ → Chal → SimRand₁ → Comm₁ × Resp₁}
    {sim₂ : Stmt₂ → Chal → SimRand₂ → Comm₂ × Resp₂}
    {extract₁ : Stmt₁ → Comm₁ → Chal → Resp₁ → Chal → Resp₁ → Wit₁}
    {extract₂ : Stmt₂ → Comm₂ → Chal → Resp₂ → Chal → Resp₂ → Wit₂}
    (hs₁ : HasSpecialSoundness P₁ extract₁) (hs₂ : HasSpecialSoundness P₂ extract₂) :
    HasSpecialSoundness (sigmaOR P₁ P₂ sim₁ sim₂) (orExtract extract₁ extract₂) := by
  rintro ⟨x₁, x₂⟩ ⟨a₁, a₂⟩ e ⟨e₁, e₂, z₁, z₂⟩ e' ⟨e₁', e₂', z₁', z₂'⟩ hne h1 h2
  simp only [sigmaOR, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
  rcases h1 with ⟨⟨hsum1, hv11⟩, hv12⟩
  rcases h2 with ⟨⟨hsum2, hv21⟩, hv22⟩
  dsimp only [sigmaOR, orExtract]
  split_ifs with he1
  · exact hs₁ x₁ a₁ e₁ z₁ e₁' z₁' he1 hv11 hv21
  · push Not at he1
    have he2 : e₂ ≠ e₂' := by
      intro he2eq
      apply hne
      rw [← hsum1, ← hsum2, he1, he2eq]
    exact hs₂ x₂ a₂ e₂ z₂ e₂' z₂' he2 hv12 hv22

theorem sigmaOR_perfectHVZK
    {Stmt₁ Wit₁ Comm₁ Resp₁ SimRand₁ Stmt₂ Wit₂ Comm₂ Resp₂ SimRand₂ Chal : Type}
    [Fintype Chal] [Nonempty Chal] [AddCommGroup Chal] [DecidableEq Chal]
    [Fintype SimRand₁] [Nonempty SimRand₁] [Fintype SimRand₂] [Nonempty SimRand₂]
    [Fintype Comm₁] [Fintype Resp₁] [Fintype Comm₂] [Fintype Resp₂]
    {P₁ : SigmaProtocol Stmt₁ Wit₁ Comm₁ Chal Resp₁}
    {P₂ : SigmaProtocol Stmt₂ Wit₂ Comm₂ Chal Resp₂}
    {sim₁ : Stmt₁ → Chal → SimRand₁ → Comm₁ × Resp₁}
    {sim₂ : Stmt₂ → Chal → SimRand₂ → Comm₂ × Resp₂}
    (hzk₁ : IsPerfectHVZK P₁ sim₁) (hzk₂ : IsPerfectHVZK P₂ sim₂) :
    IsPerfectHVZK (sigmaOR P₁ P₂ sim₁ sim₂) (orSim sim₁ sim₂) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x₁, x₂⟩ e ⟨e₂, s₁, s₂⟩
    simp only [sigmaOR, orSim, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨sub_add_cancel e e₂, hzk₁.1 x₁ (e - e₂) s₁⟩, hzk₂.1 x₂ e₂ s₂⟩
  · rintro ⟨x₁, x₂⟩ (w₁ | w₂) hR e
    · rw [tvDist_eq_zero_iff, realTranscriptDist_eq_sim_iff]
      refine sampleDist_prod_fiber_eq fun e₂ => ?_
      let eSwap : (P₁.Rand × SimRand₁ × P₂.Rand × SimRand₂) ≃
          ((P₁.Rand × SimRand₂) × (SimRand₁ × P₂.Rand)) :=
        { toFun := fun p => ((p.1, p.2.2.2), (p.2.1, p.2.2.1))
          invFun := fun q => (q.1.1, q.2.1, q.2.2, q.1.2)
          left_inv := fun ⟨_, _, _, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
      let post : (Comm₁ × Resp₁) × (Comm₂ × Resp₂) →
          (Comm₁ × Comm₂) × (Chal × Chal × Resp₁ × Resp₂) :=
        fun p => ((p.1.1, p.2.1), (e - e₂, e₂, p.1.2, p.2.2))
      have h1 :
          sampleDist (fun p : P₁.Rand × SimRand₁ × P₂.Rand × SimRand₂ =>
            ((sigmaOR P₁ P₂ sim₁ sim₂).commit (x₁, x₂) (Sum.inl w₁) (e₂, p),
              (sigmaOR P₁ P₂ sim₁ sim₂).respond (x₁, x₂) (Sum.inl w₁) (e₂, p) e)) =
            sampleDist (fun q : (P₁.Rand × SimRand₂) × (SimRand₁ × P₂.Rand) =>
              post ((P₁.commit x₁ w₁ q.1.1, P₁.respond x₁ w₁ q.1.1 (e - e₂)), sim₂ x₂ e₂ q.1.2)) :=
        sampleDist_eq_of_equiv eSwap fun ⟨r₁, s₁, r₂, s₂⟩ => rfl
      rw [h1, sampleDist_ignore_snd (fun p : P₁.Rand × SimRand₂ =>
        post ((P₁.commit x₁ w₁ p.1, P₁.respond x₁ w₁ p.1 (e - e₂)), sim₂ x₂ e₂ p.2))]
      have hzk1_eq := (realTranscriptDist_eq_sim_iff P₁ sim₁ x₁ w₁ (e - e₂)).mp
        ((tvDist_eq_zero_iff _ _).mp (hzk₁.2 x₁ w₁ hR (e - e₂)))
      exact sampleDist_prod_map_post hzk1_eq rfl post
    · rw [tvDist_eq_zero_iff, realTranscriptDist_eq_sim_iff]
      let chalFlip : (Chal × P₁.Rand × SimRand₁ × P₂.Rand × SimRand₂) ≃
          (Chal × P₁.Rand × SimRand₁ × P₂.Rand × SimRand₂) :=
        (Equiv.subLeft e).prodCongr (Equiv.refl _)
      have hflip :
          sampleDist (fun r : Chal × P₁.Rand × SimRand₁ × P₂.Rand × SimRand₂ =>
            ((sigmaOR P₁ P₂ sim₁ sim₂).commit (x₁, x₂) (Sum.inr w₂) r,
              (sigmaOR P₁ P₂ sim₁ sim₂).respond (x₁, x₂) (Sum.inr w₂) r e)) =
            sampleDist (fun r : Chal × P₁.Rand × SimRand₁ × P₂.Rand × SimRand₂ =>
              let (e₂, r₁, s₁, r₂, s₂) := r
              (((sim₁ x₁ (e - e₂) s₁).1, P₂.commit x₂ w₂ r₂),
                (e - e₂, e₂, (sim₁ x₁ (e - e₂) s₁).2, P₂.respond x₂ w₂ r₂ e₂))) := by
        refine sampleDist_eq_of_equiv chalFlip ?_
        rintro ⟨e_sim, r₁, s₁, r₂, s₂⟩
        simp only [chalFlip, Equiv.prodCongr_apply, Equiv.subLeft_apply, Equiv.refl_apply,
          Prod.map_apply, sigmaOR, sub_sub_cancel]
      trans (sampleDist (fun r : Chal × P₁.Rand × SimRand₁ × P₂.Rand × SimRand₂ =>
        ((sigmaOR P₁ P₂ sim₁ sim₂).commit (x₁, x₂) (Sum.inr w₂) r,
          (sigmaOR P₁ P₂ sim₁ sim₂).respond (x₁, x₂) (Sum.inr w₂) r e)))
      · rfl
      rw [hflip]
      refine sampleDist_prod_fiber_eq fun e₂ => ?_
      let eSwap : (P₁.Rand × SimRand₁ × P₂.Rand × SimRand₂) ≃
          ((SimRand₁ × P₂.Rand) × (P₁.Rand × SimRand₂)) :=
        { toFun := fun p => ((p.2.1, p.2.2.1), (p.1, p.2.2.2))
          invFun := fun q => (q.2.1, q.1.1, q.1.2, q.2.2)
          left_inv := fun ⟨_, _, _, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
      let post : (Comm₁ × Resp₁) × (Comm₂ × Resp₂) →
          (Comm₁ × Comm₂) × (Chal × Chal × Resp₁ × Resp₂) :=
        fun p => ((p.1.1, p.2.1), (e - e₂, e₂, p.1.2, p.2.2))
      have h1 :
          sampleDist (fun p : P₁.Rand × SimRand₁ × P₂.Rand × SimRand₂ =>
            let (r₁, s₁, r₂, s₂) := p
            (((sim₁ x₁ (e - e₂) s₁).1, P₂.commit x₂ w₂ r₂),
              (e - e₂, e₂, (sim₁ x₁ (e - e₂) s₁).2, P₂.respond x₂ w₂ r₂ e₂))) =
            sampleDist (fun q : (SimRand₁ × P₂.Rand) × (P₁.Rand × SimRand₂) =>
              post (sim₁ x₁ (e - e₂) q.1.1, (P₂.commit x₂ w₂ q.1.2, P₂.respond x₂ w₂ q.1.2 e₂))) :=
        sampleDist_eq_of_equiv eSwap fun ⟨r₁, s₁, r₂, s₂⟩ => rfl
      rw [h1, sampleDist_ignore_snd (fun p : SimRand₁ × P₂.Rand =>
        post (sim₁ x₁ (e - e₂) p.1, (P₂.commit x₂ w₂ p.2, P₂.respond x₂ w₂ p.2 e₂)))]
      have hzk2_eq := (realTranscriptDist_eq_sim_iff P₂ sim₂ x₂ w₂ e₂).mp
        ((tvDist_eq_zero_iff _ _).mp (hzk₂.2 x₂ w₂ hR e₂))
      exact sampleDist_prod_map_post rfl hzk2_eq post

/-- **Exact Witness Indistinguishability of CDS `sigmaOR` (`TV = 0`)**:
Whenever BOTH `R₁ x₁ w₁` and `R₂ x₂ w₂` hold, real transcripts generated using witness `w₁`
(`Sum.inl w₁`) and real transcripts generated using witness `w₂` (`Sum.inr w₂`) have the
**EXACT SAME distribution** (`TV = 0`) for every challenge `e` — even an unbounded verifier
cannot tell which witness the prover used! -/
theorem sigmaOR_witness_indistinguishable
    {Stmt₁ Wit₁ Comm₁ Resp₁ SimRand₁ Stmt₂ Wit₂ Comm₂ Resp₂ SimRand₂ Chal : Type}
    [Fintype Chal] [Nonempty Chal] [AddCommGroup Chal] [DecidableEq Chal]
    [Fintype SimRand₁] [Nonempty SimRand₁] [Fintype SimRand₂] [Nonempty SimRand₂]
    [Fintype Comm₁] [Fintype Resp₁] [Fintype Comm₂] [Fintype Resp₂]
    {P₁ : SigmaProtocol Stmt₁ Wit₁ Comm₁ Chal Resp₁}
    {P₂ : SigmaProtocol Stmt₂ Wit₂ Comm₂ Chal Resp₂}
    {sim₁ : Stmt₁ → Chal → SimRand₁ → Comm₁ × Resp₁}
    {sim₂ : Stmt₂ → Chal → SimRand₂ → Comm₂ × Resp₂}
    (hzk₁ : IsPerfectHVZK P₁ sim₁) (hzk₂ : IsPerfectHVZK P₂ sim₂)
    {x : Stmt₁ × Stmt₂} {w₁ : Wit₁} {w₂ : Wit₂}
    (hR₁ : P₁.R x.1 w₁) (hR₂ : P₂.R x.2 w₂) (e : Chal) :
    tvDist
      ((sigmaOR P₁ P₂ sim₁ sim₂).realTranscriptDist x (Sum.inl w₁) e)
      ((sigmaOR P₁ P₂ sim₁ sim₂).realTranscriptDist x (Sum.inr w₂) e) = 0 := by
  have hzkOR := sigmaOR_perfectHVZK hzk₁ hzk₂
  have h1 := (tvDist_eq_zero_iff _ _).mp (hzkOR.2 x (Sum.inl w₁) hR₁ e)
  have h2 := (tvDist_eq_zero_iff _ _).mp (hzkOR.2 x (Sum.inr w₂) hR₂ e)
  rw [tvDist_eq_zero_iff, h1, h2]

/-- Joint-transcript witness indistinguishability of CDS `sigmaOR` over uniform challenges
`e ~ U(Chal)` (`TV = 0`). -/
theorem sigmaOR_joint_witness_indistinguishable
    {Stmt₁ Wit₁ Comm₁ Resp₁ SimRand₁ Stmt₂ Wit₂ Comm₂ Resp₂ SimRand₂ Chal : Type}
    [Fintype Chal] [Nonempty Chal] [AddCommGroup Chal] [DecidableEq Chal]
    [Fintype SimRand₁] [Nonempty SimRand₁] [Fintype SimRand₂] [Nonempty SimRand₂]
    [Fintype Comm₁] [Fintype Resp₁] [Fintype Comm₂] [Fintype Resp₂]
    {P₁ : SigmaProtocol Stmt₁ Wit₁ Comm₁ Chal Resp₁}
    {P₂ : SigmaProtocol Stmt₂ Wit₂ Comm₂ Chal Resp₂}
    {sim₁ : Stmt₁ → Chal → SimRand₁ → Comm₁ × Resp₁}
    {sim₂ : Stmt₂ → Chal → SimRand₂ → Comm₂ × Resp₂}
    (hzk₁ : IsPerfectHVZK P₁ sim₁) (hzk₂ : IsPerfectHVZK P₂ sim₂)
    {x : Stmt₁ × Stmt₂} {w₁ : Wit₁} {w₂ : Wit₂}
    (hR₁ : P₁.R x.1 w₁) (hR₂ : P₂.R x.2 w₂) :
    tvDist
      ((sigmaOR P₁ P₂ sim₁ sim₂).realJointTranscriptDist x (Sum.inl w₁))
      ((sigmaOR P₁ P₂ sim₁ sim₂).realJointTranscriptDist x (Sum.inr w₂)) = 0 := by
  have hzkOR := sigmaOR_perfectHVZK hzk₁ hzk₂
  have h1 := (tvDist_eq_zero_iff _ _).mp
    (isPerfectHVZK_joint_tv_zero hzkOR (x := x) (w := Sum.inl w₁) hR₁)
  have h2 := (tvDist_eq_zero_iff _ _).mp
    (isPerfectHVZK_joint_tv_zero hzkOR (x := x) (w := Sum.inr w₂) hR₂)
  rw [tvDist_eq_zero_iff, h1, h2]

/-! ## Section 2 — Schnorr Identification Protocol & 1-of-2 Ring Proof on `Secp256k1.Subgroup` -/

/-- Concrete `Secp256k1` order bound: `1 / Secp256k1.n < 2⁻²⁵⁵`. -/
theorem inv_secp256k1_n_lt_2pow_neg255 :
    (1 : ℝ) / (Secp256k1.n : ℝ) < (2 : ℝ) ^ (-(255 : ℝ)) := by
  have hn_gt : (2 : ℝ) ^ (255 : ℕ) < (Secp256k1.n : ℝ) := by
    exact_mod_cast (show 2 ^ 255 < Secp256k1.n by decide)
  have hn_pos : (0 : ℝ) < (Secp256k1.n : ℝ) := Nat.cast_pos.mpr Secp256k1.n_prime.pos
  rw [one_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    show (2 : ℝ) ^ (255 : ℝ) = (2 : ℝ) ^ (255 : ℕ) by exact_mod_cast Real.rpow_natCast (2 : ℝ) 255]
  exact (inv_lt_inv₀ hn_pos (by positivity)).mpr hn_gt

/-- Helper: algebraic extraction of a scalar `k` from two linear equations
`z₁ • P = A + e₁ • Q` and `z₂ • P = A + e₂ • Q` with `e₁ ≠ e₂` over `ZMod Secp256k1.n`. -/
private theorem extract_scalar_of_two_eqs
    {P Q A : Secp256k1.Subgroup} {e₁ z₁ e₂ z₂ : ZMod Secp256k1.n}
    (hne : e₁ ≠ e₂)
    (h1 : z₁ • P = A + e₁ • Q)
    (h2 : z₂ • P = A + e₂ • Q) :
    ((z₁ - z₂) * (e₁ - e₂)⁻¹) • P = Q := by
  have hsub : (z₁ - z₂) • P = (e₁ - e₂) • Q := by
    rw [sub_smul, sub_smul, h1, h2]
    abel
  have hde : e₁ - e₂ ≠ 0 := sub_ne_zero.mpr hne
  have hmul := congrArg (fun X : Secp256k1.Subgroup => (e₁ - e₂)⁻¹ • X) hsub
  simp only [smul_smul, inv_mul_cancel₀ hde, one_smul] at hmul
  rwa [mul_comm] at hmul

/-- **Schnorr Identification Protocol on Bitcoin's `Secp256k1.Subgroup`**:
Proves knowledge of secret key `k : ZMod Secp256k1.n` such that `k • gen = Q`
("showing the clock without telling you the shift"). -/
def schnorrSigma :
    SigmaProtocol Secp256k1.Subgroup (ZMod Secp256k1.n)
      Secp256k1.Subgroup (ZMod Secp256k1.n) (ZMod Secp256k1.n) where
  Rand := ZMod Secp256k1.n
  R Q k := k • gen = Q
  commit _ _ r := r • gen
  respond _ k r e := r + e * k
  verify Q R e z := by
    classical
    exact decide (z • gen = R + e • Q)

/-- Explicit `2`-special-soundness secret-key extractor for Schnorr on `Secp256k1.Subgroup`. -/
def schnorrExtract :
    Secp256k1.Subgroup → Secp256k1.Subgroup → ZMod Secp256k1.n → ZMod Secp256k1.n →
      ZMod Secp256k1.n → ZMod Secp256k1.n → ZMod Secp256k1.n :=
  fun _ _ e₁ z₁ e₂ z₂ => (z₁ - z₂) * (e₁ - e₂)⁻¹

/-- Explicit zero-knowledge simulator for Schnorr on `Secp256k1.Subgroup`:
samples `z` uniformly and sets `R = z • gen - e • Q`. -/
def schnorrSim :
    Secp256k1.Subgroup → ZMod Secp256k1.n → ZMod Secp256k1.n →
      Secp256k1.Subgroup × ZMod Secp256k1.n :=
  fun Q e z => (z • gen - e • Q, z)

theorem schnorrSigma_complete : IsComplete schnorrSigma := by
  intro Q k hk (r : ZMod Secp256k1.n) e
  classical
  change decide ((r + e * k) • gen = r • gen + e • Q) = true
  rw [decide_eq_true_eq, add_smul, mul_smul, hk]

theorem schnorrSigma_specialSound : HasSpecialSoundness schnorrSigma schnorrExtract := by
  classical
  intro Q R e₁ z₁ e₂ z₂ hne h1 h2
  simp only [schnorrSigma, decide_eq_true_eq] at h1 h2
  exact extract_scalar_of_two_eqs hne h1 h2

theorem schnorrSigma_perfectHVZK : IsPerfectHVZK schnorrSigma schnorrSim := by
  refine isPerfectHVZK_of_equiv schnorrSigma schnorrSim ?_ ?_
  · intro Q e z
    classical
    simp only [schnorrSigma, schnorrSim, decide_eq_true_eq, sub_add_cancel]
  · intro Q k hk e
    refine ⟨(Equiv.addRight (e * k) : ZMod Secp256k1.n ≃ ZMod Secp256k1.n),
      fun (r : ZMod Secp256k1.n) => ?_⟩
    change ((r + e * k) • gen - e • Q, r + e * k) = (r • gen, r + e * k)
    congr 1
    rw [add_smul, mul_smul, hk, add_sub_cancel_right]

/-- **Schnorr Soundness Error `< 2⁻²⁵⁵` & Knowledge-Extraction Bound on `Secp256k1.Subgroup`**:
1. Single-challenge soundness floor `1 / |Chal| = 1 / Secp256k1.n < 2⁻²⁵⁵`.
2. Knowledge-soundness dichotomy: for every public key `Q` and cheating prover `(R, resp)`,
   EITHER its acceptance probability is `≤ 1 / n < 2⁻²⁵⁵`, OR `schnorrExtract` recovers the exact
   private key `k` (`k • gen = Q`) from two distinct accepting transcripts.
3. Exact rewinding extraction identity: `Pr[rewinding extracts k] = ε · (ε - 1 / n)`. -/
theorem schnorrSigma_cheating_prob_lt_2pow_neg255 :
    ((1 : ℝ) / (Fintype.card (ZMod Secp256k1.n) : ℝ) = 1 / (Secp256k1.n : ℝ) ∧
      (1 : ℝ) / (Secp256k1.n : ℝ) < (2 : ℝ) ^ (-(255 : ℝ))) ∧
    (∀ (Q R : Secp256k1.Subgroup) (resp : ZMod Secp256k1.n → ZMod Secp256k1.n),
      (cheatingSuccessProb schnorrSigma Q R resp ≤ 1 / (Secp256k1.n : ℝ) ∧
        cheatingSuccessProb schnorrSigma Q R resp < (2 : ℝ) ^ (-(255 : ℝ))) ∨
      ∃ e₁ e₂ : ZMod Secp256k1.n,
        e₁ ≠ e₂ ∧
        schnorrSigma.verify Q R e₁ (resp e₁) = true ∧
        schnorrSigma.verify Q R e₂ (resp e₂) = true ∧
        schnorrExtract Q R e₁ (resp e₁) e₂ (resp e₂) • gen = Q) ∧
    (∀ (Q R : Secp256k1.Subgroup) (resp : ZMod Secp256k1.n → ZMod Secp256k1.n),
      rewindingExtractProb schnorrSigma schnorrExtract Q R resp =
        cheatingSuccessProb schnorrSigma Q R resp *
          (cheatingSuccessProb schnorrSigma Q R resp - 1 / (Secp256k1.n : ℝ))) := by
  have hcard : (Fintype.card (ZMod Secp256k1.n) : ℝ) = (Secp256k1.n : ℝ) := by
    simp [ZMod.card]
  have hlt := inv_secp256k1_n_lt_2pow_neg255
  refine ⟨⟨by rw [hcard], hlt⟩, ?_, ?_⟩
  · intro Q R resp
    rcases sigma_knowledge_soundness_dichotomy schnorrSigma_specialSound Q R resp with hle | hex
    · rw [hcard] at hle
      exact Or.inl ⟨hle, lt_of_le_of_lt hle hlt⟩
    · exact Or.inr hex
  · intro Q R resp
    have hrew := sigma_rewinding_extraction_prob schnorrSigma_specialSound Q R resp
    rwa [hcard] at hrew

/-- **Concrete 1-of-2 Ring Proof on `Secp256k1.Subgroup` via CDS `sigmaOR`**:
Proves knowledge of the discrete logarithm of EITHER `Q₁` OR `Q₂` (`k₁ • gen = Q₁ ∨ k₂ • gen = Q₂`). -/
def secp256k1OneOfTwoSigma :
    SigmaProtocol (Secp256k1.Subgroup × Secp256k1.Subgroup) (ZMod Secp256k1.n ⊕ ZMod Secp256k1.n)
      (Secp256k1.Subgroup × Secp256k1.Subgroup) (ZMod Secp256k1.n)
      (ZMod Secp256k1.n × ZMod Secp256k1.n × ZMod Secp256k1.n × ZMod Secp256k1.n) :=
  sigmaOR schnorrSigma schnorrSigma schnorrSim schnorrSim

/-- Explicit extractor for the `secp256k1` 1-of-2 ring proof. -/
def secp256k1OneOfTwoExtract :=
  orExtract schnorrExtract schnorrExtract

/-- Explicit simulator for the `secp256k1` 1-of-2 ring proof. -/
def secp256k1OneOfTwoSim :=
  orSim schnorrSim schnorrSim

/-- **Concrete `secp256k1` 1-of-2 Ring Proof Theorem (`secp256k1_oneOfTwo_dlog_zk`)**:
Instantiates CDS `sigmaOR` on two Schnorr instances over Bitcoin's `Secp256k1.Subgroup`, proving:
1. Perfect completeness (knowing either `k₁` or `k₂` always accepts).
2. `2`-Special soundness (two distinct challenges extract `k₁` or `k₂`).
3. Perfect `HVZK` (`TV = 0`).
4. Exact Witness Indistinguishability (`TV = 0` between proving with `k₁` vs proving with `k₂`).
5. Knowledge soundness error `≤ 1 / Secp256k1.n < 2⁻²⁵⁵`. -/
theorem secp256k1_oneOfTwo_dlog_zk :
    IsComplete secp256k1OneOfTwoSigma ∧
    HasSpecialSoundness secp256k1OneOfTwoSigma secp256k1OneOfTwoExtract ∧
    IsPerfectHVZK secp256k1OneOfTwoSigma secp256k1OneOfTwoSim ∧
    (∀ (Q₁ Q₂ : Secp256k1.Subgroup) (k₁ k₂ e : ZMod Secp256k1.n),
      k₁ • gen = Q₁ → k₂ • gen = Q₂ →
      tvDist
        (secp256k1OneOfTwoSigma.realTranscriptDist (Q₁, Q₂) (Sum.inl k₁) e)
        (secp256k1OneOfTwoSigma.realTranscriptDist (Q₁, Q₂) (Sum.inr k₂) e) = 0) ∧
    (∀ (Q : Secp256k1.Subgroup × Secp256k1.Subgroup)
        (A : Secp256k1.Subgroup × Secp256k1.Subgroup)
        (resp : ZMod Secp256k1.n →
          ZMod Secp256k1.n × ZMod Secp256k1.n × ZMod Secp256k1.n × ZMod Secp256k1.n),
      (cheatingSuccessProb secp256k1OneOfTwoSigma Q A resp ≤ 1 / (Secp256k1.n : ℝ) ∧
        cheatingSuccessProb secp256k1OneOfTwoSigma Q A resp < (2 : ℝ) ^ (-(255 : ℝ))) ∨
      ∃ e₁ e₂ : ZMod Secp256k1.n,
        e₁ ≠ e₂ ∧
        secp256k1OneOfTwoSigma.verify Q A e₁ (resp e₁) = true ∧
        secp256k1OneOfTwoSigma.verify Q A e₂ (resp e₂) = true ∧
        secp256k1OneOfTwoSigma.R Q (secp256k1OneOfTwoExtract Q A e₁ (resp e₁) e₂ (resp e₂))) := by
  have hc : IsComplete secp256k1OneOfTwoSigma :=
    sigmaOR_complete schnorrSigma_complete schnorrSigma_complete
      schnorrSigma_perfectHVZK.1 schnorrSigma_perfectHVZK.1
  have hs : HasSpecialSoundness secp256k1OneOfTwoSigma secp256k1OneOfTwoExtract :=
    sigmaOR_specialSound schnorrSigma_specialSound schnorrSigma_specialSound
  have hzk : IsPerfectHVZK secp256k1OneOfTwoSigma secp256k1OneOfTwoSim :=
    sigmaOR_perfectHVZK schnorrSigma_perfectHVZK schnorrSigma_perfectHVZK
  have hcard : (Fintype.card (ZMod Secp256k1.n) : ℝ) = (Secp256k1.n : ℝ) := by
    simp [ZMod.card]
  refine ⟨hc, hs, hzk, ?_, ?_⟩
  · intro Q₁ Q₂ k₁ k₂ e hk₁ hk₂
    exact sigmaOR_witness_indistinguishable schnorrSigma_perfectHVZK schnorrSigma_perfectHVZK
      (x := (Q₁, Q₂)) hk₁ hk₂ e
  · intro Q A resp
    rcases sigma_knowledge_soundness_dichotomy hs Q A resp with hle | hex
    · rw [hcard] at hle
      exact Or.inl ⟨hle, lt_of_le_of_lt hle inv_secp256k1_n_lt_2pow_neg255⟩
    · exact Or.inr hex

/-- **Concrete `secp256k1` 2-of-2 Conjunction Proof (`secp256k1_twoOfTwo_dlog_zk`)**:
Instantiates `sigmaAND` on two Schnorr instances over `Secp256k1.Subgroup`, simultaneously proving
knowledge of BOTH `k₁ • gen = Q₁` AND `k₂ • gen = Q₂` with perfect `HVZK` (`TV = 0`), `2`-special
soundness, and soundness error `< 2⁻²⁵⁵`. -/
theorem secp256k1_twoOfTwo_dlog_zk :
    IsComplete (sigmaAND schnorrSigma schnorrSigma) ∧
    HasSpecialSoundness (sigmaAND schnorrSigma schnorrSigma) (andExtract schnorrExtract schnorrExtract) ∧
    IsPerfectHVZK (sigmaAND schnorrSigma schnorrSigma) (andSim schnorrSim schnorrSim) ∧
    (∀ (Q A : Secp256k1.Subgroup × Secp256k1.Subgroup)
        (resp : ZMod Secp256k1.n → ZMod Secp256k1.n × ZMod Secp256k1.n),
      (cheatingSuccessProb (sigmaAND schnorrSigma schnorrSigma) Q A resp ≤ 1 / (Secp256k1.n : ℝ) ∧
        cheatingSuccessProb (sigmaAND schnorrSigma schnorrSigma) Q A resp < (2 : ℝ) ^ (-(255 : ℝ))) ∨
      ∃ e₁ e₂ : ZMod Secp256k1.n,
        e₁ ≠ e₂ ∧
        (sigmaAND schnorrSigma schnorrSigma).verify Q A e₁ (resp e₁) = true ∧
        (sigmaAND schnorrSigma schnorrSigma).verify Q A e₂ (resp e₂) = true ∧
        (sigmaAND schnorrSigma schnorrSigma).R Q
          (andExtract schnorrExtract schnorrExtract Q A e₁ (resp e₁) e₂ (resp e₂))) := by
  have hc := sigmaAND_complete schnorrSigma_complete schnorrSigma_complete
  have hs := sigmaAND_specialSound schnorrSigma_specialSound schnorrSigma_specialSound
  have hzk := sigmaAND_perfectHVZK schnorrSigma_perfectHVZK schnorrSigma_perfectHVZK
  have hcard : (Fintype.card (ZMod Secp256k1.n) : ℝ) = (Secp256k1.n : ℝ) := by
    simp [ZMod.card]
  refine ⟨hc, hs, hzk, fun Q A resp => ?_⟩
  rcases sigma_knowledge_soundness_dichotomy hs Q A resp with hle | hex
  · rw [hcard] at hle
    exact Or.inl ⟨hle, lt_of_le_of_lt hle inv_secp256k1_n_lt_2pow_neg255⟩
  · exact Or.inr hex

/-! ## Section 3 — Chaum–Pedersen DLEQ Protocol ("Same Secret Clock Shift Across Two Clocks!") -/

/-- A Diffie–Hellman / DLEQ statement `(G₁, H₁, G₂, H₂)` on `Secp256k1.Subgroup⁴`. -/
abbrev DLEQStmt :=
  Secp256k1.Subgroup × Secp256k1.Subgroup × Secp256k1.Subgroup × Secp256k1.Subgroup

/-- The DLEQ witness relation: `k` is the SAME discrete logarithm shift taking `G₁ ↦ H₁` and
`G₂ ↦ H₂` (used in Bitcoin Silent Payments, verifiable random functions, and adaptor signatures). -/
def dleqRel (stmt : DLEQStmt) (k : ZMod Secp256k1.n) : Prop :=
  k • stmt.1 = stmt.2.1 ∧ k • stmt.2.2.1 = stmt.2.2.2

/-- **Chaum–Pedersen DLEQ Sigma Protocol on Bitcoin's `Secp256k1.Subgroup`**:
Proves `k • G₁ = H₁ ∧ k • G₂ = H₂` without revealing `k`. -/
def chaumPedersenSigma :
    SigmaProtocol DLEQStmt (ZMod Secp256k1.n)
      (Secp256k1.Subgroup × Secp256k1.Subgroup) (ZMod Secp256k1.n) (ZMod Secp256k1.n) where
  Rand := ZMod Secp256k1.n
  R := dleqRel
  commit stmt _ r := (r • stmt.1, r • stmt.2.2.1)
  respond _ k r e := r + e * k
  verify stmt A e z := by
    classical
    exact decide (z • stmt.1 = A.1 + e • stmt.2.1 ∧ z • stmt.2.2.1 = A.2 + e • stmt.2.2.2)

/-- Explicit `2`-special-soundness extractor for Chaum–Pedersen DLEQ. -/
def chaumPedersenExtract :
    DLEQStmt → (Secp256k1.Subgroup × Secp256k1.Subgroup) → ZMod Secp256k1.n → ZMod Secp256k1.n →
      ZMod Secp256k1.n → ZMod Secp256k1.n → ZMod Secp256k1.n :=
  fun _ _ e₁ z₁ e₂ z₂ => (z₁ - z₂) * (e₁ - e₂)⁻¹

/-- Explicit zero-knowledge simulator for Chaum–Pedersen DLEQ:
samples `z` uniformly and sets `(A₁, A₂) = (z • G₁ - e • H₁, z • G₂ - e • H₂)`. -/
def chaumPedersenSim :
    DLEQStmt → ZMod Secp256k1.n → ZMod Secp256k1.n →
      (Secp256k1.Subgroup × Secp256k1.Subgroup) × ZMod Secp256k1.n :=
  fun stmt e z => ((z • stmt.1 - e • stmt.2.1, z • stmt.2.2.1 - e • stmt.2.2.2), z)

theorem chaumPedersen_complete : IsComplete chaumPedersenSigma := by
  rintro ⟨G₁, H₁, G₂, H₂⟩ k ⟨hk₁, hk₂⟩ (r : ZMod Secp256k1.n) e
  classical
  change decide ((r + e * k) • G₁ = r • G₁ + e • H₁ ∧ (r + e * k) • G₂ = r • G₂ + e • H₂) = true
  rw [decide_eq_true_eq]
  exact ⟨by rw [add_smul, mul_smul, hk₁], by rw [add_smul, mul_smul, hk₂]⟩

theorem chaumPedersen_specialSound :
    HasSpecialSoundness chaumPedersenSigma chaumPedersenExtract := by
  classical
  rintro ⟨G₁, H₁, G₂, H₂⟩ ⟨A₁, A₂⟩ e₁ z₁ e₂ z₂ hne h1 h2
  simp only [chaumPedersenSigma, decide_eq_true_eq] at h1 h2
  exact ⟨extract_scalar_of_two_eqs hne h1.1 h2.1, extract_scalar_of_two_eqs hne h1.2 h2.2⟩

theorem chaumPedersen_perfectHVZK : IsPerfectHVZK chaumPedersenSigma chaumPedersenSim := by
  refine isPerfectHVZK_of_equiv chaumPedersenSigma chaumPedersenSim ?_ ?_
  · rintro ⟨G₁, H₁, G₂, H₂⟩ e z
    classical
    simp only [chaumPedersenSigma, chaumPedersenSim, decide_eq_true_eq, sub_add_cancel, and_self]
  · rintro ⟨G₁, H₁, G₂, H₂⟩ k ⟨hk₁, hk₂⟩ e
    dsimp only at hk₁ hk₂
    refine ⟨(Equiv.addRight (e * k) : ZMod Secp256k1.n ≃ ZMod Secp256k1.n),
      fun (r : ZMod Secp256k1.n) => ?_⟩
    change (((r + e * k) • G₁ - e • H₁, (r + e * k) • G₂ - e • H₂), r + e * k) =
      ((r • G₁, r • G₂), r + e * k)
    congr 1
    exact Prod.ext
      (by dsimp only; rw [add_smul, mul_smul, hk₁, add_sub_cancel_right])
      (by dsimp only; rw [add_smul, mul_smul, hk₂, add_sub_cancel_right])

/-- **Chaum–Pedersen DLEQ Soundness Error `< 2⁻²⁵⁵` on `Secp256k1.Subgroup`**:
For ANY false DLEQ statement `¬ ∃ k, dleqRel stmt k` and ANY cheating prover `(A, resp)`,
its acceptance probability is `≤ 1 / Secp256k1.n < 2⁻²⁵⁵` (and similarly for randomized provers). -/
theorem chaumPedersen_cheating_prob_lt_2pow_neg255
    {stmt : DLEQStmt} (hfalse : ¬ ∃ k : ZMod Secp256k1.n, dleqRel stmt k)
    (A : Secp256k1.Subgroup × Secp256k1.Subgroup)
    (resp : ZMod Secp256k1.n → ZMod Secp256k1.n) :
    cheatingSuccessProb chaumPedersenSigma stmt A resp ≤ 1 / (Secp256k1.n : ℝ) ∧
      cheatingSuccessProb chaumPedersenSigma stmt A resp < (2 : ℝ) ^ (-(255 : ℝ)) := by
  have hcard : (Fintype.card (ZMod Secp256k1.n) : ℝ) = (Secp256k1.n : ℝ) := by
    simp [ZMod.card]
  have hle := sigma_cheating_prover_prob_le chaumPedersen_specialSound hfalse A resp
  rw [hcard] at hle
  exact ⟨hle, lt_of_le_of_lt hle inv_secp256k1_n_lt_2pow_neg255⟩

/-- Non-vacuous criterion for FALSE DLEQ statements on `Secp256k1.Subgroup`:
whenever `G₁ ≠ 0`, `G₂ ≠ 0`, and `k₁ ≠ k₂`, the tuple `(G₁, k₁ • G₁, G₂, k₂ • G₂)` has NO common
discrete log witness, so every cheating Chaum–Pedersen prover accepts with probability `< 2⁻²⁵⁵`. -/
theorem chaumPedersen_false_stmt_soundness
    {G₁ G₂ : Secp256k1.Subgroup} (hG₁ : G₁ ≠ 0) (hG₂ : G₂ ≠ 0)
    {k₁ k₂ : ZMod Secp256k1.n} (hne : k₁ ≠ k₂)
    (A : Secp256k1.Subgroup × Secp256k1.Subgroup)
    (resp : ZMod Secp256k1.n → ZMod Secp256k1.n) :
    (¬ ∃ k : ZMod Secp256k1.n, dleqRel (G₁, k₁ • G₁, G₂, k₂ • G₂) k) ∧
      cheatingSuccessProb chaumPedersenSigma (G₁, k₁ • G₁, G₂, k₂ • G₂) A resp ≤
        1 / (Secp256k1.n : ℝ) ∧
      cheatingSuccessProb chaumPedersenSigma (G₁, k₁ • G₁, G₂, k₂ • G₂) A resp <
        (2 : ℝ) ^ (-(255 : ℝ)) := by
  have hfalse : ¬ ∃ k : ZMod Secp256k1.n, dleqRel (G₁, k₁ • G₁, G₂, k₂ • G₂) k := by
    rintro ⟨k, hk₁, hk₂⟩
    have h1 : (k - k₁) • G₁ = 0 := by rw [sub_smul, hk₁, sub_self]
    have h2 : (k - k₂) • G₂ = 0 := by rw [sub_smul, hk₂, sub_self]
    have hk1_eq : k = k₁ := sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hG₁)
    have hk2_eq : k = k₂ := sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hG₂)
    exact hne (hk1_eq.symm.trans hk2_eq)
  have hbound := chaumPedersen_cheating_prob_lt_2pow_neg255 hfalse A resp
  exact ⟨hfalse, hbound.1, hbound.2⟩

/-- Randomized cheating prover bound for Chaum–Pedersen DLEQ on any false statement (`< 2⁻²⁵⁵`). -/
theorem chaumPedersen_randomized_cheating_prob_lt_2pow_neg255 {Ω : Type} [Fintype Ω]
    {stmt : DLEQStmt} (hfalse : ¬ ∃ k : ZMod Secp256k1.n, dleqRel stmt k)
    (D : FinDist Ω) (A : Ω → Secp256k1.Subgroup × Secp256k1.Subgroup)
    (resp : Ω → ZMod Secp256k1.n → ZMod Secp256k1.n) :
    expect D (fun ω => cheatingSuccessProb chaumPedersenSigma stmt (A ω) (resp ω)) ≤
        1 / (Secp256k1.n : ℝ) ∧
      expect D (fun ω => cheatingSuccessProb chaumPedersenSigma stmt (A ω) (resp ω)) <
        (2 : ℝ) ^ (-(255 : ℝ)) := by
  have hcard : (Fintype.card (ZMod Secp256k1.n) : ℝ) = (Secp256k1.n : ℝ) := by
    simp [ZMod.card]
  have hle := sigma_randomized_cheating_prover_prob_le chaumPedersen_specialSound hfalse D A resp
  rw [hcard] at hle
  exact ⟨hle, lt_of_le_of_lt hle inv_secp256k1_n_lt_2pow_neg255⟩

/-- Explicit non-vacuous witness of a false DLEQ tuple on `Secp256k1.Subgroup`:
`(gen, 1 • gen, gen, 2 • gen)` admits no common shift `k` and restricts every cheating prover
to success probability `< 2⁻²⁵⁵`. -/
theorem chaumPedersen_secp256k1_concrete_false_tuple
    (A : Secp256k1.Subgroup × Secp256k1.Subgroup)
    (resp : ZMod Secp256k1.n → ZMod Secp256k1.n) :
    (¬ ∃ k : ZMod Secp256k1.n, dleqRel (gen, (1 : ZMod Secp256k1.n) • gen, gen, (2 : ZMod Secp256k1.n) • gen) k) ∧
      cheatingSuccessProb chaumPedersenSigma
        (gen, (1 : ZMod Secp256k1.n) • gen, gen, (2 : ZMod Secp256k1.n) • gen) A resp <
        (2 : ℝ) ^ (-(255 : ℝ)) := by
  have h12 : (1 : ZMod Secp256k1.n) ≠ (2 : ZMod Secp256k1.n) := by
    intro h
    have h0 : (1 : ZMod Secp256k1.n) = 0 := by
      have hsub : (2 : ZMod Secp256k1.n) - 1 = 0 := sub_eq_zero.mpr h.symm
      norm_num at hsub
    exact one_ne_zero h0
  have h := chaumPedersen_false_stmt_soundness gen_ne_zero gen_ne_zero h12 A resp
  exact ⟨h.1, h.2.2⟩

/-- Explicit non-degenerate base-point characterization: for any nonzero `G₁, G₂ : Subgroup`,
`dleqRel (G₁, H₁, G₂, H₂) k` holds iff `k` is the unique discrete log of `H₁` in base `G₁` AND
of `H₂` in base `G₂`. -/
theorem chaumPedersen_unique_witness
    {G₁ H₁ G₂ H₂ : Secp256k1.Subgroup} (hG₁ : G₁ ≠ 0)
    {k k' : ZMod Secp256k1.n}
    (hk : dleqRel (G₁, H₁, G₂, H₂) k) (hk' : dleqRel (G₁, H₁, G₂, H₂) k') :
    k = k' := by
  have hsub : (k - k') • G₁ = 0 := by rw [sub_smul, hk.1, hk'.1, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hG₁)

/-! ## Section 4 — Pedersen Commitments on `Secp256k1.Subgroup` (Perfect Hiding + Exact ECDLP Binding + Homomorphism + Opening Sigma Protocol) -/

/-- **Pedersen Commitment on Bitcoin's `Secp256k1.Subgroup`**:
Given an auxiliary generator `H : Secp256k1.Subgroup` (ideally a nothing-up-my-sleeve point with
unknown discrete log base `G`), commits to message `m : ZMod n` with blinding factor `r : ZMod n`
via `C = m • G + r • H`. -/
def pedersenCommit (H : Secp256k1.Subgroup) (m r : ZMod Secp256k1.n) : Secp256k1.Subgroup :=
  m • gen + r • H

/-- Every nonzero point `H` of the prime-order cyclic group `Secp256k1.Subgroup` is a generator:
scalar multiplication `r ↦ r • H` is a bijection `ZMod n ≃ Subgroup`. -/
theorem subgroup_smul_bijective_of_ne_zero {H : Secp256k1.Subgroup} (hH : H ≠ 0) :
    Function.Bijective (fun r : ZMod Secp256k1.n => r • H) := by
  let d : ZMod Secp256k1.n := scalarEquiv.symm H
  have hd_eq : d • gen = H := scalarEquiv.apply_symm_apply H
  have hd_ne : d ≠ 0 := by
    intro hd0
    apply hH
    rw [← hd_eq, hd0, zero_smul]
  have hcomp :
      (fun r : ZMod Secp256k1.n => r • H) =
        (fun x : ZMod Secp256k1.n => x • gen) ∘ (fun r : ZMod Secp256k1.n => r * d) := by
    funext r
    simp only [Function.comp_apply, ← hd_eq, mul_smul]
  rw [hcomp]
  exact smul_gen_bijective.comp (Equiv.mulRight₀ d hd_ne).bijective

/-- For fixed `H ≠ 0` and any message `m`, `r ↦ pedersenCommit H m r` is a bijection
`ZMod n ≃ Subgroup`. -/
theorem pedersenCommit_bijective_in_blinding {H : Secp256k1.Subgroup} (hH : H ≠ 0)
    (m : ZMod Secp256k1.n) :
    Function.Bijective (fun r : ZMod Secp256k1.n => pedersenCommit H m r) := by
  have hcomp :
      (fun r : ZMod Secp256k1.n => pedersenCommit H m r) =
        (Equiv.addLeft (m • gen)) ∘ (fun r : ZMod Secp256k1.n => r • H) := rfl
  rw [hcomp]
  exact (Equiv.addLeft (m • gen)).bijective.comp (subgroup_smul_bijective_of_ne_zero hH)

/-- **Information-Theoretic Perfect Hiding (`pedersen_perfectly_hiding`)**:
For any `H ≠ 0` and ANY two messages `m₁, m₂ : ZMod Secp256k1.n`, sampling the blinding factor
`r` uniformly yields the **exact uniform distribution on `Secp256k1.Subgroup`** for BOTH messages,
so `TV(C(m₁, U), C(m₂, U)) = 0` (zero bits leaked even to an infinitely powerful adversary!). -/
theorem pedersen_perfectly_hiding {H : Secp256k1.Subgroup} (hH : H ≠ 0)
    (m₁ m₂ : ZMod Secp256k1.n) :
    sampleDist (pedersenCommit H m₁) = uniform Secp256k1.Subgroup ∧
    sampleDist (pedersenCommit H m₂) = uniform Secp256k1.Subgroup ∧
    sampleDist (pedersenCommit H m₁) = sampleDist (pedersenCommit H m₂) ∧
    tvDist (sampleDist (pedersenCommit H m₁)) (sampleDist (pedersenCommit H m₂)) = 0 := by
  have h1 : sampleDist (pedersenCommit H m₁) = uniform Secp256k1.Subgroup :=
    sampleDist_eq_uniform_of_bijective (pedersenCommit_bijective_in_blinding hH m₁)
  have h2 : sampleDist (pedersenCommit H m₂) = uniform Secp256k1.Subgroup :=
    sampleDist_eq_uniform_of_bijective (pedersenCommit_bijective_in_blinding hH m₂)
  refine ⟨h1, h2, h1.trans h2.symm, ?_⟩
  rw [tvDist_eq_zero_iff, h1, h2]

/-- **Perfect Statistical Independence from Any Message Prior**:
For EVERY prior distribution `μ : FinDist (ZMod Secp256k1.n)` on messages `m` and independent
uniform blinding `r`, the joint distribution of `(m, pedersenCommit H m r)` equals the exact
product distribution `μ × U(Subgroup)`. -/
theorem pedersen_perfect_secrecy_indep {H : Secp256k1.Subgroup} (hH : H ≠ 0)
    (μ : FinDist (ZMod Secp256k1.n)) :
    (prodDist μ (uniform (ZMod Secp256k1.n))).map (fun p => (p.1, pedersenCommit H p.1 p.2)) =
      prodDist μ (uniform Secp256k1.Subgroup) := by
  classical
  apply finDist_ext
  rintro ⟨m, C⟩
  rw [finDist_map_p, prodDist_p, uniform_p, Secp256k1.card_subgroup]
  let e : ZMod Secp256k1.n ≃ Secp256k1.Subgroup :=
    Equiv.ofBijective (pedersenCommit H m) (pedersenCommit_bijective_in_blinding hH m)
  let r0 : ZMod Secp256k1.n := e.symm C
  have hfilt :
      Finset.univ.filter (fun p : ZMod Secp256k1.n × ZMod Secp256k1.n =>
        (p.1, pedersenCommit H p.1 p.2) = (m, C)) = {(m, r0)} := by
    ext ⟨m', r'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl, hC⟩
      refine ⟨rfl, ?_⟩
      exact e.injective (hC.trans (e.apply_symm_apply C).symm)
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, e.apply_symm_apply C⟩
  rw [hfilt, Finset.sum_singleton, prodDist_p, uniform_p, ZMod.card]

/-- Product entropy additivity for independent finite distributions:
`H(μ × ν) = H(μ) + H(ν)` in bits. -/
theorem shannonEntropy_prodDist {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinDist α) (ν : FinDist β) :
    shannonEntropy (prodDist μ ν) = shannonEntropy μ + shannonEntropy ν := by
  have hent_mul : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      entTerm (a * b) = b * entTerm a + a * entTerm b := by
    intro a b ha hb
    rcases ha.eq_or_lt with rfl | ha'
    · simp [entTerm]
    · rcases hb.eq_or_lt with rfl | hb'
      · simp [entTerm]
      · have hab : 0 < a * b := mul_pos ha' hb'
        simp only [entTerm, not_le.mpr hab, not_le.mpr ha', not_le.mpr hb', ↓reduceIte]
        rw [Real.logb_mul ha'.ne' hb'.ne']
        ring
  unfold shannonEntropy
  rw [Fintype.sum_prod_type]
  have hterm : ∀ x : α, ∀ y : β,
      entTerm ((prodDist μ ν).p (x, y)) = ν.p y * entTerm (μ.p x) + μ.p x * entTerm (ν.p y) :=
    fun x y => hent_mul (μ.nonneg x) (ν.nonneg y)
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · simp_rw [← Finset.sum_mul, ν.sum_eq_one, one_mul]
  · simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]

/-- **Exact Zero Shannon Mutual Information (`I(M ; C) = 0` bits)**:
For ANY message distribution `μ : FinDist (ZMod Secp256k1.n)` and independent uniform blinding
`r ~ U(ZMod n)`, the Pedersen commitment `C = m • G + r • H` (`H ≠ 0`) reveals **literally `0` bits**
of Shannon mutual information about the committed message `m`. -/
theorem pedersen_zero_mutualInfo {H : Secp256k1.Subgroup} (hH : H ≠ 0)
    (μ : FinDist (ZMod Secp256k1.n)) :
    mutualInfo (prodDist μ (uniform (ZMod Secp256k1.n)))
      (fun p : ZMod Secp256k1.n × ZMod Secp256k1.n => p.1)
      (fun p : ZMod Secp256k1.n × ZMod Secp256k1.n => pedersenCommit H p.1 p.2) = 0 := by
  let joint := prodDist μ (uniform (ZMod Secp256k1.n))
  have hXY :
      joint.map (fun p => (p.1, pedersenCommit H p.1 p.2)) =
        prodDist μ (uniform Secp256k1.Subgroup) :=
    pedersen_perfect_secrecy_indep hH μ
  have hX : joint.map (fun p => p.1) = μ := by
    have h1 : joint.map (fun p => p.1) = (joint.map (fun p => (p.1, pedersenCommit H p.1 p.2))).map Prod.fst := by
      rw [finDist_map_comp]; rfl
    rw [h1, hXY]
    apply finDist_ext
    intro m
    classical
    rw [finDist_map_p]
    have hfilt :
        Finset.univ.filter (fun p : ZMod Secp256k1.n × Secp256k1.Subgroup => p.1 = m) =
          {m} ×ˢ (Finset.univ : Finset Secp256k1.Subgroup) := by
      ext ⟨m', C⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton, and_true]
    rw [hfilt, Finset.sum_product, Finset.sum_singleton]
    simp only [prodDist_p, ← Finset.mul_sum, (uniform Secp256k1.Subgroup).sum_eq_one, mul_one]
  have hY : joint.map (fun p => pedersenCommit H p.1 p.2) = uniform Secp256k1.Subgroup := by
    have h1 : joint.map (fun p => pedersenCommit H p.1 p.2) =
        (joint.map (fun p => (p.1, pedersenCommit H p.1 p.2))).map Prod.snd := by
      rw [finDist_map_comp]; rfl
    rw [h1, hXY]
    apply finDist_ext
    intro C
    classical
    rw [finDist_map_p]
    have hfilt :
        Finset.univ.filter (fun p : ZMod Secp256k1.n × Secp256k1.Subgroup => p.2 = C) =
          (Finset.univ : Finset (ZMod Secp256k1.n)) ×ˢ {C} := by
      ext ⟨m, C'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton]
    rw [hfilt, Finset.sum_product]
    simp only [Finset.sum_singleton, prodDist_p, ← Finset.sum_mul, μ.sum_eq_one, one_mul]
  unfold mutualInfo condEntropy SubmodularEntropyFloor.H
  change shannonEntropy (joint.map fun p => p.1) -
    (shannonEntropy (joint.map fun p => (p.1, pedersenCommit H p.1 p.2)) -
      shannonEntropy (joint.map fun p => pedersenCommit H p.1 p.2)) = 0
  rw [hX, hY, hXY, shannonEntropy_prodDist]
  ring

/-- **Exact Computational Binding Reduction (`pedersen_binding_extracts_dlog`)**:
Any commitment collision `pedersenCommit H m₁ r₁ = pedersenCommit H m₂ r₂` with `m₁ ≠ m₂`
immediately forces `r₁ ≠ r₂` and computes the exact discrete logarithm of `H` in base `G`:
`((m₁ - m₂) * (r₂ - r₁)⁻¹) • gen = H`. -/
theorem pedersen_binding_extracts_dlog (H : Secp256k1.Subgroup)
    {m₁ r₁ m₂ r₂ : ZMod Secp256k1.n}
    (hcoll : pedersenCommit H m₁ r₁ = pedersenCommit H m₂ r₂)
    (hm : m₁ ≠ m₂) :
    r₁ ≠ r₂ ∧ ((m₁ - m₂) * (r₂ - r₁)⁻¹) • gen = H := by
  have hsub : (m₁ - m₂) • gen = (r₂ - r₁) • H := by
    unfold pedersenCommit at hcoll
    rw [sub_smul, sub_smul]
    calc m₁ • gen - m₂ • gen
        = (m₁ • gen + r₁ • H) - r₁ • H - m₂ • gen := by abel
      _ = (m₂ • gen + r₂ • H) - r₁ • H - m₂ • gen := by rw [hcoll]
      _ = r₂ • H - r₁ • H := by abel
  have hr : r₁ ≠ r₂ := by
    intro hreq
    subst hreq
    rw [sub_self, zero_smul] at hsub
    have hm0 : m₁ - m₂ = 0 := (smul_eq_zero.mp hsub).resolve_right gen_ne_zero
    exact hm (sub_eq_zero.mp hm0)
  have hdr : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hr.symm
  have hmul := congrArg (fun X : Secp256k1.Subgroup => (r₂ - r₁)⁻¹ • X) hsub
  simp only [smul_smul, inv_mul_cancel₀ hdr, one_smul] at hmul
  rw [mul_comm] at hmul
  exact ⟨hr, hmul⟩

/-- Exact converse: knowing a nonzero discrete log `d • gen = H` breaks Pedersen binding for
arbitrary target messages `m₂`. -/
theorem pedersen_dlog_breaks_binding {H : Secp256k1.Subgroup} {d : ZMod Secp256k1.n}
    (hd : d ≠ 0) (hH : d • gen = H) (m₁ r₁ m₂ : ZMod Secp256k1.n) :
    pedersenCommit H m₁ r₁ = pedersenCommit H m₂ (r₁ + (m₁ - m₂) * d⁻¹) := by
  unfold pedersenCommit
  rw [← hH, add_smul, mul_smul, ← mul_smul d⁻¹ d, inv_mul_cancel₀ hd, one_smul, sub_smul]
  abel

/-! ### Homomorphic Properties (Confidential Transactions / Mimblewimble Foundation) -/

/-- **Homomorphic Addition (`pedersen_add`)**:
`C(m₁, r₁) + C(m₂, r₂) = C(m₁ + m₂, r₁ + r₂)` — the exact algebraic foundation of Confidential
Transactions and Mimblewimble balance proofs on `secp256k1`. -/
theorem pedersen_add (H : Secp256k1.Subgroup) (m₁ r₁ m₂ r₂ : ZMod Secp256k1.n) :
    pedersenCommit H m₁ r₁ + pedersenCommit H m₂ r₂ = pedersenCommit H (m₁ + m₂) (r₁ + r₂) := by
  unfold pedersenCommit
  rw [add_smul, add_smul]
  abel

theorem pedersen_zero (H : Secp256k1.Subgroup) :
    pedersenCommit H 0 0 = 0 := by
  simp [pedersenCommit]

theorem pedersen_neg (H : Secp256k1.Subgroup) (m r : ZMod Secp256k1.n) :
    -pedersenCommit H m r = pedersenCommit H (-m) (-r) := by
  unfold pedersenCommit
  rw [neg_smul, neg_smul]
  abel

theorem pedersen_smul (H : Secp256k1.Subgroup) (c m r : ZMod Secp256k1.n) :
    c • pedersenCommit H m r = pedersenCommit H (c * m) (c * r) := by
  unfold pedersenCommit
  rw [smul_add, mul_smul, mul_smul]

/-- Finite-sum homomorphism for multi-input / multi-output Confidential Transactions. -/
theorem pedersen_sum {ι : Type*} (H : Secp256k1.Subgroup) (s : Finset ι)
    (m r : ι → ZMod Secp256k1.n) :
    ∑ i ∈ s, pedersenCommit H (m i) (r i) = pedersenCommit H (∑ i ∈ s, m i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pedersen_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih, pedersen_add]

/-- **Confidential Transactions Balance Soundness (Mimblewimble Inflation Protection)**:
If input Pedersen commitments sum to output Pedersen commitments (`∑_i C(in_i, r_i) = ∑_j C(out_j, s_j)`)
yet total output value differs from total input value (`∑ in_i ≠ ∑ out_j`), then the transaction
immediately extracts the exact discrete logarithm of `H` base `G`! -/
theorem pedersen_ct_balance_extracts_dlog {ι₁ ι₂ : Type*} (H : Secp256k1.Subgroup)
    (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (vIn rIn : ι₁ → ZMod Secp256k1.n) (vOut rOut : ι₂ → ZMod Secp256k1.n)
    (hbal : ∑ i ∈ s₁, pedersenCommit H (vIn i) (rIn i) =
      ∑ j ∈ s₂, pedersenCommit H (vOut j) (rOut j))
    (hinf : ∑ i ∈ s₁, vIn i ≠ ∑ j ∈ s₂, vOut j) :
    (∑ i ∈ s₁, rIn i) ≠ (∑ j ∈ s₂, rOut j) ∧
      (((∑ i ∈ s₁, vIn i) - (∑ j ∈ s₂, vOut j)) *
        ((∑ j ∈ s₂, rOut j) - (∑ i ∈ s₁, rIn i))⁻¹) • gen = H := by
  rw [pedersen_sum, pedersen_sum] at hbal
  exact pedersen_binding_extracts_dlog H hbal hinf

/-! ### Okamoto / Pedersen Opening Sigma Protocol -/

/-- **Okamoto / Pedersen Opening Sigma Protocol on `Secp256k1.Subgroup`**:
Proves knowledge of an opening `(m, r)` such that `C = m • gen + r • H` without revealing `m` or `r`. -/
def pedersenOpeningSigma (H : Secp256k1.Subgroup) :
    SigmaProtocol Secp256k1.Subgroup (ZMod Secp256k1.n × ZMod Secp256k1.n)
      Secp256k1.Subgroup (ZMod Secp256k1.n) (ZMod Secp256k1.n × ZMod Secp256k1.n) where
  Rand := ZMod Secp256k1.n × ZMod Secp256k1.n
  R C w := pedersenCommit H w.1 w.2 = C
  commit _ _ u := pedersenCommit H u.1 u.2
  respond _ w u e := (u.1 + e * w.1, u.2 + e * w.2)
  verify C A e z := by
    classical
    exact decide (pedersenCommit H z.1 z.2 = A + e • C)

/-- Explicit `2`-special-soundness opening extractor for `pedersenOpeningSigma`. -/
def pedersenOpeningExtract :
    Secp256k1.Subgroup → Secp256k1.Subgroup → ZMod Secp256k1.n →
      (ZMod Secp256k1.n × ZMod Secp256k1.n) → ZMod Secp256k1.n →
      (ZMod Secp256k1.n × ZMod Secp256k1.n) → (ZMod Secp256k1.n × ZMod Secp256k1.n) :=
  fun _ _ e₁ z₁ e₂ z₂ => ((z₁.1 - z₂.1) * (e₁ - e₂)⁻¹, (z₁.2 - z₂.2) * (e₁ - e₂)⁻¹)

/-- Explicit zero-knowledge simulator for `pedersenOpeningSigma`. -/
def pedersenOpeningSim (H : Secp256k1.Subgroup) :
    Secp256k1.Subgroup → ZMod Secp256k1.n → (ZMod Secp256k1.n × ZMod Secp256k1.n) →
      Secp256k1.Subgroup × (ZMod Secp256k1.n × ZMod Secp256k1.n) :=
  fun C e z => (pedersenCommit H z.1 z.2 - e • C, z)

theorem pedersenOpeningSigma_complete (H : Secp256k1.Subgroup) :
    IsComplete (pedersenOpeningSigma H) := by
  rintro C ⟨m, r⟩ hC ⟨u₁, u₂⟩ e
  classical
  simp only [pedersenOpeningSigma, decide_eq_true_eq]
  rw [← pedersen_add, ← pedersen_smul, hC]

theorem pedersenOpeningSigma_specialSound (H : Secp256k1.Subgroup) :
    HasSpecialSoundness (pedersenOpeningSigma H) pedersenOpeningExtract := by
  classical
  rintro C A e₁ ⟨z₁₁, z₁₂⟩ e₂ ⟨z₂₁, z₂₂⟩ hne h1 h2
  simp only [pedersenOpeningSigma, decide_eq_true_eq] at h1 h2 ⊢
  have hsub : pedersenCommit H (z₁₁ - z₂₁) (z₁₂ - z₂₂) = (e₁ - e₂) • C := by
    have hneg : pedersenCommit H (z₁₁ - z₂₁) (z₁₂ - z₂₂) =
        pedersenCommit H z₁₁ z₁₂ - pedersenCommit H z₂₁ z₂₂ := by
      unfold pedersenCommit
      rw [sub_smul, sub_smul]
      abel
    rw [hneg, h1, h2, sub_smul]
    abel
  have hde : e₁ - e₂ ≠ 0 := sub_ne_zero.mpr hne
  have hmul := congrArg (fun X : Secp256k1.Subgroup => (e₁ - e₂)⁻¹ • X) hsub
  rw [pedersen_smul, smul_smul, inv_mul_cancel₀ hde, one_smul] at hmul
  simpa only [pedersenOpeningExtract, mul_comm] using hmul

theorem pedersenOpeningSigma_perfectHVZK (H : Secp256k1.Subgroup) :
    IsPerfectHVZK (pedersenOpeningSigma H) (pedersenOpeningSim H) := by
  refine isPerfectHVZK_of_equiv (pedersenOpeningSigma H) (pedersenOpeningSim H) ?_ ?_
  · rintro C e ⟨z₁, z₂⟩
    classical
    simp only [pedersenOpeningSigma, pedersenOpeningSim, decide_eq_true_eq, sub_add_cancel]
  · rintro C ⟨m, r⟩ hC e
    refine ⟨((Equiv.addRight (e * m)).prodCongr (Equiv.addRight (e * r)) :
      (ZMod Secp256k1.n × ZMod Secp256k1.n) ≃ (ZMod Secp256k1.n × ZMod Secp256k1.n)),
      fun (u : ZMod Secp256k1.n × ZMod Secp256k1.n) => ?_⟩
    change (pedersenCommit H (u.1 + e * m) (u.2 + e * r) - e • C, (u.1 + e * m, u.2 + e * r)) =
      (pedersenCommit H u.1 u.2, (u.1 + e * m, u.2 + e * r))
    congr 1
    rw [← pedersen_add, ← pedersen_smul, hC, add_sub_cancel_right]

/-- **Okamoto Witness Indistinguishability (`TV = 0`)**:
If a commitment `C` has two distinct openings `(m₁, r₁)` and `(m₂, r₂)`, the Pedersen opening
Sigma protocol reveals ZERO information about which opening the prover used (`TV = 0`). -/
theorem pedersenOpeningSigma_witness_indistinguishable (H : Secp256k1.Subgroup)
    {C : Secp256k1.Subgroup} {w₁ w₂ : ZMod Secp256k1.n × ZMod Secp256k1.n}
    (hw₁ : pedersenCommit H w₁.1 w₁.2 = C) (hw₂ : pedersenCommit H w₂.1 w₂.2 = C)
    (e : ZMod Secp256k1.n) :
    tvDist
      ((pedersenOpeningSigma H).realTranscriptDist C w₁ e)
      ((pedersenOpeningSigma H).realTranscriptDist C w₂ e) = 0 := by
  have hzk := pedersenOpeningSigma_perfectHVZK H
  have h1 := (tvDist_eq_zero_iff _ _).mp (hzk.2 C w₁ hw₁ e)
  have h2 := (tvDist_eq_zero_iff _ _).mp (hzk.2 C w₂ hw₂ e)
  rw [tvDist_eq_zero_iff, h1, h2]

/-- **Pedersen Opening Sigma Protocol Soundness Error `< 2⁻²⁵⁵` & Knowledge Extraction**:
For every generator `H`, commitment `C`, and cheating prover `(A, resp)`, EITHER its acceptance
probability is `≤ 1 / Secp256k1.n < 2⁻²⁵⁵`, OR `pedersenOpeningExtract` extracts a valid opening
`(m, r)` with `pedersenCommit H m r = C` (with exact rewinding extraction probability
`ε · (ε - 1 / n)`). -/
theorem pedersenOpeningSigma_cheating_prob_lt_2pow_neg255 (H : Secp256k1.Subgroup)
    (C A : Secp256k1.Subgroup)
    (resp : ZMod Secp256k1.n → ZMod Secp256k1.n × ZMod Secp256k1.n) :
    ((cheatingSuccessProb (pedersenOpeningSigma H) C A resp ≤ 1 / (Secp256k1.n : ℝ) ∧
        cheatingSuccessProb (pedersenOpeningSigma H) C A resp < (2 : ℝ) ^ (-(255 : ℝ))) ∨
      ∃ e₁ e₂ : ZMod Secp256k1.n,
        e₁ ≠ e₂ ∧
        (pedersenOpeningSigma H).verify C A e₁ (resp e₁) = true ∧
        (pedersenOpeningSigma H).verify C A e₂ (resp e₂) = true ∧
        pedersenCommit H
          (pedersenOpeningExtract C A e₁ (resp e₁) e₂ (resp e₂)).1
          (pedersenOpeningExtract C A e₁ (resp e₁) e₂ (resp e₂)).2 = C) ∧
    rewindingExtractProb (pedersenOpeningSigma H) pedersenOpeningExtract C A resp =
      cheatingSuccessProb (pedersenOpeningSigma H) C A resp *
        (cheatingSuccessProb (pedersenOpeningSigma H) C A resp - 1 / (Secp256k1.n : ℝ)) := by
  have hcard : (Fintype.card (ZMod Secp256k1.n) : ℝ) = (Secp256k1.n : ℝ) := by
    simp [ZMod.card]
  have hs := pedersenOpeningSigma_specialSound H
  refine ⟨?_, ?_⟩
  · rcases sigma_knowledge_soundness_dichotomy hs C A resp with hle | hex
    · rw [hcard] at hle
      exact Or.inl ⟨hle, lt_of_le_of_lt hle inv_secp256k1_n_lt_2pow_neg255⟩
    · exact Or.inr hex
  · have hrew := sigma_rewinding_extraction_prob hs C A resp
    rwa [hcard] at hrew

end RhoFloor.ZeroKnowledgeSigmaFloor
