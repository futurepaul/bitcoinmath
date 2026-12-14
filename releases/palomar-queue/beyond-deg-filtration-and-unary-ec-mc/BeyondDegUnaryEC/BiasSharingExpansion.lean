module

public import BeyondDegUnaryEC.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic

/-!
# Helper-Terminal Decomposition, Backward Expansion, & Single-Expression Classification

Embedded pure-Mathlib4 non-quadratic bias-sharing engine (Part 1, strictly `< 6,000` lines):
helper-terminal extraction, modified backward expansion, and single-expression classification.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 65536

namespace BeyondDegUnaryEC.BiasSharing

open BeyondDegUnaryEC

open scoped BigOperators Matrix Polynomial
open Polynomial Finset

/-- Subspace spanned by `V` and the first `k` gates of `p`. -/
def prefixSpan {X : Type*} (V : Submodule (ZMod 2) (X → ZMod 2)) {G : ℕ}
    (p : Fin G → (X → ZMod 2)) (k : ℕ) : Submodule (ZMod 2) (X → ZMod 2) :=
  V ⊔ Submodule.span (ZMod 2) {f | ∃ j : Fin G, j.1 < k ∧ p j = f}

/-- A straight-line `G`-gate product program above an arbitrary `𝔽₂`-subspace `V` of signals on `X`. -/
def IsProductProgram {X : Type*} (V : Submodule (ZMod 2) (X → ZMod 2)) {G : ℕ}
    (p : Fin G → (X → ZMod 2)) : Prop :=
  ∀ t : Fin G, ∃ L R : X → ZMod 2,
    L ∈ prefixSpan V p t.1 ∧ R ∈ prefixSpan V p t.1 ∧ p t = L * R


/-- Uniform Walsh bias cap `|∑_x (-1)^{w(x)}| ≤ |X| · 2^{-m}` for every word `w ∈ S \ V`. -/
def HasBiasBound {X : Type*} [Fintype X]
    (V S : Submodule (ZMod 2) (X → ZMod 2)) (m : ℕ) : Prop :=
  ∀ w : X → ZMod 2, w ∈ S → w ∉ V →
    |∑ x : X, chi (w x)| ≤ (Fintype.card X : ℚ) * ((2 : ℚ) ^ m)⁻¹


/-! ## Section 1 Helpers: `𝔽₂` Arithmetic & `MCAffine` Linearization -/

section Z2Helpers

lemma z2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

@[simp] lemma z2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases z2_eq_zero_or_one a with rfl | rfl <;> decide

lemma z2_two_eq_zero : (2 : ZMod 2) = 0 := rfl

lemma z2_four_eq_zero : (4 : ZMod 2) = 0 := rfl

lemma z2_eq_iff_add_eq_zero (a b : ZMod 2) : a = b ↔ a + b = 0 := by
  rcases z2_eq_zero_or_one a with rfl | rfl <;> rcases z2_eq_zero_or_one b with rfl | rfl <;> decide

@[simp] lemma z2_neg_eq (a : ZMod 2) : -a = a := by
  rcases z2_eq_zero_or_one a with rfl | rfl <;> decide

@[simp] lemma z2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  rw [sub_eq_add_neg, z2_neg_eq]

lemma boolToZ2_injective : Function.Injective boolToZ2 := by
  intro a b h; cases a <;> cases b <;> simp_all [boolToZ2]

@[simp] lemma boolToZ2_z2ToBool (a : ZMod 2) : boolToZ2 (z2ToBool a) = a := by
  rcases z2_eq_zero_or_one a with rfl | rfl <;> decide

@[simp] lemma z2ToBool_boolToZ2 (b : Bool) : z2ToBool (boolToZ2 b) = b := by
  cases b <;> decide

lemma boolToZ2_xor (a b : Bool) : boolToZ2 (xor a b) = boolToZ2 a + boolToZ2 b := by
  cases a <;> cases b <;> decide

lemma boolToZ2_and (a b : Bool) : boolToZ2 (a && b) = boolToZ2 a * boolToZ2 b := by
  cases a <;> cases b <;> decide

lemma boolToZ2_not (b : Bool) : boolToZ2 (!b) = 1 + boolToZ2 b := by
  cases b <;> decide

lemma foldl_xor_boolToZ2 {α : Type*} (l : List α) (f : α → Bool) (init : Bool) :
    boolToZ2 (l.foldl (fun acc i => xor acc (f i)) init) =
      boolToZ2 init + (l.map (fun i => boolToZ2 (f i))).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, boolToZ2_xor, add_assoc]

lemma mcAffine_eval_z2 {k : ℕ} (L : MCAffine k) (v : Fin k → Bool) :
    boolToZ2 (L.eval v) =
      boolToZ2 L.const + ∑ i : Fin k, boolToZ2 (L.mask i) * boolToZ2 (v i) := by
  unfold MCAffine.eval
  rw [foldl_xor_boolToZ2, ← Fin.sum_univ_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ => boolToZ2_and _ _

end Z2Helpers

/-! ## Section 2: Helper-Terminal Straight-Line Decomposition Over an Arbitrary Prefix Space `V` -/

section Section2HelperTerminal

variable {X : Type*}

lemma linComb_apply {h : ℕ} (c : Fin h → ZMod 2) (g : Fin h → (X → ZMod 2)) (x : X) :
    linComb c g x = ∑ j : Fin h, c j * g j x := by
  unfold linComb
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

lemma linComb_add {h : ℕ} (c₁ c₂ : Fin h → ZMod 2) (g : Fin h → (X → ZMod 2)) :
    linComb (c₁ + c₂) g = linComb c₁ g + linComb c₂ g := by
  unfold linComb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by simp [add_smul]

lemma linComb_zero {h : ℕ} (g : Fin h → (X → ZMod 2)) :
    linComb (0 : Fin h → ZMod 2) g = 0 := by
  unfold linComb; simp

lemma mem_span_range_iff_linComb {h : ℕ} {g : Fin h → (X → ZMod 2)} {f : X → ZMod 2} :
    f ∈ Submodule.span (ZMod 2) (Set.range g) ↔ ∃ c : Fin h → ZMod 2, f = linComb c g := by
  constructor
  · intro hf
    rw [Submodule.mem_span_range_iff_exists_fun] at hf
    rcases hf with ⟨c, hc⟩
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun]
    exact ⟨c, rfl⟩

/-- Canonical extracted data for the first two targets `q₁, q₂` and the `h` helpers preceding `q₂`,
of which the first `a ≤ h` precede `q₁`. -/
structure TwoTargetData (V S : Submodule (ZMod 2) (X → ZMod 2)) where
  h : ℕ
  a : ℕ
  ha_le : a ≤ h
  q₁ : X → ZMod 2
  q₂ : X → ZMod 2
  hq₁_mem : q₁ ∈ S
  hq₂_mem : q₂ ∈ S
  hq₁_notV : q₁ ∉ V
  hq₂_notVq₁ : q₂ ∉ V ⊔ Submodule.span (ZMod 2) {q₁}
  g : Fin h → (X → ZMod 2)
  u : Fin h → (Fin h → ZMod 2)
  v : Fin h → (Fin h → ZMod 2)
  hu_tri : ∀ j k : Fin h, j.1 ≤ k.1 → u j k = 0
  hv_tri : ∀ j k : Fin h, j.1 ≤ k.1 → v j k = 0
  α : Fin h → (X → ZMod 2)
  β : Fin h → (X → ZMod 2)
  hα_pre : ∀ j : Fin h, j.1 < a → α j ∈ V
  hβ_pre : ∀ j : Fin h, j.1 < a → β j ∈ V
  hα_all : ∀ j : Fin h, α j ∈ V ⊔ Submodule.span (ZMod 2) {q₁}
  hβ_all : ∀ j : Fin h, β j ∈ V ⊔ Submodule.span (ZMod 2) {q₁}
  hg_eq : ∀ j : Fin h, g j = (α j + linComb (u j) g) * (β j + linComb (v j) g)
  c₁ : Fin h → ZMod 2
  uT₁ : Fin h → ZMod 2
  vT₁ : Fin h → ZMod 2
  hc₁_supp : ∀ k : Fin h, a ≤ k.1 → c₁ k = 0
  huT₁_supp : ∀ k : Fin h, a ≤ k.1 → uT₁ k = 0
  hvT₁_supp : ∀ k : Fin h, a ≤ k.1 → vT₁ k = 0
  γ₁ : X → ZMod 2
  αT₁ : X → ZMod 2
  βT₁ : X → ZMod 2
  hγ₁ : γ₁ ∈ V
  hαT₁ : αT₁ ∈ V
  hβT₁ : βT₁ ∈ V
  hq₁_eq : q₁ = γ₁ + linComb c₁ g + (αT₁ + linComb uT₁ g) * (βT₁ + linComb vT₁ g)
  c₂ : Fin h → ZMod 2
  uT₂ : Fin h → ZMod 2
  vT₂ : Fin h → ZMod 2
  γ₂ : X → ZMod 2
  αT₂ : X → ZMod 2
  βT₂ : X → ZMod 2
  hγ₂ : γ₂ ∈ V ⊔ Submodule.span (ZMod 2) {q₁}
  hαT₂ : αT₂ ∈ V ⊔ Submodule.span (ZMod 2) {q₁}
  hβT₂ : βT₂ ∈ V ⊔ Submodule.span (ZMod 2) {q₁}
  hq₂_eq : q₂ = γ₂ + linComb c₂ g + (αT₂ + linComb uT₂ g) * (βT₂ + linComb vT₂ g)

/-- Extend a mask `Fin h → ZMod 2` by appending a zero coordinate to `Fin (h + 1) → ZMod 2`. -/
def maskSnocZero {h : ℕ} (c : Fin h → ZMod 2) : Fin (h + 1) → ZMod 2 :=
  Fin.snoc (α := fun _ => ZMod 2) c 0

lemma linComb_snocZero {h : ℕ} (c : Fin h → ZMod 2) (g : Fin h → (X → ZMod 2)) (f : X → ZMod 2) :
    linComb (maskSnocZero c) (Fin.snoc (α := fun _ => X → ZMod 2) g f) = linComb c g := by
  unfold linComb maskSnocZero
  rw [Fin.sum_univ_castSucc]
  simp

/-- Helper-only prefix state before the first target (`t = 0`). -/
private structure PreT1State (V : Submodule (ZMod 2) (X → ZMod 2)) (h : ℕ) (g : Fin h → (X → ZMod 2)) where
  u : Fin h → (Fin h → ZMod 2)
  v : Fin h → (Fin h → ZMod 2)
  hu_tri : ∀ j k : Fin h, j.1 ≤ k.1 → u j k = 0
  hv_tri : ∀ j k : Fin h, j.1 ≤ k.1 → v j k = 0
  α : Fin h → (X → ZMod 2)
  β : Fin h → (X → ZMod 2)
  hα : ∀ j : Fin h, α j ∈ V
  hβ : ∀ j : Fin h, β j ∈ V
  hg_eq : ∀ j : Fin h, g j = (α j + linComb (u j) g) * (β j + linComb (v j) g)

/-- Intermediate state after the first target (`t = 1`) and before the second target. -/
private structure BetweenT1T2State (V S : Submodule (ZMod 2) (X → ZMod 2))
    (h : ℕ) (g : Fin h → (X → ZMod 2)) (q₁ : X → ZMod 2) where
  a : ℕ
  ha_le : a ≤ h
  hq₁_mem : q₁ ∈ S
  hq₁_notV : q₁ ∉ V
  u : Fin h → (Fin h → ZMod 2)
  v : Fin h → (Fin h → ZMod 2)
  hu_tri : ∀ j k : Fin h, j.1 ≤ k.1 → u j k = 0
  hv_tri : ∀ j k : Fin h, j.1 ≤ k.1 → v j k = 0
  α : Fin h → (X → ZMod 2)
  β : Fin h → (X → ZMod 2)
  hα_pre : ∀ j : Fin h, j.1 < a → α j ∈ V
  hβ_pre : ∀ j : Fin h, j.1 < a → β j ∈ V
  hα_all : ∀ j : Fin h, α j ∈ V ⊔ Submodule.span (ZMod 2) {q₁}
  hβ_all : ∀ j : Fin h, β j ∈ V ⊔ Submodule.span (ZMod 2) {q₁}
  hg_eq : ∀ j : Fin h, g j = (α j + linComb (u j) g) * (β j + linComb (v j) g)
  c₁ : Fin h → ZMod 2
  uT₁ : Fin h → ZMod 2
  vT₁ : Fin h → ZMod 2
  hc₁_supp : ∀ k : Fin h, a ≤ k.1 → c₁ k = 0
  huT₁_supp : ∀ k : Fin h, a ≤ k.1 → uT₁ k = 0
  hvT₁_supp : ∀ k : Fin h, a ≤ k.1 → vT₁ k = 0
  γ₁ : X → ZMod 2
  αT₁ : X → ZMod 2
  βT₁ : X → ZMod 2
  hγ₁ : γ₁ ∈ V
  hαT₁ : αT₁ ∈ V
  hβT₁ : βT₁ ∈ V
  hq₁_eq : q₁ = γ₁ + linComb c₁ g + (αT₁ + linComb uT₁ g) * (βT₁ + linComb vT₁ g)

private inductive PhaseData (V S : Submodule (ZMod 2) (X → ZMod 2))
    (h t : ℕ) (g : Fin h → (X → ZMod 2)) (q : Fin t → (X → ZMod 2)) where
  | phase0 (ht : t = 0) (st : PreT1State V h g) : PhaseData V S h t g q
  | phase1 (ht : t = 1) (st : BetweenT1T2State V S h g (q ⟨0, by omega⟩)) :
      PhaseData V S h t g q
  | phase2 (ht : 2 ≤ t) (td : TwoTargetData V S) (hh : td.h ≤ h) :
      PhaseData V S h t g q

private structure ScanInv (V S : Submodule (ZMod 2) (X → ZMod 2))
    {G : ℕ} (p : Fin G → (X → ZMod 2)) (k : ℕ) where
  h : ℕ
  t : ℕ
  ht_le : h + t ≤ k
  g : Fin h → (X → ZMod 2)
  q : Fin t → (X → ZMod 2)
  hqS : ∀ i : Fin t, q i ∈ S
  hg_disj : Submodule.span (ZMod 2) (Set.range g) ⊓ S = ⊥
  hSpan : prefixSpan V p k =
      V ⊔ Submodule.span (ZMod 2) (Set.range q) ⊔ Submodule.span (ZMod 2) (Set.range g)
  phase : PhaseData V S h t g q

private lemma span_snoc_eq {n : ℕ} (f : Fin n → (X → ZMod 2)) (x : X → ZMod 2) :
    Submodule.span (ZMod 2) (Set.range (Fin.snoc (α := fun _ => X → ZMod 2) f x)) =
      Submodule.span (ZMod 2) (Set.range f) ⊔ Submodule.span (ZMod 2) {x} := by
  have hset : Set.range (Fin.snoc (α := fun _ => X → ZMod 2) f x) = Set.range f ∪ {x} := by
    ext y; constructor
    · rintro ⟨i, rfl⟩
      refine Fin.lastCases ?_ ?_ i
      · right; simp
      · intro j; left; exact ⟨j, by simp⟩
    · rintro (⟨j, rfl⟩ | rfl)
      · exact ⟨j.castSucc, by simp⟩
      · exact ⟨Fin.last n, by simp⟩
  rw [hset, Submodule.span_union]

private lemma prefixSpan_succ (V : Submodule (ZMod 2) (X → ZMod 2))
    {G : ℕ} (p : Fin G → (X → ZMod 2)) {k : ℕ} (hk : k < G) :
    prefixSpan V p (k + 1) = prefixSpan V p k ⊔ Submodule.span (ZMod 2) {p ⟨k, hk⟩} := by
  unfold prefixSpan
  have hset : {f | ∃ j : Fin G, j.1 < k + 1 ∧ p j = f} =
      {f | ∃ j : Fin G, j.1 < k ∧ p j = f} ∪ {p ⟨k, hk⟩} := by
    ext f; constructor
    · rintro ⟨j, hj, rfl⟩
      by_cases hjk : j.1 < k
      · left; exact ⟨j, hjk, rfl⟩
      · right
        have hjeq : j = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
        simp [hjeq]
    · rintro (⟨j, hj, rfl⟩ | rfl)
      · exact ⟨j, by omega, rfl⟩
      · exact ⟨⟨k, hk⟩, by dsimp; omega, rfl⟩
  rw [hset, Submodule.span_union, sup_assoc]

private lemma span_disj_snoc {W S : Submodule (ZMod 2) (X → ZMod 2)} {x : X → ZMod 2}
    (hdisj : W ⊓ S = ⊥) (hx : x ∉ S ⊔ W) :
    (W ⊔ Submodule.span (ZMod 2) {x}) ⊓ S = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  rcases hy with ⟨hyW, hyS⟩
  have hyW' : y ∈ W ⊔ Submodule.span (ZMod 2) {x} := hyW
  rw [Submodule.mem_sup] at hyW'
  rcases hyW' with ⟨w, hw, z, hz, rfl⟩
  rw [Submodule.mem_span_singleton] at hz
  rcases hz with ⟨c, rfl⟩
  rcases z2_eq_zero_or_one c with rfl | rfl
  · simp only [zero_smul, add_zero] at hyS ⊢
    have : w ∈ W ⊓ S := ⟨hw, hyS⟩
    rw [hdisj] at this; exact this
  · exfalso; apply hx
    simp only [one_smul] at hyS
    have hxeq : x = (w + x) + w := by
      funext a; simp only [Pi.add_apply]; rw [add_comm (w a) (x a), add_assoc, z2_add_self, add_zero]
    rw [hxeq]
    exact Submodule.add_mem_sup hyS hw

lemma mem_sup_span_range_decomp {W : Submodule (ZMod 2) (X → ZMod 2)}
    {h : ℕ} {g : Fin h → (X → ZMod 2)} {f : X → ZMod 2}
    (hf : f ∈ W ⊔ Submodule.span (ZMod 2) (Set.range g)) :
    ∃ w : X → ZMod 2, w ∈ W ∧ ∃ c : Fin h → ZMod 2, f = w + linComb c g := by
  rw [Submodule.mem_sup] at hf
  rcases hf with ⟨w, hw, z, hz, rfl⟩
  rw [mem_span_range_iff_linComb] at hz
  rcases hz with ⟨c, rfl⟩
  exact ⟨w, hw, c, rfl⟩

private def preT1_snoc {V : Submodule (ZMod 2) (X → ZMod 2)} {h : ℕ} {g : Fin h → (X → ZMod 2)}
    (st : PreT1State V h g) {f α_new β_new : X → ZMod 2} {u_new v_new : Fin h → ZMod 2}
    (hαn : α_new ∈ V) (hβn : β_new ∈ V)
    (hf : f = (α_new + linComb u_new g) * (β_new + linComb v_new g)) :
    PreT1State V (h + 1) (Fin.snoc (α := fun _ => X → ZMod 2) g f) :=
  { u := Fin.snoc (α := fun _ => Fin (h + 1) → ZMod 2)
      (fun j => maskSnocZero (st.u j)) (maskSnocZero u_new)
    v := Fin.snoc (α := fun _ => Fin (h + 1) → ZMod 2)
      (fun j => maskSnocZero (st.v j)) (maskSnocZero v_new)
    hu_tri := fun j =>
      Fin.lastCases
        (fun k hjk =>
          Fin.lastCases (by simp [maskSnocZero])
            (fun k' hjk' => by simp only [Fin.val_last, Fin.val_castSucc] at hjk'; omega) k hjk)
        (fun j' k hjk =>
          Fin.lastCases (by simp [maskSnocZero])
            (fun k' hjk' => by
              simp only [Fin.snoc_castSucc, maskSnocZero]
              exact st.hu_tri j' k' (by simpa using hjk')) k hjk) j
    hv_tri := fun j =>
      Fin.lastCases
        (fun k hjk =>
          Fin.lastCases (by simp [maskSnocZero])
            (fun k' hjk' => by simp only [Fin.val_last, Fin.val_castSucc] at hjk'; omega) k hjk)
        (fun j' k hjk =>
          Fin.lastCases (by simp [maskSnocZero])
            (fun k' hjk' => by
              simp only [Fin.snoc_castSucc, maskSnocZero]
              exact st.hv_tri j' k' (by simpa using hjk')) k hjk) j
    α := Fin.snoc (α := fun _ => X → ZMod 2) st.α α_new
    β := Fin.snoc (α := fun _ => X → ZMod 2) st.β β_new
    hα := fun j => Fin.lastCases (by simpa using hαn) (fun j' => by simpa using st.hα j') j
    hβ := fun j => Fin.lastCases (by simpa using hβn) (fun j' => by simpa using st.hβ j') j
    hg_eq := fun j => by
      refine Fin.lastCases ?_ ?_ j
      · simp only [Fin.snoc_last, linComb_snocZero]; exact hf
      · intro j'
        simp only [Fin.snoc_castSucc, linComb_snocZero]; exact st.hg_eq j' }

private def between_snoc {V S : Submodule (ZMod 2) (X → ZMod 2)}
    {h : ℕ} {g : Fin h → (X → ZMod 2)} {q₁ : X → ZMod 2}
    (st : BetweenT1T2State V S h g q₁) {f α_new β_new : X → ZMod 2} {u_new v_new : Fin h → ZMod 2}
    (hαn : α_new ∈ V ⊔ Submodule.span (ZMod 2) {q₁})
    (hβn : β_new ∈ V ⊔ Submodule.span (ZMod 2) {q₁})
    (hf : f = (α_new + linComb u_new g) * (β_new + linComb v_new g)) :
    BetweenT1T2State V S (h + 1) (Fin.snoc (α := fun _ => X → ZMod 2) g f) q₁ :=
  { a := st.a
    ha_le := Nat.le_succ_of_le st.ha_le
    hq₁_mem := st.hq₁_mem
    hq₁_notV := st.hq₁_notV
    u := Fin.snoc (α := fun _ => Fin (h + 1) → ZMod 2)
      (fun j => maskSnocZero (st.u j)) (maskSnocZero u_new)
    v := Fin.snoc (α := fun _ => Fin (h + 1) → ZMod 2)
      (fun j => maskSnocZero (st.v j)) (maskSnocZero v_new)
    hu_tri := fun j =>
      Fin.lastCases
        (fun k hjk =>
          Fin.lastCases (by simp [maskSnocZero])
            (fun k' hjk' => by simp only [Fin.val_last, Fin.val_castSucc] at hjk'; omega) k hjk)
        (fun j' k hjk =>
          Fin.lastCases (by simp [maskSnocZero])
            (fun k' hjk' => by
              simp only [Fin.snoc_castSucc, maskSnocZero]
              exact st.hu_tri j' k' (by simpa using hjk')) k hjk) j
    hv_tri := fun j =>
      Fin.lastCases
        (fun k hjk =>
          Fin.lastCases (by simp [maskSnocZero])
            (fun k' hjk' => by simp only [Fin.val_last, Fin.val_castSucc] at hjk'; omega) k hjk)
        (fun j' k hjk =>
          Fin.lastCases (by simp [maskSnocZero])
            (fun k' hjk' => by
              simp only [Fin.snoc_castSucc, maskSnocZero]
              exact st.hv_tri j' k' (by simpa using hjk')) k hjk) j
    α := Fin.snoc (α := fun _ => X → ZMod 2) st.α α_new
    β := Fin.snoc (α := fun _ => X → ZMod 2) st.β β_new
    hα_pre := fun j =>
      Fin.lastCases
        (fun hj => by simp only [Fin.val_last] at hj; have := st.ha_le; omega)
        (fun j' hj => by simp only [Fin.snoc_castSucc]; exact st.hα_pre j' (by simpa using hj)) j
    hβ_pre := fun j =>
      Fin.lastCases
        (fun hj => by simp only [Fin.val_last] at hj; have := st.ha_le; omega)
        (fun j' hj => by simp only [Fin.snoc_castSucc]; exact st.hβ_pre j' (by simpa using hj)) j
    hα_all := fun j => Fin.lastCases (by simpa using hαn) (fun j' => by simpa using st.hα_all j') j
    hβ_all := fun j => Fin.lastCases (by simpa using hβn) (fun j' => by simpa using st.hβ_all j') j
    hg_eq := fun j => by
      refine Fin.lastCases ?_ ?_ j
      · simp only [Fin.snoc_last, linComb_snocZero]; exact hf
      · intro j'
        simp only [Fin.snoc_castSucc, linComb_snocZero]; exact st.hg_eq j'
    c₁ := maskSnocZero st.c₁
    uT₁ := maskSnocZero st.uT₁
    vT₁ := maskSnocZero st.vT₁
    hc₁_supp := fun k => Fin.lastCases (fun _ => by simp [maskSnocZero])
      (fun k' hk' => by simp only [maskSnocZero, Fin.snoc_castSucc]; exact st.hc₁_supp k' (by simpa using hk')) k
    huT₁_supp := fun k => Fin.lastCases (fun _ => by simp [maskSnocZero])
      (fun k' hk' => by simp only [maskSnocZero, Fin.snoc_castSucc]; exact st.huT₁_supp k' (by simpa using hk')) k
    hvT₁_supp := fun k => Fin.lastCases (fun _ => by simp [maskSnocZero])
      (fun k' hk' => by simp only [maskSnocZero, Fin.snoc_castSucc]; exact st.hvT₁_supp k' (by simpa using hk')) k
    γ₁ := st.γ₁
    αT₁ := st.αT₁
    βT₁ := st.βT₁
    hγ₁ := st.hγ₁
    hαT₁ := st.hαT₁
    hβT₁ := st.hβT₁
    hq₁_eq := by simp only [linComb_snocZero]; exact st.hq₁_eq }

private lemma scan_step {V S : Submodule (ZMod 2) (X → ZMod 2)}
    {G : ℕ} {p : Fin G → (X → ZMod 2)} (hp : IsProductProgram V p)
    {k : ℕ} (hk : k < G) (inv : ScanInv V S p k) :
    Nonempty (ScanInv V S p (k + 1)) := by
  have hpk := hp ⟨k, hk⟩
  rcases hpk with ⟨L, R, hL, hR, hLR⟩
  by_cases hmem : p ⟨k, hk⟩ ∈ prefixSpan V p k
  · -- Case 1: redundant gate, discard it
    refine ⟨{
      h := inv.h, t := inv.t, ht_le := Nat.le_succ_of_le inv.ht_le
      g := inv.g, q := inv.q, hqS := inv.hqS, hg_disj := inv.hg_disj
      hSpan := by
        rw [prefixSpan_succ V p hk, ← inv.hSpan]
        exact sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
      phase := inv.phase }⟩
  · by_cases hhelp : p ⟨k, hk⟩ ∉ S ⊔ Submodule.span (ZMod 2) (Set.range inv.g)
    · -- Case 2: new helper gate!
      let g' := Fin.snoc (α := fun _ => X → ZMod 2) inv.g (p ⟨k, hk⟩)
      have hdisj' : Submodule.span (ZMod 2) (Set.range g') ⊓ S = ⊥ := by
        rw [span_snoc_eq]; exact span_disj_snoc inv.hg_disj hhelp
      have hSpan' : prefixSpan V p (k + 1) =
          V ⊔ Submodule.span (ZMod 2) (Set.range inv.q) ⊔ Submodule.span (ZMod 2) (Set.range g') := by
        rw [prefixSpan_succ V p hk, inv.hSpan, span_snoc_eq, sup_assoc]
      cases hph : inv.phase with
      | phase0 ht st =>
          have hqbot : Submodule.span (ZMod 2) (Set.range inv.q) = ⊥ := by
            have hre : Set.range inv.q = ∅ := by
              ext y; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
              intro i; have := i.2; omega
            rw [hre, Submodule.span_empty]
          have hpre : prefixSpan V p k = V ⊔ Submodule.span (ZMod 2) (Set.range inv.g) := by
            rw [inv.hSpan, hqbot, sup_bot_eq]
          rw [hpre] at hL hR
          rcases mem_sup_span_range_decomp hL with ⟨αn, hαn, un, rfl⟩
          rcases mem_sup_span_range_decomp hR with ⟨βn, hβn, vn, rfl⟩
          refine ⟨{
            h := inv.h + 1, t := inv.t, ht_le := by have := inv.ht_le; omega
            g := g', q := inv.q, hqS := inv.hqS, hg_disj := hdisj', hSpan := hSpan'
            phase := .phase0 ht (preT1_snoc st hαn hβn hLR) }⟩
      | phase1 ht st =>
          have hqset : Set.range inv.q = {inv.q ⟨0, by omega⟩} := by
            ext y; constructor
            · rintro ⟨i, rfl⟩
              have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
              simp [hi]
            · rintro rfl; exact ⟨⟨0, by omega⟩, rfl⟩
          have hpre : prefixSpan V p k =
              (V ⊔ Submodule.span (ZMod 2) {inv.q ⟨0, by omega⟩}) ⊔
                Submodule.span (ZMod 2) (Set.range inv.g) := by
            rw [inv.hSpan, hqset]
          rw [hpre] at hL hR
          rcases mem_sup_span_range_decomp hL with ⟨αn, hαn, un, rfl⟩
          rcases mem_sup_span_range_decomp hR with ⟨βn, hβn, vn, rfl⟩
          refine ⟨{
            h := inv.h + 1, t := inv.t, ht_le := by have := inv.ht_le; omega
            g := g', q := inv.q, hqS := inv.hqS, hg_disj := hdisj', hSpan := hSpan'
            phase := .phase1 ht (between_snoc st hαn hβn hLR) }⟩
      | phase2 ht td hh =>
          refine ⟨{
            h := inv.h + 1, t := inv.t, ht_le := by have := inv.ht_le; omega
            g := g', q := inv.q, hqS := inv.hqS, hg_disj := hdisj', hSpan := hSpan'
            phase := .phase2 ht td (Nat.le_succ_of_le hh) }⟩
    · -- Case 3: new terminal gate!
      push Not at hhelp
      rcases mem_sup_span_range_decomp hhelp with ⟨qn, hqnS, cn, hpk_eq⟩
      have hqn_eq : qn = linComb cn inv.g + p ⟨k, hk⟩ := by
        funext x; rw [hpk_eq]; simp only [Pi.add_apply]
        rw [add_comm (qn x) (linComb cn inv.g x), ← add_assoc, z2_add_self, zero_add]
      have hqn_not : qn ∉ V ⊔ Submodule.span (ZMod 2) (Set.range inv.q) := by
        intro hbad
        apply hmem
        rw [inv.hSpan, hpk_eq]
        exact Submodule.add_mem_sup hbad (mem_span_range_iff_linComb.mpr ⟨cn, rfl⟩)
      let q' := Fin.snoc (α := fun _ => X → ZMod 2) inv.q qn
      have hqS' : ∀ i : Fin (inv.t + 1), q' i ∈ S := fun i =>
        Fin.lastCases (by simpa [q'] using hqnS) (fun j => by simpa [q'] using inv.hqS j) i
      have hSpan' : prefixSpan V p (k + 1) =
          V ⊔ Submodule.span (ZMod 2) (Set.range q') ⊔ Submodule.span (ZMod 2) (Set.range inv.g) := by
        rw [prefixSpan_succ V p hk, inv.hSpan, span_snoc_eq]
        apply le_antisymm
        · refine sup_le (sup_le (sup_le (le_sup_of_le_left le_sup_left)
            (le_sup_of_le_left (le_sup_of_le_right le_sup_left))) le_sup_right) ?_
          rw [Submodule.span_le, Set.singleton_subset_iff, hpk_eq]
          refine Submodule.add_mem_sup ?_ (mem_span_range_iff_linComb.mpr ⟨cn, rfl⟩)
          exact Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.subset_span rfl))
        · refine sup_le (sup_le (le_sup_of_le_left (le_sup_of_le_left le_sup_left))
            (sup_le (le_sup_of_le_left (le_sup_of_le_left le_sup_right)) ?_))
            (le_sup_of_le_left le_sup_right)
          rw [Submodule.span_le, Set.singleton_subset_iff, hqn_eq]
          exact Submodule.add_mem_sup
            (Submodule.mem_sup_right (mem_span_range_iff_linComb.mpr ⟨cn, rfl⟩))
            (Submodule.subset_span rfl)
      cases hph : inv.phase with
      | phase0 ht st =>
          have hqbot : Submodule.span (ZMod 2) (Set.range inv.q) = ⊥ := by
            have hre : Set.range inv.q = ∅ := by
              ext y; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
              intro i; have := i.2; omega
            rw [hre, Submodule.span_empty]
          have hpre : prefixSpan V p k = V ⊔ Submodule.span (ZMod 2) (Set.range inv.g) := by
            rw [inv.hSpan, hqbot, sup_bot_eq]
          rw [hpre] at hL hR
          rcases mem_sup_span_range_decomp hL with ⟨αT, hαT, uT, hLeq⟩
          rcases mem_sup_span_range_decomp hR with ⟨βT, hβT, vT, hReq⟩
          have hqn_notV : qn ∉ V := by rwa [hqbot, sup_bot_eq] at hqn_not
          have hq0_eq : q' ⟨0, by omega⟩ = qn := by
            have hidx : (⟨0, by omega⟩ : Fin (inv.t + 1)) = Fin.last inv.t := Fin.ext (by simp [ht])
            rw [hidx]; simp [q']
          let st1 : BetweenT1T2State V S inv.h inv.g (q' ⟨0, by omega⟩) :=
            { a := inv.h
              ha_le := le_rfl
              hq₁_mem := by rw [hq0_eq]; exact hqnS
              hq₁_notV := by rw [hq0_eq]; exact hqn_notV
              u := st.u
              v := st.v
              hu_tri := st.hu_tri
              hv_tri := st.hv_tri
              α := st.α
              β := st.β
              hα_pre := fun j _ => st.hα j
              hβ_pre := fun j _ => st.hβ j
              hα_all := fun j => Submodule.mem_sup_left (st.hα j)
              hβ_all := fun j => Submodule.mem_sup_left (st.hβ j)
              hg_eq := st.hg_eq
              c₁ := cn
              uT₁ := uT
              vT₁ := vT
              hc₁_supp := fun k hk => absurd k.2 (by omega)
              huT₁_supp := fun k hk => absurd k.2 (by omega)
              hvT₁_supp := fun k hk => absurd k.2 (by omega)
              γ₁ := 0
              αT₁ := αT
              βT₁ := βT
              hγ₁ := V.zero_mem
              hαT₁ := hαT
              hβT₁ := hβT
              hq₁_eq := by rw [hq0_eq, zero_add, hqn_eq, hLR, hLeq, hReq] }
          refine ⟨{
            h := inv.h, t := inv.t + 1, ht_le := by have := inv.ht_le; omega
            g := inv.g, q := q', hqS := hqS', hg_disj := inv.hg_disj, hSpan := hSpan'
            phase := .phase1 (by omega) st1 }⟩
      | phase1 ht st =>
          have hqset : Set.range inv.q = {inv.q ⟨0, by omega⟩} := by
            ext y; constructor
            · rintro ⟨i, rfl⟩
              have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
              simp [hi]
            · rintro rfl; exact ⟨⟨0, by omega⟩, rfl⟩
          have hpre : prefixSpan V p k =
              (V ⊔ Submodule.span (ZMod 2) {inv.q ⟨0, by omega⟩}) ⊔
                Submodule.span (ZMod 2) (Set.range inv.g) := by
            rw [inv.hSpan, hqset]
          rw [hpre] at hL hR
          rcases mem_sup_span_range_decomp hL with ⟨αT, hαT, uT, hLeq⟩
          rcases mem_sup_span_range_decomp hR with ⟨βT, hβT, vT, hReq⟩
          have hqn_notVq1 : qn ∉ V ⊔ Submodule.span (ZMod 2) {inv.q ⟨0, by omega⟩} := by
            rwa [hqset] at hqn_not
          let td : TwoTargetData V S :=
            { h := inv.h
              a := st.a
              ha_le := st.ha_le
              q₁ := inv.q ⟨0, by omega⟩
              q₂ := qn
              hq₁_mem := st.hq₁_mem
              hq₂_mem := hqnS
              hq₁_notV := st.hq₁_notV
              hq₂_notVq₁ := hqn_notVq1
              g := inv.g
              u := st.u
              v := st.v
              hu_tri := st.hu_tri
              hv_tri := st.hv_tri
              α := st.α
              β := st.β
              hα_pre := st.hα_pre
              hβ_pre := st.hβ_pre
              hα_all := st.hα_all
              hβ_all := st.hβ_all
              hg_eq := st.hg_eq
              c₁ := st.c₁
              uT₁ := st.uT₁
              vT₁ := st.vT₁
              hc₁_supp := st.hc₁_supp
              huT₁_supp := st.huT₁_supp
              hvT₁_supp := st.hvT₁_supp
              γ₁ := st.γ₁
              αT₁ := st.αT₁
              βT₁ := st.βT₁
              hγ₁ := st.hγ₁
              hαT₁ := st.hαT₁
              hβT₁ := st.hβT₁
              hq₁_eq := st.hq₁_eq
              c₂ := cn
              uT₂ := uT
              vT₂ := vT
              γ₂ := 0
              αT₂ := αT
              βT₂ := βT
              hγ₂ := Submodule.zero_mem _
              hαT₂ := hαT
              hβT₂ := hβT
              hq₂_eq := by rw [zero_add, hqn_eq, hLR, hLeq, hReq] }
          refine ⟨{
            h := inv.h, t := inv.t + 1, ht_le := by have := inv.ht_le; omega
            g := inv.g, q := q', hqS := hqS', hg_disj := inv.hg_disj, hSpan := hSpan'
            phase := .phase2 (by omega) td le_rfl }⟩
      | phase2 ht td hh =>
          refine ⟨{
            h := inv.h, t := inv.t + 1, ht_le := by have := inv.ht_le; omega
            g := inv.g, q := q', hqS := hqS', hg_disj := inv.hg_disj, hSpan := hSpan'
            phase := .phase2 (by omega) td hh }⟩

/-- Extract `TwoTargetData` with `td.h + d ≤ G` from any `G`-AND product program computing
`d ≥ 2` outputs in `S` that are linearly independent modulo `V`. -/
theorem helper_terminal_extract {V S : Submodule (ZMod 2) (X → ZMod 2)} (hVS : V ≤ S)
    {G d : ℕ} (hd : 2 ≤ d) {p : Fin G → (X → ZMod 2)} (hp : IsProductProgram V p)
    {F : Fin d → (X → ZMod 2)} (hFS : ∀ i, F i ∈ S)
    (hFindep : ∀ c : Fin d → ZMod 2, linComb c F ∈ V → c = 0)
    (hS : S ≤ prefixSpan V p G) :
    ∃ td : TwoTargetData V S, td.h + d ≤ G := by
  have hrun : ∀ k ≤ G, Nonempty (ScanInv V S p k) := by
    intro k hk
    induction k with
    | zero =>
        refine ⟨{
          h := 0, t := 0, ht_le := le_rfl
          g := Fin.elim0, q := Fin.elim0
          hqS := fun i => Fin.elim0 i
          hg_disj := by simp [Set.range_eq_empty]
          hSpan := by
            unfold prefixSpan
            have hempty : {f : X → ZMod 2 | ∃ j : Fin G, j.1 < 0 ∧ p j = f} = ∅ := by
              ext f; simp
            rw [hempty]; simp [Set.range_eq_empty]
          phase := .phase0 rfl {
            u := Fin.elim0, v := Fin.elim0
            hu_tri := fun j => Fin.elim0 j, hv_tri := fun j => Fin.elim0 j
            α := Fin.elim0, β := Fin.elim0
            hα := fun j => Fin.elim0 j, hβ := fun j => Fin.elim0 j
            hg_eq := fun j => Fin.elim0 j } }⟩
    | succ k ih =>
        rcases ih (by omega) with ⟨inv⟩
        exact scan_step hp (by omega) inv
  rcases hrun G le_rfl with ⟨inv⟩
  -- Every s ∈ S lies in V ⊔ span(range inv.q) because span(range inv.g) ⊓ S = ⊥
  have hSq : S ≤ V ⊔ Submodule.span (ZMod 2) (Set.range inv.q) := by
    intro s hs
    have hs' : s ∈ (V ⊔ Submodule.span (ZMod 2) (Set.range inv.q)) ⊔
        Submodule.span (ZMod 2) (Set.range inv.g) := by
      rw [← inv.hSpan]; exact hS hs
    rw [Submodule.mem_sup] at hs'
    rcases hs' with ⟨w, hw, z, hz, rfl⟩
    have hwS : w ∈ S := by
      have hle : V ⊔ Submodule.span (ZMod 2) (Set.range inv.q) ≤ S :=
        sup_le hVS (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact inv.hqS i))
      exact hle hw
    have hzS : z ∈ S := by
      have hzeq : z = w + (w + z) := by
        funext x; simp only [Pi.add_apply]; rw [← add_assoc, z2_add_self, zero_add]
      rw [hzeq]; exact S.add_mem hwS hs
    have hzbot : z ∈ Submodule.span (ZMod 2) (Set.range inv.g) ⊓ S := ⟨hz, hzS⟩
    rw [inv.hg_disj, Submodule.mem_bot] at hzbot
    rwa [hzbot, add_zero]
  -- Linear independence of F mod V forces d ≤ inv.t
  have hd_le_t : d ≤ inv.t := by
    classical
    let W : Submodule (ZMod 2) ((X → ZMod 2) ⧸ V) :=
      Submodule.span (ZMod 2) (Set.range fun j : Fin inv.t => V.mkQ (inv.q j))
    have hWfin : Module.Finite (ZMod 2) W :=
      Module.Finite.span_of_finite (ZMod 2) (Set.finite_range _)
    have hWrank : Module.finrank (ZMod 2) W ≤ inv.t := by
      calc Module.finrank (ZMod 2) W
          ≤ (Set.range fun j : Fin inv.t => V.mkQ (inv.q j)).toFinset.card :=
            finrank_span_le_card _
        _ = Fintype.card (Set.range fun j : Fin inv.t => V.mkQ (inv.q j)) :=
            Set.toFinset_card _
        _ ≤ Fintype.card (Fin inv.t) := Fintype.card_range_le _
        _ = inv.t := Fintype.card_fin inv.t
    have hFW : ∀ i : Fin d, V.mkQ (F i) ∈ W := by
      intro i
      have hFi : F i ∈ V ⊔ Submodule.span (ZMod 2) (Set.range inv.q) := hSq (hFS i)
      rcases mem_sup_span_range_decomp hFi with ⟨v, hv, c, hFeq⟩
      rw [hFeq, map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero V).mpr hv, zero_add]
      unfold linComb; rw [map_sum]
      refine Submodule.sum_mem W fun j _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem W _ (Submodule.subset_span ⟨j, rfl⟩)
    let fW : Fin d → W := fun i => ⟨V.mkQ (F i), hFW i⟩
    have hli : LinearIndependent (ZMod 2) fW := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hval : V.mkQ (linComb c F) = 0 := by
        have h0 := congrArg Subtype.val hc
        simpa [fW, linComb, map_sum, map_smul] using h0
      rw [Submodule.mkQ_apply] at hval
      have hmemV : linComb c F ∈ V := (Submodule.Quotient.mk_eq_zero V).mp hval
      have hc0 := hFindep c hmemV
      intro i; exact congrFun hc0 i
    have hcard := LinearIndependent.fintype_card_le_finrank hli
    rw [Fintype.card_fin] at hcard
    exact le_trans hcard hWrank
  cases hph : inv.phase with
  | phase0 ht _ => omega
  | phase1 ht _ => omega
  | phase2 _ td hh => exact ⟨td, by have := inv.ht_le; omega⟩

lemma mcAffine_eval_mem_aff_sup {n k : ℕ} (L : MCAffine (n + k))
    (w : Fin (n + k) → ((Fin n → Bool) → ZMod 2))
    (hw_in : ∀ i : Fin n, w ⟨i.1, by omega⟩ = fun x => boolToZ2 (x i))
    (W : Submodule (ZMod 2) ((Fin n → Bool) → ZMod 2))
    (haff : affSubspace n ≤ W)
    (hw_gate : ∀ j : Fin k, w ⟨n + j.1, by omega⟩ ∈ W) :
    (fun x : Fin n → Bool => boolToZ2 (L.eval (fun i => z2ToBool (w i x)))) ∈ W := by
  have heq : (fun x : Fin n → Bool => boolToZ2 (L.eval (fun i => z2ToBool (w i x)))) =
      (boolToZ2 L.const) • (fun _ => (1 : ZMod 2)) +
      ∑ i : Fin (n + k), (boolToZ2 (L.mask i)) • w i := by
    funext x
    rw [mcAffine_eval_z2]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_apply, boolToZ2_z2ToBool]
  rw [heq]
  refine W.add_mem (W.smul_mem _ (haff (Submodule.subset_span (Or.inl rfl)))) ?_
  refine W.sum_mem fun i _ => W.smul_mem _ ?_
  by_cases hi : i.1 < n
  · have hidx : i = ⟨i.1, by omega⟩ := Fin.ext rfl
    have heq' : w i = fun x => boolToZ2 (x ⟨i.1, hi⟩) := by
      have := hw_in ⟨i.1, hi⟩; simpa using this
    rw [heq']
    exact haff (Submodule.subset_span (Or.inr ⟨⟨i.1, hi⟩, rfl⟩))
  · have heq' : i = ⟨n + (i.1 - n), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq']
    exact hw_gate ⟨i.1 - n, by omega⟩

/-- Extract gate functions `Fin k → ((Fin n → Bool) → ZMod 2)` from an `MCProgram n k`. -/
def mcProgramGates {n k : ℕ} (P : MCProgram n k) : Fin k → ((Fin n → Bool) → ZMod 2) :=
  fun j x => boolToZ2 (P.evalWires x ⟨n + j.1, by omega⟩)

private lemma evalWires_snoc_input {n k : ℕ} (prev : MCProgram n k) (gate : MCGate (n + k))
    (x : Fin n → Bool) (i : Fin (n + k)) :
    (MCProgram.snoc prev gate).evalWires x i.castSucc = prev.evalWires x i := by
  simp [MCProgram.evalWires]

lemma evalWires_input {n : ℕ} : ∀ {k : ℕ} (P : MCProgram n k) (x : Fin n → Bool) (i : Fin n),
    P.evalWires x ⟨i.1, by omega⟩ = x i
  | 0, .nil, _, _ => rfl
  | k + 1, .snoc prev gate, x, i => by
      have hcast : (⟨i.1, by omega⟩ : Fin (n + (k + 1))) = (⟨i.1, by omega⟩ : Fin (n + k)).castSucc := rfl
      rw [hcast, evalWires_snoc_input]
      exact evalWires_input prev x i

private lemma mcProgram_isProductProgram {n : ℕ} : ∀ {k : ℕ} (P : MCProgram n k),
    IsProductProgram (affSubspace n) (mcProgramGates P)
  | 0, .nil => fun t => Fin.elim0 t
  | k + 1, .snoc prev gate => by
      have ih := mcProgram_isProductProgram prev
      have hgate_lt : ∀ (j : Fin k),
          mcProgramGates (MCProgram.snoc prev gate) j.castSucc = mcProgramGates prev j := by
        intro j; funext x
        change boolToZ2 ((MCProgram.snoc prev gate).evalWires x (⟨n + j.1, by omega⟩ : Fin (n + k)).castSucc) = _
        rw [evalWires_snoc_input]; rfl
      have hpre_eq : ∀ m ≤ k,
          prefixSpan (affSubspace n) (mcProgramGates (MCProgram.snoc prev gate)) m =
          prefixSpan (affSubspace n) (mcProgramGates prev) m := by
        intro m hm
        unfold prefixSpan; congr 1; congr 1
        ext f; constructor
        · rintro ⟨j, hj, rfl⟩
          have hjlt : j.1 < k := by omega
          refine ⟨⟨j.1, hjlt⟩, hj, ?_⟩
          rw [← hgate_lt ⟨j.1, hjlt⟩]
          exact congrArg (mcProgramGates (MCProgram.snoc prev gate)) (Fin.ext rfl)
        · rintro ⟨j, hj, rfl⟩
          exact ⟨j.castSucc, hj, hgate_lt j⟩
      intro t
      refine Fin.lastCases ?_ ?_ t
      · -- The newly appended gate `Fin.last k`
        let w : Fin (n + k) → ((Fin n → Bool) → ZMod 2) :=
          fun i x => boolToZ2 (prev.evalWires x i)
        let L : (Fin n → Bool) → ZMod 2 := fun x => boolToZ2 (gate.left.eval (prev.evalWires x))
        let R : (Fin n → Bool) → ZMod 2 := fun x => boolToZ2 (gate.right.eval (prev.evalWires x))
        have hW : prefixSpan (affSubspace n) (mcProgramGates (MCProgram.snoc prev gate)) k =
            prefixSpan (affSubspace n) (mcProgramGates prev) k := hpre_eq k le_rfl
        have hw_in : ∀ i : Fin n, w ⟨i.1, by omega⟩ = fun x => boolToZ2 (x i) := by
          intro i; funext x; simp [w, evalWires_input]
        have hw_gate : ∀ j : Fin k,
            w ⟨n + j.1, by omega⟩ ∈ prefixSpan (affSubspace n) (mcProgramGates prev) k := by
          intro j
          exact Submodule.mem_sup_right (Submodule.subset_span ⟨j, j.2, rfl⟩)
        have hLw : L = fun x => boolToZ2 (gate.left.eval (fun i => z2ToBool (w i x))) := by
          funext x; simp [L, w]
        have hRw : R = fun x => boolToZ2 (gate.right.eval (fun i => z2ToBool (w i x))) := by
          funext x; simp [R, w]
        refine ⟨L, R, ?_, ?_, ?_⟩
        · rw [Fin.val_last, hW, hLw]
          exact mcAffine_eval_mem_aff_sup gate.left w hw_in _ le_sup_left hw_gate
        · rw [Fin.val_last, hW, hRw]
          exact mcAffine_eval_mem_aff_sup gate.right w hw_in _ le_sup_left hw_gate
        · funext x
          have hev : (MCProgram.snoc prev gate).evalWires x (Fin.last (n + k)) =
              (gate.left.eval (prev.evalWires x) && gate.right.eval (prev.evalWires x)) := by
            change Fin.snoc (α := fun _ => Bool) (prev.evalWires x)
              (gate.left.eval (prev.evalWires x) && gate.right.eval (prev.evalWires x))
              (Fin.last (n + k)) = _
            exact Fin.snoc_last _ _
          change boolToZ2 ((MCProgram.snoc prev gate).evalWires x (Fin.last (n + k))) = L x * R x
          rw [hev, boolToZ2_and]
      · intro j
        rcases ih j with ⟨L, R, hL, hR, hLR⟩
        refine ⟨L, R, ?_, ?_, ?_⟩
        · rwa [Fin.val_castSucc, hpre_eq j.1 (by omega)]
        · rwa [Fin.val_castSucc, hpre_eq j.1 (by omega)]
        · rw [hgate_lt j]; exact hLR

/-- Any `MCCircuit n m` computing `F` gives a `C.mcSize`-AND product program above `affSubspace n`
whose final span contains every output coordinate of `F`! -/
theorem mcCircuit_to_productProgram {n m : ℕ} {F : (Fin n → Bool) → Fin m → Bool}
    (C : MCCircuit n m) (hC : C.computes F) :
    IsProductProgram (affSubspace n) (mcProgramGates C.prog) ∧
    ∀ j : Fin m, (fun x => boolToZ2 (F x j)) ∈
      prefixSpan (affSubspace n) (mcProgramGates C.prog) C.mcSize := by
  refine ⟨mcProgram_isProductProgram C.prog, fun j => ?_⟩
  let w : Fin (n + C.mcSize) → ((Fin n → Bool) → ZMod 2) :=
    fun i x => boolToZ2 (C.prog.evalWires x i)
  have heq : (fun x => boolToZ2 (F x j)) =
      fun x => boolToZ2 ((C.outputs j).eval (fun i => z2ToBool (w i x))) := by
    funext x
    have hxj : (C.outputs j).eval (C.prog.evalWires x) = F x j := congrFun (hC x) j
    rw [← hxj]; simp [w]
  rw [heq]
  exact mcAffine_eval_mem_aff_sup (C.outputs j) w
    (fun i => by funext x; simp [w, evalWires_input])
    _ le_sup_left
    (fun g => Submodule.mem_sup_right (Submodule.subset_span ⟨g, g.2, rfl⟩))

end Section2HelperTerminal

/-! ## Section 3: Master Modified Backward Expansion & Simultaneous-Flip Identities -/

section Section3BackwardExpansion

@[simp] lemma chi_zero : chi 0 = 1 := rfl
@[simp] lemma chi_one : chi 1 = -1 := rfl

lemma chi_add (a b : ZMod 2) : chi (a + b) = chi a * chi b := by
  rcases z2_eq_zero_or_one a with rfl | rfl <;> rcases z2_eq_zero_or_one b with rfl | rfl <;>
    simp [chi]

@[simp] lemma chi_mul_self (a : ZMod 2) : chi a * chi a = 1 := by
  rcases z2_eq_zero_or_one a with rfl | rfl <;> simp [chi]

@[simp] lemma abs_chi (a : ZMod 2) : |chi a| = 1 := by
  rcases z2_eq_zero_or_one a with rfl | rfl <;> simp [chi]

lemma chi_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    chi (∑ i ∈ s, f i) = ∏ i ∈ s, chi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, chi_add, ih, Finset.prod_insert ha]

abbrev BitPair := ZMod 2 × ZMod 2

def pairSign (p : BitPair) : ℚ := if p.1 = 1 ∧ p.2 = 1 then -1 else 1

@[simp] lemma abs_pairSign (p : BitPair) : |pairSign p| = 1 := by
  rcases p with ⟨a, b⟩
  rcases z2_eq_zero_or_one a with rfl | rfl <;> rcases z2_eq_zero_or_one b with rfl | rfl <;>
    simp [pairSign]

lemma card_bitPair : Fintype.card BitPair = 4 := by decide

/-- Exact four-term Fourier identity for a Boolean product:
`(-1)^{ab} = (1/2) (1 + (-1)^a + (-1)^b - (-1)^{a+b})`. -/
lemma chi_mul_four_term (a b : ZMod 2) :
    chi (a * b) = (1 / 2 : ℚ) * ∑ p : BitPair, pairSign p * chi (p.1 * a + p.2 * b) := by
  have huniv : (Finset.univ : Finset BitPair) = {(0, 0), (0, 1), (1, 0), (1, 1)} := by decide
  rw [huniv]
  rcases z2_eq_zero_or_one a with rfl | rfl <;> rcases z2_eq_zero_or_one b with rfl | rfl <;>
    simp [chi, pairSign] <;> norm_num

/-- Binary dot product `a · b = ∑_j a_j b_j` in `ZMod 2`. -/
def dot {h : ℕ} (a b : Fin h → ZMod 2) : ZMod 2 :=
  ∑ j : Fin h, a j * b j

lemma dot_add_left {h : ℕ} (a₁ a₂ b : Fin h → ZMod 2) :
    dot (a₁ + a₂) b = dot a₁ b + dot a₂ b := by
  unfold dot; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by simp [add_mul]

lemma dot_add_right {h : ℕ} (a b₁ b₂ : Fin h → ZMod 2) :
    dot a (b₁ + b₂) = dot a b₁ + dot a b₂ := by
  unfold dot; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by simp [mul_add]

lemma dot_comm {h : ℕ} (a b : Fin h → ZMod 2) : dot a b = dot b a := by
  unfold dot; refine Finset.sum_congr rfl fun j _ => mul_comm _ _

@[simp] lemma dot_zero_left {h : ℕ} (b : Fin h → ZMod 2) : dot 0 b = 0 := by
  unfold dot; simp

@[simp] lemma dot_zero_right {h : ℕ} (a : Fin h → ZMod 2) : dot a 0 = 0 := by
  unfold dot; simp

/-- Hamming weight `|y|` of a binary vector `y : Fin h → ZMod 2`. -/
def wt {h : ℕ} (y : Fin h → ZMod 2) : ℕ :=
  (Finset.univ.filter fun j : Fin h => y j ≠ 0).card

def allOnes (h : ℕ) : Fin h → ZMod 2 := fun _ => 1

def unitVec {h : ℕ} (j : Fin h) : Fin h → ZMod 2 := Pi.single j 1

lemma dot_unitVec_left {h : ℕ} (j : Fin h) (y : Fin h → ZMod 2) :
    dot (unitVec j) y = y j := by
  unfold dot unitVec
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
  · intro h; exact absurd (Finset.mem_univ j) h

lemma wt_allOnes_add {h : ℕ} (y : Fin h → ZMod 2) :
    wt (allOnes h + y) + wt y = h := by
  unfold wt allOnes
  have hdisj : Disjoint
      (Finset.univ.filter fun j : Fin h => (1 : ZMod 2) + y j ≠ 0)
      (Finset.univ.filter fun j : Fin h => y j ≠ 0) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    rcases z2_eq_zero_or_one (y j) with hy | hy
    · exact h2 hy
    · rw [hy] at h1; exact h1 (by decide)
  have hunion :
      (Finset.univ.filter fun j : Fin h => (1 : ZMod 2) + y j ≠ 0) ∪
      (Finset.univ.filter fun j : Fin h => y j ≠ 0) = Finset.univ := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases z2_eq_zero_or_one (y j) with hy | hy
    · left; rw [hy]; decide
    · right; rw [hy]; decide
  change (Finset.univ.filter fun j : Fin h => (1 : ZMod 2) + y j ≠ 0).card +
      (Finset.univ.filter fun j : Fin h => y j ≠ 0).card = h
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

lemma wt_le {h : ℕ} (y : Fin h → ZMod 2) : wt y ≤ h := by
  have := wt_allOnes_add y; omega

lemma wt_add_le {h : ℕ} (a b : Fin h → ZMod 2) : wt (a + b) ≤ wt a + wt b := by
  unfold wt
  have hsub : (Finset.univ.filter fun j : Fin h => (a + b) j ≠ 0) ⊆
      (Finset.univ.filter fun j : Fin h => a j ≠ 0) ∪
      (Finset.univ.filter fun j : Fin h => b j ≠ 0) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply] at hj
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra h
    push Not at h
    rw [h.1, h.2, add_zero] at hj
    exact hj rfl
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

lemma wt_zero {h : ℕ} : wt (0 : Fin h → ZMod 2) = 0 := by
  unfold wt; simp

lemma wt_eq_zero_iff {h : ℕ} {y : Fin h → ZMod 2} : wt y = 0 ↔ y = 0 := by
  constructor
  · intro h0
    unfold wt at h0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    ext j; by_contra hne; exact h0 (Finset.mem_univ j) hne
  · rintro rfl; exact wt_zero

lemma wt_unitVec {h : ℕ} (j : Fin h) : wt (unitVec j) = 1 := by
  unfold wt unitVec
  have hfilt : (Finset.univ.filter fun k : Fin h => (Pi.single j (1 : ZMod 2) : Fin h → ZMod 2) k ≠ 0) = {j} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  rw [hfilt, Finset.card_singleton]

lemma wt_eq_one_iff {h : ℕ} {y : Fin h → ZMod 2} : wt y = 1 ↔ ∃ j : Fin h, y = unitVec j := by
  constructor
  · intro h1
    unfold wt at h1
    rw [Finset.card_eq_one] at h1
    rcases h1 with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    ext k
    by_cases hkj : k = j
    · subst hkj
      have hmem : k ∈ Finset.univ.filter fun i : Fin h => y i ≠ 0 := by rw [hj]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rcases z2_eq_zero_or_one (y k) with h0 | h1'
      · exact absurd h0 hmem
      · simp [unitVec, h1']
    · have hnot : k ∉ Finset.univ.filter fun i : Fin h => y i ≠ 0 := by rw [hj]; simp [hkj]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
      simp [unitVec, Pi.single_eq_of_ne hkj, hnot]
  · rintro ⟨j, rfl⟩; exact wt_unitVec j

lemma wt_add_mod_two {h : ℕ} (a b : Fin h → ZMod 2) :
    (wt (a + b)) % 2 = (wt a + wt b) % 2 := by
  unfold wt
  set A := Finset.univ.filter fun j : Fin h => a j ≠ 0
  set B := Finset.univ.filter fun j : Fin h => b j ≠ 0
  have hAB : (Finset.univ.filter fun j : Fin h => (a + b) j ≠ 0) = (A \ B) ∪ (B \ A) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
      Finset.mem_union, Finset.mem_sdiff, A, B]
    rcases z2_eq_zero_or_one (a j) with ha | ha <;>
      rcases z2_eq_zero_or_one (b j) with hb | hb <;> simp [ha, hb]
  have hdisj : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  rw [hAB, Finset.card_union_of_disjoint hdisj]
  have hA : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
  have hB : (B \ A).card + (B ∩ A).card = B.card := Finset.card_sdiff_add_card_inter B A
  have hinter : (A ∩ B).card = (B ∩ A).card := by rw [Finset.inter_comm]
  omega

/-- Helper random-bit space `Ω h = Fin h → (ZMod 2 × ZMod 2)`. -/
abbrev HelperRand (h : ℕ) := Fin h → BitPair

lemma card_helperRand (h : ℕ) : Fintype.card (HelperRand h) = 4 ^ h := by
  simp [HelperRand]

/-- Coordinate update-sum identity on `HelperRand h` (avoids any dependent-type splitting!). -/
lemma sum_update_helperRand {h : ℕ} (j : Fin h) (F : HelperRand h → ℚ) :
    ∑ ω : HelperRand h, ∑ p : BitPair, F (Function.update ω j p) =
      4 * ∑ ω : HelperRand h, F ω := by
  have hinner : ∀ ω : HelperRand h,
      ∑ p : BitPair, F (Function.update ω j p) =
        ∑ q : BitPair, F (Function.update ω j (ω j + q)) := by
    intro ω
    exact (Fintype.sum_equiv (Equiv.addLeft (ω j)) _ _ fun _ => rfl).symm
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have hbij : ∀ q : BitPair,
      ∑ ω : HelperRand h, F (Function.update ω j (ω j + q)) = ∑ ω : HelperRand h, F ω := by
    intro q
    let e : HelperRand h ≃ HelperRand h :=
      { toFun := fun ω => Function.update ω j (ω j + q)
        invFun := fun ω => Function.update ω j (ω j + q)
        left_inv := fun ω => by
          funext i; by_cases hij : i = j
          · subst hij; simp only [Function.update_self]
            apply Prod.ext <;> simp [add_assoc]
          · simp [Function.update_of_ne hij]
        right_inv := fun ω => by
          funext i; by_cases hij : i = j
          · subst hij; simp only [Function.update_self]
            apply Prod.ext <;> simp [add_assoc]
          · simp [Function.update_of_ne hij] }
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  simp_rw [hbij, Finset.sum_const, Finset.card_univ, card_bitPair]; norm_num

/-- Random operand mask combination `λ_j u_j + μ_j v_j` at helper `j`. -/
def zVec {h : ℕ} (u v : Fin h → (Fin h → ZMod 2)) (ω : HelperRand h) (j : Fin h) :
    Fin h → ZMod 2 :=
  (ω j).1 • u j + (ω j).2 • v j

/-- Elementary linear shear `m ↦ m + m_j • z`. -/
def shearMap {h : ℕ} (j : Fin h) (z : Fin h → ZMod 2) :
    (Fin h → ZMod 2) →ₗ[ZMod 2] (Fin h → ZMod 2) where
  toFun m := m + m j • z
  map_add' m₁ m₂ := by ext k; simp [add_mul]; ring
  map_smul' r m := by ext k; simp; ring

/-- Backward helper linear map running steps `k - 1` down to `0` on `Fin h → ZMod 2`. -/
def stepMap {h : ℕ} (u v : Fin h → (Fin h → ZMod 2)) (ω : HelperRand h) :
    (k : ℕ) → k ≤ h → (Fin h → ZMod 2) →ₗ[ZMod 2] (Fin h → ZMod 2)
  | 0, _ => LinearMap.id
  | k + 1, hk =>
      (stepMap u v ω k (by omega)).comp (shearMap ⟨k, hk⟩ (zVec u v ω ⟨k, hk⟩))

/-- Full backward helper linear map `L(ω) : 𝔽₂^h →ₗ 𝔽₂^h` sending initial mask `m` to used mask `U`. -/
def usedMap {h : ℕ} (u v : Fin h → (Fin h → ZMod 2)) (ω : HelperRand h) :
    (Fin h → ZMod 2) →ₗ[ZMod 2] (Fin h → ZMod 2) :=
  stepMap u v ω h le_rfl

lemma zVec_tri {h : ℕ} {u v : Fin h → (Fin h → ZMod 2)}
    (hu : ∀ j k : Fin h, j.1 ≤ k.1 → u j k = 0)
    (hv : ∀ j k : Fin h, j.1 ≤ k.1 → v j k = 0)
    (ω : HelperRand h) (j k : Fin h) (hjk : j.1 ≤ k.1) :
    zVec u v ω j k = 0 := by
  simp [zVec, hu j k hjk, hv j k hjk]

lemma stepMap_apply_ge {h : ℕ} {u v : Fin h → (Fin h → ZMod 2)}
    (hu : ∀ j k : Fin h, j.1 ≤ k.1 → u j k = 0)
    (hv : ∀ j k : Fin h, j.1 ≤ k.1 → v j k = 0)
    (ω : HelperRand h) :
    ∀ (k : ℕ) (hk : k ≤ h) (m : Fin h → ZMod 2) (j : Fin h),
      k ≤ j.1 → stepMap u v ω k hk m j = m j
  | 0, _, _, _, _ => rfl
  | k + 1, hk, m, j, hkj => by
      simp only [stepMap, LinearMap.comp_apply]
      rw [stepMap_apply_ge hu hv ω k (by omega) _ j (by omega)]
      simp only [shearMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [zVec_tri hu hv ω ⟨k, hk⟩ j (by dsimp; omega), mul_zero, add_zero]

lemma stepMap_congr_lt {h : ℕ} {u v : Fin h → (Fin h → ZMod 2)}
    (ω₁ ω₂ : HelperRand h) :
    ∀ (k : ℕ) (hk : k ≤ h),
      (∀ j : Fin h, j.1 < k → ω₁ j = ω₂ j) →
      stepMap u v ω₁ k hk = stepMap u v ω₂ k hk
  | 0, _, _ => rfl
  | k + 1, hk, heq => by
      simp only [stepMap]
      rw [stepMap_congr_lt ω₁ ω₂ k (by omega) (fun j hj => heq j (by omega))]
      have hzk : zVec u v ω₁ ⟨k, hk⟩ = zVec u v ω₂ ⟨k, hk⟩ := by
        unfold zVec; rw [heq ⟨k, hk⟩ (by dsimp; omega)]
      rw [hzk]

lemma stepMap_eq_of_supp_lt {h : ℕ} {u v : Fin h → (Fin h → ZMod 2)}
    (ω : HelperRand h) (a : ℕ) (ha : a ≤ h) {m : Fin h → ZMod 2}
    (hm : ∀ j : Fin h, a ≤ j.1 → m j = 0) :
    ∀ (k : ℕ) (hk : k ≤ h), a ≤ k → stepMap u v ω k hk m = stepMap u v ω a ha m := by
  intro k hk hak
  induction k with
  | zero =>
      have : a = 0 := by omega
      subst this; rfl
  | succ k ih =>
      by_cases hka : a = k + 1
      · subst hka; rfl
      · have hak' : a ≤ k := by omega
        simp only [stepMap, LinearMap.comp_apply]
        have hmk0 : m ⟨k, hk⟩ = 0 := hm ⟨k, hk⟩ hak'
        have hsh : shearMap ⟨k, hk⟩ (zVec u v ω ⟨k, hk⟩) m = m := by
          ext j; simp [shearMap, hmk0]
        rw [hsh]
        exact ih (by omega) hak'

lemma usedMap_supp_lt {h : ℕ} {u v : Fin h → (Fin h → ZMod 2)}
    (hu : ∀ j k : Fin h, j.1 ≤ k.1 → u j k = 0)
    (hv : ∀ j k : Fin h, j.1 ≤ k.1 → v j k = 0)
    (ω : HelperRand h) (a : ℕ) (ha : a ≤ h) {m : Fin h → ZMod 2}
    (hm : ∀ j : Fin h, a ≤ j.1 → m j = 0) (j : Fin h) (hj : a ≤ j.1) :
    usedMap u v ω m j = 0 := by
  unfold usedMap
  rw [stepMap_eq_of_supp_lt ω a ha hm h le_rfl ha, stepMap_apply_ge hu hv ω a ha m j hj]
  exact hm j hj

lemma usedMap_eq_id_of_zero {h : ℕ} {u v : Fin h → (Fin h → ZMod 2)}
    (hz : ∀ j : Fin h, u j = 0 ∧ v j = 0) (ω : HelperRand h) :
    usedMap u v ω = LinearMap.id := by
  have hstep : ∀ (k : ℕ) (hk : k ≤ h), stepMap u v ω k hk = LinearMap.id := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
        simp only [stepMap, ih (by omega), LinearMap.id_comp]
        ext m j
        have hzv : zVec u v ω ⟨k, hk⟩ = 0 := by
          unfold zVec; rw [(hz ⟨k, hk⟩).1, (hz ⟨k, hk⟩).2]; simp
        simp [shearMap, hzv]
  exact hstep h le_rfl

/-- Modified helper values `gModVec ... k` computed recursively up to index `k`, XORing `t_j`
into helper `j` immediately after its product while holding prefix offsets `α, β` fixed. -/
def gModVec {X : Type*} {h : ℕ} (u v : Fin h → (Fin h → ZMod 2))
    (α β : Fin h → (X → ZMod 2)) (t : Fin h → ZMod 2) : ℕ → (Fin h → X → ZMod 2)
  | 0 => fun _ _ => 0
  | k + 1 =>
      let prev := gModVec u v α β t k
      fun j x =>
        if j.1 = k then
          t j + (α j x + linComb (u j) prev x) * (β j x + linComb (v j) prev x)
        else prev j x

def gMod {X : Type*} {h : ℕ} (u v : Fin h → (Fin h → ZMod 2))
    (α β : Fin h → (X → ZMod 2)) (t : Fin h → ZMod 2) : Fin h → (X → ZMod 2) :=
  gModVec u v α β t h

private lemma gModVec_eq_of_lt {X : Type*} {h : ℕ} (u v : Fin h → (Fin h → ZMod 2))
    (α β : Fin h → (X → ZMod 2)) (t : Fin h → ZMod 2) :
    ∀ {k m : ℕ}, k ≤ m → ∀ (j : Fin h), j.1 < k →
      gModVec u v α β t m j = gModVec u v α β t k j := by
  intro k m hkm j hjk
  induction m with
  | zero => omega
  | succ m ih =>
      by_cases hkm' : k = m + 1
      · subst hkm'; rfl
      · funext x
        have hne : j.1 ≠ m := by omega
        simp only [gModVec, hne, ↓reduceIte]
        exact congrFun (ih (by omega)) x

lemma gMod_spec {X : Type*} {h : ℕ} {u v : Fin h → (Fin h → ZMod 2)}
    (hu : ∀ j k : Fin h, j.1 ≤ k.1 → u j k = 0)
    (hv : ∀ j k : Fin h, j.1 ≤ k.1 → v j k = 0)
    (α β : Fin h → (X → ZMod 2)) (t : Fin h → ZMod 2) (j : Fin h) (x : X) :
    gMod u v α β t j x =
      t j + (α j x + linComb (u j) (gMod u v α β t) x) *
            (β j x + linComb (v j) (gMod u v α β t) x) := by
  unfold gMod
  rw [gModVec_eq_of_lt u v α β t (show j.1 + 1 ≤ h by omega) j (by omega)]
  simp only [gModVec, ↓reduceIte]
  have hlu : linComb (u j) (gModVec u v α β t j.1) x =
      linComb (u j) (gModVec u v α β t h) x := by
    simp only [linComb_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hkj : k.1 < j.1
    · rw [gModVec_eq_of_lt u v α β t (show j.1 ≤ h by omega) k hkj]
    · rw [hu j k (by omega), zero_mul, zero_mul]
  have hlv : linComb (v j) (gModVec u v α β t j.1) x =
      linComb (v j) (gModVec u v α β t h) x := by
    simp only [linComb_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hkj : k.1 < j.1
    · rw [gModVec_eq_of_lt u v α β t (show j.1 ≤ h by omega) k hkj]
    · rw [hv j k (by omega), zero_mul, zero_mul]
  rw [hlu, hlv]

lemma gMod_zero_eq {X : Type*} {h : ℕ} {u v : Fin h → (Fin h → ZMod 2)}
    (hu : ∀ j k : Fin h, j.1 ≤ k.1 → u j k = 0)
    (hv : ∀ j k : Fin h, j.1 ≤ k.1 → v j k = 0)
    {α β g : Fin h → (X → ZMod 2)}
    (hg : ∀ j : Fin h, g j = (α j + linComb (u j) g) * (β j + linComb (v j) g)) :
    gMod u v α β 0 = g := by
  have hstrong : ∀ k : ℕ, ∀ j : Fin h, j.1 < k → gMod u v α β 0 j = g j := by
    intro k
    induction k with
    | zero => intro j hj; omega
    | succ k ih =>
        intro j hj
        funext x
        rw [gMod_spec hu hv α β 0 j x, hg j]
        simp only [Pi.zero_apply, zero_add, Pi.mul_apply, Pi.add_apply]
        have hlu : linComb (u j) (gMod u v α β 0) x = linComb (u j) g x := by
          simp only [linComb_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hij : i.1 < j.1
          · rw [ih i (by omega)]
          · rw [hu j i (by omega), zero_mul, zero_mul]
        have hlv : linComb (v j) (gMod u v α β 0) x = linComb (v j) g x := by
          simp only [linComb_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hij : i.1 < j.1
          · rw [ih i (by omega)]
          · rw [hv j i (by omega), zero_mul, zero_mul]
        rw [hlu, hlv]
  ext j x; exact congrFun (hstrong h j j.2) x

/-- Partial backward-expansion quantities restricted to coordinates `< k`. -/
def prodSignK {h : ℕ} (k : ℕ) (ω : HelperRand h) (U : Fin h → ZMod 2) : ℚ :=
  ∏ j : Fin h, if j.1 < k ∧ U j = 1 then pairSign (ω j) else 1

def wtK {h : ℕ} (k : ℕ) (U : Fin h → ZMod 2) : ℕ :=
  (Finset.univ.filter fun j : Fin h => j.1 < k ∧ U j ≠ 0).card

def zetaK {X : Type*} {h : ℕ} (k : ℕ) (α β : Fin h → (X → ZMod 2))
    (ω : HelperRand h) (U : Fin h → ZMod 2) (x : X) : ZMod 2 :=
  ∑ j : Fin h, if j.1 < k then U j * ((ω j).1 * α j x + (ω j).2 * β j x) else 0

def dotK {h : ℕ} (k : ℕ) (t U : Fin h → ZMod 2) : ZMod 2 :=
  ∑ j : Fin h, if j.1 < k then t j * U j else 0

lemma abs_prodSignK {h : ℕ} (k : ℕ) (ω : HelperRand h) (U : Fin h → ZMod 2) :
    |prodSignK k ω U| = 1 := by
  unfold prodSignK
  rw [Finset.abs_prod]
  refine Finset.prod_eq_one fun j _ => ?_
  split_ifs <;> simp

lemma prodSignK_congr_lt {h : ℕ} (k : ℕ) {ω₁ ω₂ : HelperRand h} (U : Fin h → ZMod 2)
    (heq : ∀ j : Fin h, j.1 < k → ω₁ j = ω₂ j) :
    prodSignK k ω₁ U = prodSignK k ω₂ U := by
  unfold prodSignK
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hjk : j.1 < k
  · simp [hjk, heq j hjk]
  · simp [hjk]

lemma zetaK_congr_lt {X : Type*} {h : ℕ} (k : ℕ) (α β : Fin h → (X → ZMod 2))
    {ω₁ ω₂ : HelperRand h} (U : Fin h → ZMod 2) (x : X)
    (heq : ∀ j : Fin h, j.1 < k → ω₁ j = ω₂ j) :
    zetaK k α β ω₁ U x = zetaK k α β ω₂ U x := by
  unfold zetaK
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hjk : j.1 < k
  · simp [hjk, heq j hjk]
  · simp [hjk]

lemma prodSignK_succ {h : ℕ} {k : ℕ} (hk : k < h) (ω : HelperRand h) (U : Fin h → ZMod 2) :
    prodSignK (k + 1) ω U =
      (if U ⟨k, hk⟩ = 1 then pairSign (ω ⟨k, hk⟩) else 1) * prodSignK k ω U := by
  unfold prodSignK
  have hsplit : ∀ j : Fin h,
      (if j.1 < k + 1 ∧ U j = 1 then pairSign (ω j) else 1) =
      (if j = ⟨k, hk⟩ ∧ U j = 1 then pairSign (ω j) else 1) *
      (if j.1 < k ∧ U j = 1 then pairSign (ω j) else 1) := by
    intro j
    by_cases hjk : j.1 < k
    · have hne : j ≠ ⟨k, hk⟩ := fun h => by subst h; simp at hjk
      have hlt1 : j.1 < k + 1 := by omega
      simp [hjk, hne, hlt1]
    · by_cases heq : j = ⟨k, hk⟩
      · subst heq; simp
      · have hnotlt : ¬ j.1 < k + 1 := by
          intro hlt; apply heq; exact Fin.ext (by dsimp; omega)
        simp [hjk, heq, hnotlt]
  simp_rw [hsplit, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single ⟨k, hk⟩]
  · simp
  · intro j _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma wtK_succ {h : ℕ} {k : ℕ} (hk : k < h) (U : Fin h → ZMod 2) :
    wtK (k + 1) U = wtK k U + if U ⟨k, hk⟩ ≠ 0 then 1 else 0 := by
  unfold wtK
  by_cases hUk : U ⟨k, hk⟩ = 0
  · simp only [hUk, ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlt, hne⟩
      refine ⟨?_, hne⟩
      by_contra hge
      have heq : j = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
      subst heq; exact hne hUk
    · rintro ⟨hlt, hne⟩; exact ⟨by omega, hne⟩
  · simp only [ne_eq, hUk, not_false_eq_true, ↓reduceIte]
    have hset : (Finset.univ.filter fun j : Fin h => j.1 < k + 1 ∧ U j ≠ 0) =
        insert ⟨k, hk⟩ (Finset.univ.filter fun j : Fin h => j.1 < k ∧ U j ≠ 0) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hlt, hne⟩
        by_cases hlt' : j.1 < k
        · right; exact ⟨hlt', hne⟩
        · left; exact Fin.ext (by dsimp; omega)
      · rintro (rfl | ⟨hlt', hne⟩)
        · exact ⟨by dsimp; omega, hUk⟩
        · exact ⟨by omega, hne⟩
    have hnot : (⟨k, hk⟩ : Fin h) ∉ Finset.univ.filter fun j : Fin h => j.1 < k ∧ U j ≠ 0 := by
      simp
    rw [hset, Finset.card_insert_of_notMem hnot]

lemma zetaK_succ {X : Type*} {h : ℕ} {k : ℕ} (hk : k < h) (α β : Fin h → (X → ZMod 2))
    (ω : HelperRand h) (U : Fin h → ZMod 2) (x : X) :
    zetaK (k + 1) α β ω U x =
      U ⟨k, hk⟩ * ((ω ⟨k, hk⟩).1 * α ⟨k, hk⟩ x + (ω ⟨k, hk⟩).2 * β ⟨k, hk⟩ x) +
      zetaK k α β ω U x := by
  unfold zetaK
  have hsplit : ∀ j : Fin h,
      (if j.1 < k + 1 then U j * ((ω j).1 * α j x + (ω j).2 * β j x) else 0) =
      (if j = ⟨k, hk⟩ then U j * ((ω j).1 * α j x + (ω j).2 * β j x) else 0) +
      (if j.1 < k then U j * ((ω j).1 * α j x + (ω j).2 * β j x) else 0) := by
    intro j
    by_cases hjk : j.1 < k
    · have hne : j ≠ ⟨k, hk⟩ := fun h => by subst h; simp at hjk
      have hlt1 : j.1 < k + 1 := by omega
      simp [hjk, hne, hlt1]
    · by_cases heq : j = ⟨k, hk⟩
      · subst heq; simp only [lt_self_iff_false, ↓reduceIte, add_zero]
        have : k < k + 1 := by omega
        simp [this]
      · have hnotlt : ¬ j.1 < k + 1 := fun hlt => heq (Fin.ext (by dsimp; omega))
        simp [hjk, heq, hnotlt]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1; simp

lemma dotK_succ {h : ℕ} {k : ℕ} (hk : k < h) (t U : Fin h → ZMod 2) :
    dotK (k + 1) t U = t ⟨k, hk⟩ * U ⟨k, hk⟩ + dotK k t U := by
  unfold dotK
  have hsplit : ∀ j : Fin h,
      (if j.1 < k + 1 then t j * U j else 0) =
      (if j = ⟨k, hk⟩ then t j * U j else 0) +
      (if j.1 < k then t j * U j else 0) := by
    intro j
    by_cases hjk : j.1 < k
    · have hne : j ≠ ⟨k, hk⟩ := fun h => by subst h; simp at hjk
      have hlt1 : j.1 < k + 1 := by omega
      simp [hjk, hne, hlt1]
    · by_cases heq : j = ⟨k, hk⟩
      · subst heq; simp only [lt_self_iff_false, ↓reduceIte, add_zero]
        have : k < k + 1 := by omega
        simp [this]
      · have hnotlt : ¬ j.1 < k + 1 := fun hlt => heq (Fin.ext (by dsimp; omega))
        simp [hjk, heq, hnotlt]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1; simp

lemma wtK_full {h : ℕ} (U : Fin h → ZMod 2) : wtK h U = wt U := by
  unfold wtK wt; congr 1; ext j; simp

lemma dotK_full {h : ℕ} (t U : Fin h → ZMod 2) : dotK h t U = dot t U := by
  unfold dotK dot; refine Finset.sum_congr rfl fun j _ => by simp [j.2]

lemma zetaK_mem_subspace {X : Type*} {h : ℕ} (W : Submodule (ZMod 2) (X → ZMod 2))
    (k : ℕ) {α β : Fin h → (X → ZMod 2)} (ω : HelperRand h) (U : Fin h → ZMod 2)
    (hmem : ∀ j : Fin h, j.1 < k → U j ≠ 0 → α j ∈ W ∧ β j ∈ W) :
    (fun x : X => zetaK k α β ω U x) ∈ W := by
  have heq : (fun x : X => zetaK k α β ω U x) =
      ∑ j : Fin h, if j.1 < k then (U j * (ω j).1) • α j + (U j * (ω j).2) • β j else 0 := by
    funext x; unfold zetaK
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · rfl
  rw [heq]
  refine W.sum_mem fun j _ => ?_
  by_cases hjk : j.1 < k
  · simp only [hjk, ↓reduceIte]
    by_cases hUj : U j = 0
    · simp [hUj]
    · rcases hmem j hjk hUj with ⟨hα, hβ⟩
      exact W.add_mem (W.smul_mem _ hα) (W.smul_mem _ hβ)
  · simp [hjk]

/-- **Master Modified Backward Expansion Theorem:**
For ANY `k ≤ h`, ANY flip vector `t : Fin h → ZMod 2`, ANY mask `m` supported on `< k`,
and ANY prefix signal `w : X → ZMod 2`, the sign `(-1)^{w(x) + m · g^{(t)}(x)}` equals
the exact average over `ω : HelperRand h` of the linear-map expansion with flip factor `(-1)^{t · U}`! -/
theorem master_backward_expansion {X : Type*} {h : ℕ}
    {u v : Fin h → (Fin h → ZMod 2)}
    (hu : ∀ j k : Fin h, j.1 ≤ k.1 → u j k = 0)
    (hv : ∀ j k : Fin h, j.1 ≤ k.1 → v j k = 0)
    (α β : Fin h → (X → ZMod 2)) (t : Fin h → ZMod 2) :
    ∀ (k : ℕ) (hk : k ≤ h) (m : Fin h → ZMod 2),
      (∀ j : Fin h, k ≤ j.1 → m j = 0) →
      ∀ (w : X → ZMod 2) (x : X),
        chi (w x + linComb m (gMod u v α β t) x) =
          ((4 : ℚ) ^ h)⁻¹ * ∑ ω : HelperRand h,
            (2 : ℚ) ^ (wtK k (stepMap u v ω k hk m)) *
            prodSignK k ω (stepMap u v ω k hk m) *
            chi (dotK k t (stepMap u v ω k hk m)) *
            chi (w x + zetaK k α β ω (stepMap u v ω k hk m) x) := by
  intro k
  induction k with
  | zero =>
      intro hk m hm w x
      have hm0 : m = 0 := by ext j; exact hm j (Nat.zero_le _)
      subst hm0
      simp only [linComb_zero, Pi.zero_apply, add_zero, stepMap, LinearMap.id_apply]
      have hwt0 : wtK 0 (0 : Fin h → ZMod 2) = 0 := by unfold wtK; simp
      have hps0 : ∀ ω, prodSignK 0 ω (0 : Fin h → ZMod 2) = 1 := fun ω => by unfold prodSignK; simp
      have hdot0 : dotK 0 t (0 : Fin h → ZMod 2) = 0 := by unfold dotK; simp
      have hzeta0 : ∀ ω, zetaK 0 α β ω (0 : Fin h → ZMod 2) x = 0 := fun ω => by unfold zetaK; simp
      simp_rw [hwt0, hps0, hdot0, hzeta0]
      simp only [pow_zero, one_mul, chi_zero, add_zero, Finset.sum_const, Finset.card_univ,
        card_helperRand, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hpos : ((4 : ℚ) ^ h) ≠ 0 := by positivity
      field_simp [hpos]
  | succ k ih =>
      intro hk m hm w x
      let idx : Fin h := ⟨k, hk⟩
      have hmk_cases := z2_eq_zero_or_one (m idx)
      rcases hmk_cases with hmk0 | hmk1
      · -- Case `m_k = 0`: gate `k` is skipped
        have hm' : ∀ j : Fin h, k ≤ j.1 → m j = 0 := by
          intro j hj
          by_cases hjeq : j = idx
          · subst hjeq; exact hmk0
          · have hne : j.1 ≠ k := fun h => hjeq (Fin.ext h)
            exact hm j (by omega)
        rw [ih (by omega) m hm' w x]
        congr 1
        refine Finset.sum_congr rfl fun ω _ => ?_
        have hsh : shearMap idx (zVec u v ω idx) m = m := by
          ext j; simp [shearMap, hmk0]
        have hstep : stepMap u v ω (k + 1) hk m = stepMap u v ω k (by omega) m := by
          simp only [stepMap, LinearMap.comp_apply, idx] at hsh ⊢
          rw [hsh]
        have hUk0 : stepMap u v ω k (by omega) m idx = 0 := by
          rw [stepMap_apply_ge hu hv ω k (by omega) m idx le_rfl]; exact hmk0
        rw [hstep, wtK_succ hk, prodSignK_succ hk, dotK_succ hk, zetaK_succ hk]
        simp [idx, hUk0]
      · -- Case `m_k = 1`: gate `k` is expanded via the 4-term identity
        let m0 : Fin h → ZMod 2 := Function.update m idx 0
        have hm0_supp : ∀ j : Fin h, k ≤ j.1 → m0 j = 0 := by
          intro j hj
          by_cases hjeq : j = idx
          · subst hjeq; simp [m0]
          · simp only [m0, Function.update_of_ne hjeq]
            have hne : j.1 ≠ k := fun h => hjeq (Fin.ext h)
            exact hm j (by omega)
        have hlin_split : linComb m (gMod u v α β t) x =
            gMod u v α β t idx x + linComb m0 (gMod u v α β t) x := by
          simp only [linComb_apply]
          have hterm : ∀ j : Fin h, m j * gMod u v α β t j x =
              (if j = idx then gMod u v α β t j x else 0) + m0 j * gMod u v α β t j x := by
            intro j
            by_cases hjeq : j = idx
            · subst hjeq; simp [m0, hmk1]
            · simp [m0, hjeq]
          simp_rw [hterm, Finset.sum_add_distrib]
          simp
        rw [hlin_split, gMod_spec hu hv α β t idx x]
        have hrearr : w x + (t idx + (α idx x + linComb (u idx) (gMod u v α β t) x) *
              (β idx x + linComb (v idx) (gMod u v α β t) x) + linComb m0 (gMod u v α β t) x) =
            (w x + t idx + linComb m0 (gMod u v α β t) x) +
            (α idx x + linComb (u idx) (gMod u v α β t) x) *
            (β idx x + linComb (v idx) (gMod u v α β t) x) := by ring
        rw [hrearr, chi_add, chi_mul_four_term, Finset.mul_sum, Finset.mul_sum]
        have hterm_p : ∀ p : BitPair,
            chi (w x + t idx + linComb m0 (gMod u v α β t) x) *
              ((1 / 2 : ℚ) * (pairSign p *
                chi (p.1 * (α idx x + linComb (u idx) (gMod u v α β t) x) +
                     p.2 * (β idx x + linComb (v idx) (gMod u v α β t) x)))) =
            (1 / 2 : ℚ) * chi (t idx) * pairSign p *
              chi ((w x + p.1 * α idx x + p.2 * β idx x) +
                   linComb (m0 + p.1 • u idx + p.2 • v idx) (gMod u v α β t) x) := by
          intro p
          have hlinp : linComb (m0 + p.1 • u idx + p.2 • v idx) (gMod u v α β t) x =
              linComb m0 (gMod u v α β t) x +
              p.1 * linComb (u idx) (gMod u v α β t) x +
              p.2 * linComb (v idx) (gMod u v α β t) x := by
            simp only [linComb_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
              Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
          rw [hlinp]
          have hadd : (w x + p.1 * α idx x + p.2 * β idx x) +
              (linComb m0 (gMod u v α β t) x + p.1 * linComb (u idx) (gMod u v α β t) x +
               p.2 * linComb (v idx) (gMod u v α β t) x) =
              (w x + linComb m0 (gMod u v α β t) x) +
              (p.1 * (α idx x + linComb (u idx) (gMod u v α β t) x) +
               p.2 * (β idx x + linComb (v idx) (gMod u v α β t) x)) := by ring
          rw [hadd, chi_add (w x + t idx), chi_add (w x) (t idx),
              chi_add (w x + linComb m0 (gMod u v α β t) x), chi_add (w x)]
          ring
        simp_rw [hterm_p]
        -- Apply IH to each of the 4 choices of `p : BitPair`
        have hmp_supp : ∀ p : BitPair, ∀ j : Fin h, k ≤ j.1 → (m0 + p.1 • u idx + p.2 • v idx) j = 0 := by
          intro p j hj
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hm0_supp j hj,
            hu idx j (by dsimp [idx]; omega), hv idx j (by dsimp [idx]; omega), mul_zero, add_zero]
        have hih_p : ∀ p : BitPair,
            chi ((w x + p.1 * α idx x + p.2 * β idx x) +
                 linComb (m0 + p.1 • u idx + p.2 • v idx) (gMod u v α β t) x) =
            ((4 : ℚ) ^ h)⁻¹ * ∑ ω : HelperRand h,
              (2 : ℚ) ^ (wtK k (stepMap u v ω k (by omega) (m0 + p.1 • u idx + p.2 • v idx))) *
              prodSignK k ω (stepMap u v ω k (by omega) (m0 + p.1 • u idx + p.2 • v idx)) *
              chi (dotK k t (stepMap u v ω k (by omega) (m0 + p.1 • u idx + p.2 • v idx))) *
              chi ((w x + p.1 * α idx x + p.2 * β idx x) +
                   zetaK k α β ω (stepMap u v ω k (by omega) (m0 + p.1 • u idx + p.2 • v idx)) x) := by
          intro p
          exact ih (by omega) (m0 + p.1 • u idx + p.2 • v idx) (hmp_supp p)
            (fun y => w y + p.1 * α idx y + p.2 * β idx y) x
        simp_rw [hih_p]
        -- Define the target summand `F ω` at `k + 1` and show `∑ p, ... = (1/4) * ∑ ω, ∑ p, F (update ω idx p)`
        let F : HelperRand h → ℚ := fun ω =>
          (2 : ℚ) ^ (wtK (k + 1) (stepMap u v ω (k + 1) hk m)) *
          prodSignK (k + 1) ω (stepMap u v ω (k + 1) hk m) *
          chi (dotK (k + 1) t (stepMap u v ω (k + 1) hk m)) *
          chi (w x + zetaK (k + 1) α β ω (stepMap u v ω (k + 1) hk m) x)
        change _ = ((4 : ℚ) ^ h)⁻¹ * ∑ ω : HelperRand h, F ω
        have hF_upd : ∀ (ω : HelperRand h) (p : BitPair),
            F (Function.update ω idx p) =
            2 * chi (t idx) * pairSign p *
              ((2 : ℚ) ^ (wtK k (stepMap u v ω k (by omega) (m0 + p.1 • u idx + p.2 • v idx))) *
              prodSignK k ω (stepMap u v ω k (by omega) (m0 + p.1 • u idx + p.2 • v idx)) *
              chi (dotK k t (stepMap u v ω k (by omega) (m0 + p.1 • u idx + p.2 • v idx))) *
              chi ((w x + p.1 * α idx x + p.2 * β idx x) +
                   zetaK k α β ω (stepMap u v ω k (by omega) (m0 + p.1 • u idx + p.2 • v idx)) x)) := by
          intro ω p
          let ω' := Function.update ω idx p
          have hω'_lt : ∀ j : Fin h, j.1 < k → ω' j = ω j := fun j hj =>
            Function.update_of_ne (show j ≠ idx from fun heq => by subst heq; simp [idx] at hj) p ω
          have hω'_idx : ω' idx = p := Function.update_self idx p ω
          have hstep_k : stepMap u v ω' k (by omega) = stepMap u v ω k (by omega) :=
            stepMap_congr_lt ω' ω k (by omega) hω'_lt
          set m_sh := shearMap idx (zVec u v ω' idx) m
          have hm_sh_eq : m_sh = m0 + p.1 • u idx + p.2 • v idx + unitVec idx := by
            ext j
            simp only [m_sh, shearMap, LinearMap.coe_mk, AddHom.coe_mk, zVec, hω'_idx, hmk1, one_smul,
              Pi.add_apply, Pi.smul_apply, smul_eq_mul, m0, unitVec]
            by_cases hjeq : j = idx
            · subst hjeq; simp [hmk1, hu idx idx le_rfl, hv idx idx le_rfl]
            · simp [Function.update_of_ne hjeq, Pi.single_eq_of_ne hjeq]; ring
          -- Note `stepMap k` leaves `unitVec idx` unchanged and acts only on coordinates `< k`
          have hstep_unit : stepMap u v ω k (by omega) (unitVec idx) = unitVec idx := by
            have hstep_id : ∀ (r : ℕ) (hr : r ≤ h), r ≤ k →
                stepMap u v ω r hr (unitVec idx) = unitVec idx := by
              intro r hr hrk
              induction r with
              | zero => rfl
              | succ r ihr =>
                  simp only [stepMap, LinearMap.comp_apply]
                  have h0 : unitVec idx ⟨r, hr⟩ = 0 := by
                    simp [unitVec, Pi.single_eq_of_ne (show (⟨r, hr⟩ : Fin h) ≠ idx from
                      fun heq => by have := congrArg Fin.val heq; dsimp [idx] at this; omega)]
                  have hsh0 : shearMap ⟨r, hr⟩ (zVec u v ω ⟨r, hr⟩) (unitVec idx) = unitVec idx := by
                    ext j; simp [shearMap, h0]
                  rw [hsh0]; exact ihr (by omega) (by omega)
            exact hstep_id k (by omega) le_rfl
          set U0 := stepMap u v ω k (by omega) (m0 + p.1 • u idx + p.2 • v idx)
          have hU_eq : stepMap u v ω' (k + 1) hk m = U0 + unitVec idx := by
            change stepMap u v ω' k (by omega) m_sh = U0 + unitVec idx
            rw [hstep_k, hm_sh_eq, map_add, hstep_unit]
          have hU_lt : ∀ j : Fin h, j.1 < k → (U0 + unitVec idx) j = U0 j := by
            intro j hj
            have hne : j ≠ idx := fun heq => by subst heq; simp [idx] at hj
            simp [unitVec, Pi.single_eq_of_ne hne]
          have hU_idx : (U0 + unitVec idx) idx = 1 := by
            have hU0k : U0 idx = 0 := by
              dsimp only [U0]
              rw [stepMap_apply_ge hu hv ω k (by omega) _ idx le_rfl]
              exact hmp_supp p idx le_rfl
            simp [unitVec, hU0k]
          dsimp only [F]
          change _ = _
          rw [show Function.update ω idx p = ω' from rfl, hU_eq]
          rw [wtK_succ hk, prodSignK_succ hk, dotK_succ hk, zetaK_succ hk]
          have hwtK_eq : wtK k (U0 + unitVec idx) = wtK k U0 := by
            unfold wtK; congr 1; ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor <;> rintro ⟨hlt, hne⟩ <;> refine ⟨hlt, ?_⟩
            · rwa [← hU_lt j hlt]
            · rwa [hU_lt j hlt]
          have hpsK_eq : prodSignK k ω' (U0 + unitVec idx) = prodSignK k ω U0 := by
            rw [prodSignK_congr_lt k _ hω'_lt]
            unfold prodSignK; refine Finset.prod_congr rfl fun j _ => ?_
            by_cases hlt : j.1 < k
            · simp [hlt, hU_lt j hlt]
            · simp [hlt]
          have hdotK_eq : dotK k t (U0 + unitVec idx) = dotK k t U0 := by
            unfold dotK; refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hlt : j.1 < k
            · simp [hlt, hU_lt j hlt]
            · simp [hlt]
          have hzetaK_eq : zetaK k α β ω' (U0 + unitVec idx) x = zetaK k α β ω U0 x := by
            rw [zetaK_congr_lt k α β _ x hω'_lt]
            unfold zetaK; refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hlt : j.1 < k
            · simp [hlt, hU_lt j hlt]
            · simp [hlt]
          rw [hwtK_eq, hpsK_eq, hdotK_eq, hzetaK_eq]
          change (2 : ℚ) ^ (wtK k U0 + if (U0 + unitVec idx) idx ≠ 0 then 1 else 0) *
            ((if (U0 + unitVec idx) idx = 1 then pairSign (ω' idx) else 1) * prodSignK k ω U0) *
            chi (t idx * (U0 + unitVec idx) idx + dotK k t U0) *
            chi (w x + ((U0 + unitVec idx) idx *
              ((ω' idx).1 * α idx x + (ω' idx).2 * β idx x) + zetaK k α β ω U0 x)) = _
          rw [hU_idx, hω'_idx]
          simp only [ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte, mul_one, one_mul, pow_succ]
          rw [chi_add (t idx)]
          have hwadd : w x + (p.1 * α idx x + p.2 * β idx x + zetaK k α β ω U0 x) =
              (w x + p.1 * α idx x + p.2 * β idx x) + zetaK k α β ω U0 x := by ring
          rw [hwadd]; ring
        -- Combine using `sum_update_helperRand`
        have hcomb : ∑ p : BitPair,
            (1 / 2 : ℚ) * chi (t idx) * pairSign p *
              (((4 : ℚ) ^ h)⁻¹ * ∑ ω : HelperRand h,
                (2 : ℚ) ^ (wtK k (stepMap u v ω k (by omega) (m0 + p.1 • u idx + p.2 • v idx))) *
                prodSignK k ω (stepMap u v ω k (by omega) (m0 + p.1 • u idx + p.2 • v idx)) *
                chi (dotK k t (stepMap u v ω k (by omega) (m0 + p.1 • u idx + p.2 • v idx))) *
                chi ((w x + p.1 * α idx x + p.2 * β idx x) +
                     zetaK k α β ω (stepMap u v ω k (by omega) (m0 + p.1 • u idx + p.2 • v idx)) x)) =
            ((4 : ℚ) ^ h)⁻¹ * (1 / 4 : ℚ) *
              ∑ ω : HelperRand h, ∑ p : BitPair, F (Function.update ω idx p) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [hF_upd ω p]; ring
        rw [hcomb, sum_update_helperRand idx F]; ring

/-- Specialized full-`h` expansion at `k = h`, directly yielding the sign identity for any
terminal-plus-helper expression under helper flips `t`! -/
theorem terminal_modified_expansion {X : Type*} {h : ℕ}
    {u v : Fin h → (Fin h → ZMod 2)}
    (hu : ∀ j k : Fin h, j.1 ≤ k.1 → u j k = 0)
    (hv : ∀ j k : Fin h, j.1 ≤ k.1 → v j k = 0)
    (α β : Fin h → (X → ZMod 2))
    (γ αT βT : X → ZMod 2) (c uT vT t : Fin h → ZMod 2) (x : X) :
    chi (γ x + linComb c (gMod u v α β t) x +
        (αT x + linComb uT (gMod u v α β t) x) * (βT x + linComb vT (gMod u v α β t) x)) =
      (2 : ℚ) * ((4 : ℚ) ^ (h + 1))⁻¹ *
        ∑ pT : BitPair, ∑ ω : HelperRand h,
          let m0 := c + pT.1 • uT + pT.2 • vT
          let U := usedMap u v ω m0
          (2 : ℚ) ^ (wt U) * pairSign pT * prodSignK h ω U * chi (dot t U) *
            chi (γ x + pT.1 * αT x + pT.2 * βT x + zetaK h α β ω U x) := by
  rw [chi_add, chi_mul_four_term, Finset.mul_sum, Finset.mul_sum]
  have hstep : ∀ pT : BitPair,
      chi (γ x + linComb c (gMod u v α β t) x) *
        ((1 / 2 : ℚ) * (pairSign pT *
          chi (pT.1 * (αT x + linComb uT (gMod u v α β t) x) +
               pT.2 * (βT x + linComb vT (gMod u v α β t) x)))) =
      (1 / 2 : ℚ) * pairSign pT *
        chi ((γ x + pT.1 * αT x + pT.2 * βT x) +
             linComb (c + pT.1 • uT + pT.2 • vT) (gMod u v α β t) x) := by
    intro pT
    have hlin : linComb (c + pT.1 • uT + pT.2 • vT) (gMod u v α β t) x =
        linComb c (gMod u v α β t) x +
        pT.1 * linComb uT (gMod u v α β t) x +
        pT.2 * linComb vT (gMod u v α β t) x := by
      simp only [linComb_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [hlin]
    have hadd : (γ x + pT.1 * αT x + pT.2 * βT x) +
        (linComb c (gMod u v α β t) x + pT.1 * linComb uT (gMod u v α β t) x +
         pT.2 * linComb vT (gMod u v α β t) x) =
        (γ x + linComb c (gMod u v α β t) x) +
        (pT.1 * (αT x + linComb uT (gMod u v α β t) x) +
         pT.2 * (βT x + linComb vT (gMod u v α β t) x)) := by ring
    rw [hadd, chi_add (γ x + linComb c (gMod u v α β t) x)]; ring
  simp_rw [hstep]
  have hexp : ∀ pT : BitPair,
      chi ((γ x + pT.1 * αT x + pT.2 * βT x) +
           linComb (c + pT.1 • uT + pT.2 • vT) (gMod u v α β t) x) =
      ((4 : ℚ) ^ h)⁻¹ * ∑ ω : HelperRand h,
        (2 : ℚ) ^ (wt (usedMap u v ω (c + pT.1 • uT + pT.2 • vT))) *
        prodSignK h ω (usedMap u v ω (c + pT.1 • uT + pT.2 • vT)) *
        chi (dot t (usedMap u v ω (c + pT.1 • uT + pT.2 • vT))) *
        chi ((γ x + pT.1 * αT x + pT.2 * βT x) +
             zetaK h α β ω (usedMap u v ω (c + pT.1 • uT + pT.2 • vT)) x) := by
    intro pT
    have hexp0 := master_backward_expansion hu hv α β t h le_rfl (c + pT.1 • uT + pT.2 • vT)
      (fun j hj => absurd j.2 (by omega))
      (fun y => γ y + pT.1 * αT y + pT.2 * βT y) x
    simpa only [wtK_full, dotK_full, usedMap] using hexp0
  simp_rw [hexp]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun pT _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have h4 : ((4 : ℚ) ^ (h + 1))⁻¹ = ((4 : ℚ) ^ h)⁻¹ * (1 / 4 : ℚ) := by
    rw [pow_succ, mul_inv]; ring
  rw [h4]; ring

/-- Joint backward expansion of the product `φ^{(t)}_1(x) * φ^{(t)}_2(x)` using independent
terminal bits `(pT₁, pT₂)` and ONE shared helper random vector `ω : HelperRand h`!
Crucially, by linearity of `usedMap u v ω`, the joint used mask is literally `U₁ + U₂ = Y₁ + Y₂`! -/
theorem pair_modified_expansion {X : Type*} {h : ℕ}
    {u v : Fin h → (Fin h → ZMod 2)}
    (hu : ∀ j k : Fin h, j.1 ≤ k.1 → u j k = 0)
    (hv : ∀ j k : Fin h, j.1 ≤ k.1 → v j k = 0)
    (α β : Fin h → (X → ZMod 2))
    (γ₁ αT₁ βT₁ γ₂ αT₂ βT₂ : X → ZMod 2)
    (c₁ uT₁ vT₁ c₂ uT₂ vT₂ t : Fin h → ZMod 2) (x : X) :
    chi (γ₁ x + linComb c₁ (gMod u v α β t) x +
         (αT₁ x + linComb uT₁ (gMod u v α β t) x) * (βT₁ x + linComb vT₁ (gMod u v α β t) x)) *
    chi (γ₂ x + linComb c₂ (gMod u v α β t) x +
         (αT₂ x + linComb uT₂ (gMod u v α β t) x) * (βT₂ x + linComb vT₂ (gMod u v α β t) x)) =
      (4 : ℚ) * ((4 : ℚ) ^ (h + 2))⁻¹ *
        ∑ pT₁ : BitPair, ∑ pT₂ : BitPair, ∑ ω : HelperRand h,
          let U₁ := usedMap u v ω (c₁ + pT₁.1 • uT₁ + pT₁.2 • vT₁)
          let U₂ := usedMap u v ω (c₂ + pT₂.1 • uT₂ + pT₂.2 • vT₂)
          (2 : ℚ) ^ (wt (U₁ + U₂)) * pairSign pT₁ * pairSign pT₂ *
            prodSignK h ω (U₁ + U₂) * chi (dot t (U₁ + U₂)) *
            chi (γ₁ x + γ₂ x + pT₁.1 * αT₁ x + pT₁.2 * βT₁ x +
                 pT₂.1 * αT₂ x + pT₂.2 * βT₂ x + zetaK h α β ω (U₁ + U₂) x) := by
  rw [← chi_add]
  have hrearr :
      (γ₁ x + linComb c₁ (gMod u v α β t) x +
        (αT₁ x + linComb uT₁ (gMod u v α β t) x) * (βT₁ x + linComb vT₁ (gMod u v α β t) x)) +
      (γ₂ x + linComb c₂ (gMod u v α β t) x +
        (αT₂ x + linComb uT₂ (gMod u v α β t) x) * (βT₂ x + linComb vT₂ (gMod u v α β t) x)) =
      (γ₁ x + γ₂ x + linComb (c₁ + c₂) (gMod u v α β t) x) +
      (αT₁ x + linComb uT₁ (gMod u v α β t) x) * (βT₁ x + linComb vT₁ (gMod u v α β t) x) +
      (αT₂ x + linComb uT₂ (gMod u v α β t) x) * (βT₂ x + linComb vT₂ (gMod u v α β t) x) := by
    rw [linComb_add]; simp only [Pi.add_apply]; ring
  rw [hrearr, chi_add, chi_add, chi_mul_four_term, chi_mul_four_term]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  have hstep : ∀ pT₁ : BitPair,
      chi (γ₁ x + γ₂ x + linComb (c₁ + c₂) (gMod u v α β t) x) *
        ((1 / 2 : ℚ) * (pairSign pT₁ *
          chi (pT₁.1 * (αT₁ x + linComb uT₁ (gMod u v α β t) x) +
               pT₁.2 * (βT₁ x + linComb vT₁ (gMod u v α β t) x)))) *
        ((1 / 2 : ℚ) * ∑ pT₂ : BitPair, pairSign pT₂ *
          chi (pT₂.1 * (αT₂ x + linComb uT₂ (gMod u v α β t) x) +
               pT₂.2 * (βT₂ x + linComb vT₂ (gMod u v α β t) x))) =
      ∑ pT₂ : BitPair,
        (1 / 4 : ℚ) * pairSign pT₁ * pairSign pT₂ *
          chi ((γ₁ x + γ₂ x + pT₁.1 * αT₁ x + pT₁.2 * βT₁ x + pT₂.1 * αT₂ x + pT₂.2 * βT₂ x) +
               linComb ((c₁ + pT₁.1 • uT₁ + pT₁.2 • vT₁) + (c₂ + pT₂.1 • uT₂ + pT₂.2 • vT₂))
                 (gMod u v α β t) x) := by
    intro pT₁
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun pT₂ _ => ?_
    have hlin : linComb ((c₁ + pT₁.1 • uT₁ + pT₁.2 • vT₁) + (c₂ + pT₂.1 • uT₂ + pT₂.2 • vT₂))
        (gMod u v α β t) x =
        linComb (c₁ + c₂) (gMod u v α β t) x +
        pT₁.1 * linComb uT₁ (gMod u v α β t) x + pT₁.2 * linComb vT₁ (gMod u v α β t) x +
        pT₂.1 * linComb uT₂ (gMod u v α β t) x + pT₂.2 * linComb vT₂ (gMod u v α β t) x := by
      simp only [linComb_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]; ring
    rw [hlin]
    have hadd : (γ₁ x + γ₂ x + pT₁.1 * αT₁ x + pT₁.2 * βT₁ x + pT₂.1 * αT₂ x + pT₂.2 * βT₂ x) +
        (linComb (c₁ + c₂) (gMod u v α β t) x +
         pT₁.1 * linComb uT₁ (gMod u v α β t) x + pT₁.2 * linComb vT₁ (gMod u v α β t) x +
         pT₂.1 * linComb uT₂ (gMod u v α β t) x + pT₂.2 * linComb vT₂ (gMod u v α β t) x) =
        (γ₁ x + γ₂ x + linComb (c₁ + c₂) (gMod u v α β t) x) +
        (pT₁.1 * (αT₁ x + linComb uT₁ (gMod u v α β t) x) +
         pT₁.2 * (βT₁ x + linComb vT₁ (gMod u v α β t) x)) +
        (pT₂.1 * (αT₂ x + linComb uT₂ (gMod u v α β t) x) +
         pT₂.2 * (βT₂ x + linComb vT₂ (gMod u v α β t) x)) := by ring
    rw [hadd, chi_add (γ₁ x + γ₂ x + linComb (c₁ + c₂) (gMod u v α β t) x + _),
        chi_add (γ₁ x + γ₂ x + linComb (c₁ + c₂) (gMod u v α β t) x)]; ring
  simp_rw [hstep]
  have hexp : ∀ pT₁ pT₂ : BitPair,
      chi ((γ₁ x + γ₂ x + pT₁.1 * αT₁ x + pT₁.2 * βT₁ x + pT₂.1 * αT₂ x + pT₂.2 * βT₂ x) +
           linComb ((c₁ + pT₁.1 • uT₁ + pT₁.2 • vT₁) + (c₂ + pT₂.1 • uT₂ + pT₂.2 • vT₂))
             (gMod u v α β t) x) =
      ((4 : ℚ) ^ h)⁻¹ * ∑ ω : HelperRand h,
        let U₁ := usedMap u v ω (c₁ + pT₁.1 • uT₁ + pT₁.2 • vT₁)
        let U₂ := usedMap u v ω (c₂ + pT₂.1 • uT₂ + pT₂.2 • vT₂)
        (2 : ℚ) ^ (wt (U₁ + U₂)) * prodSignK h ω (U₁ + U₂) * chi (dot t (U₁ + U₂)) *
          chi ((γ₁ x + γ₂ x + pT₁.1 * αT₁ x + pT₁.2 * βT₁ x + pT₂.1 * αT₂ x + pT₂.2 * βT₂ x) +
               zetaK h α β ω (U₁ + U₂) x) := by
    intro pT₁ pT₂
    have hexp0 := master_backward_expansion hu hv α β t h le_rfl
      ((c₁ + pT₁.1 • uT₁ + pT₁.2 • vT₁) + (c₂ + pT₂.1 • uT₂ + pT₂.2 • vT₂))
      (fun j hj => absurd j.2 (by omega))
      (fun y => γ₁ y + γ₂ y + pT₁.1 * αT₁ y + pT₁.2 * βT₁ y + pT₂.1 * αT₂ y + pT₂.2 * βT₂ y) x
    rw [hexp0]
    congr 1
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hU : stepMap u v ω h le_rfl
        ((c₁ + pT₁.1 • uT₁ + pT₁.2 • vT₁) + (c₂ + pT₂.1 • uT₂ + pT₂.2 • vT₂)) =
        usedMap u v ω (c₁ + pT₁.1 • uT₁ + pT₁.2 • vT₁) +
        usedMap u v ω (c₂ + pT₂.1 • uT₂ + pT₂.2 • vT₂) :=
      map_add (usedMap u v ω) _ _
    simp only [wtK_full, dotK_full, hU]
  simp_rw [hexp]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun pT₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun pT₂ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have h4 : ((4 : ℚ) ^ (h + 2))⁻¹ = ((4 : ℚ) ^ h)⁻¹ * (1 / 16 : ℚ) := by
    rw [pow_add, mul_inv]; norm_num
  rw [h4]; ring

end Section3BackwardExpansion

/-! ## Section 4: Key Count (`p(y) = 2^{-r_y}`), Rank Bound (`r ≤ 3`), & Single-Expression Classification -/

section Section4KeyCountAndClassify

open scoped Classical

/-- Randomness for one expression: terminal bit-pair plus `h` helper bit-pairs. -/
abbrev ExprRand (h : ℕ) := BitPair × HelperRand h

lemma card_exprRand (h : ℕ) : Fintype.card (ExprRand h) = 4 ^ (h + 1) := by
  simp [ExprRand, pow_succ, mul_comm]

/-- Missing helper mask `Y = 1 + U` for one expression. -/
def missMask {h : ℕ} (u v : Fin h → (Fin h → ZMod 2)) (c uT vT : Fin h → ZMod 2)
    (ξ : ExprRand h) : Fin h → ZMod 2 :=
  allOnes h + usedMap u v ξ.2 (c + ξ.1.1 • uT + ξ.1.2 • vT)

/-- Exact probability `p(y) = P(Y = y)` over uniform `ξ : ExprRand h`. -/
def missProb {h : ℕ} (u v : Fin h → (Fin h → ZMod 2)) (c uT vT : Fin h → ZMod 2)
    (y : Fin h → ZMod 2) : ℚ :=
  ((Finset.univ.filter fun ξ : ExprRand h => missMask u v c uT vT ξ = y).card : ℚ) /
    ((4 : ℚ) ^ (h + 1))

lemma missProb_nonneg {h : ℕ} (u v : Fin h → (Fin h → ZMod 2)) (c uT vT y : Fin h → ZMod 2) :
    0 ≤ missProb u v c uT vT y := by
  unfold missProb; positivity

lemma expect_missMask {h : ℕ} (u v : Fin h → (Fin h → ZMod 2)) (c uT vT : Fin h → ZMod 2)
    (f : (Fin h → ZMod 2) → ℚ) :
    ((4 : ℚ) ^ (h + 1))⁻¹ * ∑ ξ : ExprRand h, f (missMask u v c uT vT ξ) =
      ∑ y : Fin h → ZMod 2, missProb u v c uT vT y * f y := by
  have hpart : ∑ ξ : ExprRand h, f (missMask u v c uT vT ξ) =
      ∑ y : Fin h → ZMod 2,
        ((Finset.univ.filter fun ξ : ExprRand h => missMask u v c uT vT ξ = y).card : ℚ) * f y := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := missMask u v c uT vT) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hcongr : ∑ x ∈ Finset.univ.filter (fun ξ : ExprRand h => missMask u v c uT vT ξ = y),
        f (missMask u v c uT vT x) =
        ∑ _x ∈ Finset.univ.filter (fun ξ : ExprRand h => missMask u v c uT vT ξ = y), f y :=
      Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hpart, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold missProb; ring

lemma sum_missProb_eq_one {h : ℕ} (u v : Fin h → (Fin h → ZMod 2)) (c uT vT : Fin h → ZMod 2) :
    ∑ y : Fin h → ZMod 2, missProb u v c uT vT y = 1 := by
  have h1 := expect_missMask u v c uT vT (fun _ => (1 : ℚ))
  simp only [mul_one, Finset.sum_const, Finset.card_univ, card_exprRand, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat] at h1
  have hpos : ((4 : ℚ) ^ (h + 1)) ≠ 0 := by positivity
  rw [← h1]; field_simp [hpos]

/-- Column linear map `M_y` deleting helper columns at gates `j` with `y j ≠ 0`. -/
def colMap {h : ℕ} (u v : Fin h → (Fin h → ZMod 2)) (uT vT y : Fin h → ZMod 2) :
    ExprRand h →ₗ[ZMod 2] (Fin h → ZMod 2) where
  toFun ξ := ξ.1.1 • uT + ξ.1.2 • vT +
    ∑ j : Fin h, if y j = 0 then (ξ.2 j).1 • u j + (ξ.2 j).2 • v j else 0
  map_add' ξ₁ ξ₂ := by
    ext k
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, apply_ite (fun f : Fin h → ZMod 2 => f k), Pi.zero_apply]
    have hsum : (∑ j : Fin h,
        if y j = 0 then ((ξ₁.2 j).1 + (ξ₂.2 j).1) * u j k + ((ξ₁.2 j).2 + (ξ₂.2 j).2) * v j k else 0) =
        (∑ j : Fin h, if y j = 0 then (ξ₁.2 j).1 * u j k + (ξ₁.2 j).2 * v j k else 0) +
        (∑ j : Fin h, if y j = 0 then (ξ₂.2 j).1 * u j k + (ξ₂.2 j).2 * v j k else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hsum]; ring
  map_smul' r ξ := by
    ext k
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      RingHom.id_apply, Finset.sum_apply, apply_ite (fun f : Fin h → ZMod 2 => f k), Pi.zero_apply]
    have hsum : (∑ j : Fin h,
        if y j = 0 then r * (ξ.2 j).1 * u j k + r * (ξ.2 j).2 * v j k else 0) =
        r * ∑ j : Fin h, if y j = 0 then (ξ.2 j).1 * u j k + (ξ.2 j).2 * v j k else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hsum]; ring

/-- Binary rank `r_y = rank(M_y)` after deleting columns at missed gates `y`. -/
noncomputable def colRank {h : ℕ} (u v : Fin h → (Fin h → ZMod 2)) (uT vT y : Fin h → ZMod 2) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.range (colMap u v uT vT y))

/-- Exact affine fixed-point identity for `stepMap`: `U = m + ∑_{j < k} U_j • z_j`. -/
private lemma stepMap_fixed_point {h : ℕ} {u v : Fin h → (Fin h → ZMod 2)}
    (hu : ∀ j k : Fin h, j.1 ≤ k.1 → u j k = 0)
    (hv : ∀ j k : Fin h, j.1 ≤ k.1 → v j k = 0)
    (ω : HelperRand h) :
    ∀ (k : ℕ) (hk : k ≤ h) (m : Fin h → ZMod 2),
      stepMap u v ω k hk m =
        m + ∑ j : Fin h, if j.1 < k then (stepMap u v ω k hk m j) • zVec u v ω j else 0 := by
  intro k
  induction k with
  | zero => intro _ m; simp [stepMap]
  | succ k ih =>
      intro hk m
      let idx : Fin h := ⟨k, hk⟩
      set m' := shearMap idx (zVec u v ω idx) m
      have hU : stepMap u v ω (k + 1) hk m = stepMap u v ω k (by omega) m' := rfl
      have hUk : stepMap u v ω (k + 1) hk m idx = m idx := by
        rw [hU, stepMap_apply_ge hu hv ω k (by omega) m' idx le_rfl]
        simp [m', shearMap, zVec_tri hu hv ω idx idx le_rfl]
      conv_lhs => rw [hU, ih (by omega) m']
      have hm'eq : m' = m + m idx • zVec u v ω idx := rfl
      conv_lhs => rw [hm'eq, add_assoc]
      congr 1
      have hsplit : ∀ j : Fin h,
          (if j.1 < k + 1 then (stepMap u v ω k (by omega) m' j) • zVec u v ω j else 0) =
          (if j = idx then (stepMap u v ω k (by omega) m' j) • zVec u v ω j else 0) +
          (if j.1 < k then (stepMap u v ω k (by omega) m' j) • zVec u v ω j else 0) := by
        intro j
        by_cases hjk : j.1 < k
        · have hne : j ≠ idx := fun h => by subst h; simp [idx] at hjk
          have hlt1 : j.1 < k + 1 := by omega
          simp [hjk, hne, hlt1]
        · by_cases heq : j = idx
          · subst heq
            have hlt1 : k < k + 1 := by omega
            simp [idx, hlt1]
          · have hnotlt : ¬ j.1 < k + 1 := fun hlt => heq (Fin.ext (by dsimp [idx]; omega))
            rw [ite_eq_right_iff.mpr (fun h => absurd h hnotlt),
                ite_eq_right_iff.mpr (fun h => absurd h heq),
                ite_eq_right_iff.mpr (fun h => absurd h hjk), zero_add]
      have hsum_split : (∑ j : Fin h, if j.1 < k + 1 then (stepMap u v ω (k + 1) hk m j) • zVec u v ω j else 0) =
          (∑ j : Fin h, if j = idx then (stepMap u v ω k (by omega) m' j) • zVec u v ω j else 0) +
          (∑ j : Fin h, if j.1 < k then (stepMap u v ω k (by omega) m' j) • zVec u v ω j else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => hsplit j
      rw [hsum_split]
      congr 1
      symm
      rw [Finset.sum_eq_single idx]
      · simp only [↓reduceIte]; rw [← hU, hUk]
      · intro j _ hne; simp [hne]
      · intro habs; exact absurd (Finset.mem_univ idx) habs

/-- **Key Count Affine Characterization:** `Y(ξ) = y ↔ M_y(ξ) = y + (1 + c)`. -/
theorem missMask_eq_iff {h : ℕ} {u v : Fin h → (Fin h → ZMod 2)}
    (hu : ∀ j k : Fin h, j.1 ≤ k.1 → u j k = 0)
    (hv : ∀ j k : Fin h, j.1 ≤ k.1 → v j k = 0)
    (c uT vT y : Fin h → ZMod 2) (ξ : ExprRand h) :
    missMask u v c uT vT ξ = y ↔ colMap u v uT vT y ξ = y + (allOnes h + c) := by
  let m : Fin h → ZMod 2 := c + ξ.1.1 • uT + ξ.1.2 • vT
  let U : Fin h → ZMod 2 := usedMap u v ξ.2 m
  let u_vec : Fin h → ZMod 2 := allOnes h + y
  have hfix : U = m + ∑ j : Fin h, (U j) • zVec u v ξ.2 j := by
    have h0 := stepMap_fixed_point hu hv ξ.2 h le_rfl m
    change stepMap u v ξ.2 h le_rfl m = m + ∑ j : Fin h, (stepMap u v ξ.2 h le_rfl m j) • zVec u v ξ.2 j
    simpa only [Fin.is_lt, ↓reduceIte] using h0
  have hcol_eq : colMap u v uT vT y ξ = y + (allOnes h + c) ↔
      u_vec = m + ∑ j : Fin h, (u_vec j) • zVec u v ξ.2 j := by
    have hsum_eq : (∑ j : Fin h, if y j = 0 then (ξ.2 j).1 • u j + (ξ.2 j).2 • v j else 0) =
        ∑ j : Fin h, (u_vec j) • zVec u v ξ.2 j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases z2_eq_zero_or_one (y j) with hy | hy
      · simp [u_vec, allOnes, hy, zVec]
      · have h1 : (1 : ZMod 2) + 1 = 0 := by decide
        have hne : (1 : ZMod 2) ≠ 0 := by decide
        simp [u_vec, allOnes, hy, h1, hne]
    constructor
    · intro hEq
      ext k
      have hk := congrFun hEq k
      simp only [colMap, LinearMap.coe_mk, AddHom.coe_mk, hsum_eq, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, allOnes] at hk
      simp only [u_vec, m, allOnes, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc (1 : ZMod 2) + y k
          = (y k + (1 + c k)) + c k := by ring_nf; simp [z2_two_eq_zero]
        _ = (ξ.1.1 * uT k + ξ.1.2 * vT k + (∑ j, u_vec j • zVec u v ξ.2 j) k) + c k := by rw [← hk]
        _ = c k + ξ.1.1 * uT k + ξ.1.2 * vT k + (∑ j, u_vec j • zVec u v ξ.2 j) k := by ring
    · intro hEq
      ext k
      have hk := congrFun hEq k
      simp only [u_vec, m, allOnes, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
      simp only [colMap, LinearMap.coe_mk, AddHom.coe_mk, hsum_eq, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, allOnes]
      have hhk : c k + ξ.1.1 * uT k + ξ.1.2 * vT k + (∑ j, u_vec j • zVec u v ξ.2 j) k = 1 + y k :=
        hk.symm
      calc ξ.1.1 * uT k + ξ.1.2 * vT k + (∑ j, u_vec j • zVec u v ξ.2 j) k
          = (c k + ξ.1.1 * uT k + ξ.1.2 * vT k + (∑ j, u_vec j • zVec u v ξ.2 j) k) + c k := by
              ring_nf; simp [z2_two_eq_zero]
        _ = (1 + y k) + c k := by rw [hhk]
        _ = y k + (1 + c k) := by ring
  have hmiss_iff : missMask u v c uT vT ξ = y ↔ U = u_vec := by
    constructor
    · intro hEq; ext k
      have hk := congrFun hEq k
      simp only [missMask, allOnes, Pi.add_apply] at hk
      simp only [U, u_vec, allOnes, Pi.add_apply, m] at hk ⊢
      calc usedMap u v ξ.2 (c + ξ.1.1 • uT + ξ.1.2 • vT) k
          = 1 + (1 + usedMap u v ξ.2 (c + ξ.1.1 • uT + ξ.1.2 • vT) k) := by
              rw [← add_assoc, z2_add_self, zero_add]
        _ = 1 + y k := by rw [hk]
    · intro hEq; ext k
      have hk := congrFun hEq k
      simp only [U, u_vec, allOnes, Pi.add_apply, m] at hk
      simp only [missMask, allOnes, Pi.add_apply]
      rw [hk, ← add_assoc, z2_add_self, zero_add]
  rw [hmiss_iff, hcol_eq]
  constructor
  · intro hUu; rw [← hUu]; exact hfix
  · intro hEq
    -- Downward induction on `d = h - 1 - j` using strict triangularity
    have hdown : ∀ r : ℕ, ∀ j : Fin h, h ≤ j.1 + r → U j = u_vec j := by
      intro r
      induction r with
      | zero => intro j hj; omega
      | succ r ih =>
          intro j hj
          have h1 := congrFun hfix j
          have h2 := congrFun hEq j
          simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
          rw [h1, h2]; congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hij : i.1 ≤ j.1
          · rw [zVec_tri hu hv ξ.2 i j hij, mul_zero, mul_zero]
          · rw [ih i (by omega)]
    ext j; exact hdown h j (by omega)

/-- **Key Count Probability Formula:**
`p(y) = 2^{-r_y}` if `y + (1 + c) ∈ range M_y`, else `0`. -/
theorem missProb_eq {h : ℕ} {u v : Fin h → (Fin h → ZMod 2)}
    (hu : ∀ j k : Fin h, j.1 ≤ k.1 → u j k = 0)
    (hv : ∀ j k : Fin h, j.1 ≤ k.1 → v j k = 0)
    (c uT vT y : Fin h → ZMod 2) :
    missProb u v c uT vT y =
      if y + (allOnes h + c) ∈ LinearMap.range (colMap u v uT vT y)
      then ((2 : ℚ) ^ (colRank u v uT vT y))⁻¹
      else 0 := by
  unfold missProb
  have hfilt : (Finset.univ.filter fun ξ : ExprRand h => missMask u v c uT vT ξ = y) =
      (Finset.univ.filter fun ξ : ExprRand h => colMap u v uT vT y ξ = y + (allOnes h + c)) := by
    ext ξ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact missMask_eq_iff hu hv c uT vT y ξ
  rw [hfilt]
  by_cases hmem : y + (allOnes h + c) ∈ LinearMap.range (colMap u v uT vT y)
  · simp only [hmem, ↓reduceIte]
    rcases hmem with ⟨ξ₀, hξ₀⟩
    have hcard : (Finset.univ.filter fun ξ : ExprRand h =>
        colMap u v uT vT y ξ = y + (allOnes h + c)).card =
        Fintype.card (LinearMap.ker (colMap u v uT vT y)) := by
      have hbij : (Finset.univ.filter fun ξ : ExprRand h =>
          colMap u v uT vT y ξ = y + (allOnes h + c)).card =
          (Finset.univ.filter fun ξ : ExprRand h => ξ ∈ LinearMap.ker (colMap u v uT vT y)).card := by
        refine Finset.card_bij (fun ξ _ => ξ + ξ₀) ?_ ?_ ?_
        · intro ξ hξ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.mem_ker, map_add] at hξ ⊢
          rw [hξ, hξ₀]; ext k; simp
        · intro ξ₁ _ ξ₂ _ heq
          have h1 := congrArg (fun z => z + ξ₀) heq
          have hadd_self : ∀ z : ExprRand h, z + ξ₀ + ξ₀ = z := fun z => by
            apply Prod.ext
            · apply Prod.ext <;> simp [add_assoc]
            · funext j; apply Prod.ext <;> simp [add_assoc]
          simpa only [hadd_self] using h1
        · intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.mem_ker] at hz
          refine ⟨z + ξ₀, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_add, hz, hξ₀, zero_add]
          · apply Prod.ext
            · apply Prod.ext <;> simp [add_assoc]
            · funext j; apply Prod.ext <;> simp [add_assoc]
      rw [hbij, Fintype.card_subtype]
    rw [hcard]
    have hker_card : Fintype.card (LinearMap.ker (colMap u v uT vT y)) =
        2 ^ Module.finrank (ZMod 2) (LinearMap.ker (colMap u v uT vT y)) := by
      have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker (colMap u v uT vT y))
      simpa [ZMod.card] using hc
    have hdom_card : Fintype.card (ExprRand h) = 2 ^ Module.finrank (ZMod 2) (ExprRand h) := by
      have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := ExprRand h)
      simpa [ZMod.card] using hc
    have hdom_rank : Module.finrank (ZMod 2) (ExprRand h) = 2 * (h + 1) := by
      have h1 : 2 ^ Module.finrank (ZMod 2) (ExprRand h) = 2 ^ (2 * (h + 1)) := by
        rw [← hdom_card, card_exprRand, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      exact Nat.pow_right_injective (by omega : 1 < 2) h1
    have hrk := LinearMap.finrank_range_add_finrank_ker (colMap u v uT vT y)
    rw [hdom_rank] at hrk
    rw [hker_card]
    have h4eq : (4 : ℚ) ^ (h + 1) = (2 : ℚ) ^ (colRank u v uT vT y) *
        (2 : ℚ) ^ Module.finrank (ZMod 2) (LinearMap.ker (colMap u v uT vT y)) := by
      rw [← pow_add]
      unfold colRank
      rw [hrk, pow_mul]; norm_num
    rw [Nat.cast_pow, Nat.cast_ofNat, h4eq]
    have hpos1 : (2 : ℚ) ^ (colRank u v uT vT y) ≠ 0 := by positivity
    have hpos2 : (2 : ℚ) ^ Module.finrank (ZMod 2) (LinearMap.ker (colMap u v uT vT y)) ≠ 0 := by
      positivity
    field_simp [hpos1, hpos2]
  · simp only [hmem, ↓reduceIte]
    have hempty : (Finset.univ.filter fun ξ : ExprRand h =>
        colMap u v uT vT y ξ = y + (allOnes h + c)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro ξ _ heq; exact hmem ⟨ξ, heq⟩
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

lemma range_colMap_mono {h : ℕ} (u v : Fin h → (Fin h → ZMod 2)) (uT vT y₁ y₂ : Fin h → ZMod 2)
    (hsub : ∀ j : Fin h, y₁ j ≠ 0 → y₂ j ≠ 0) :
    LinearMap.range (colMap u v uT vT y₂) ≤ LinearMap.range (colMap u v uT vT y₁) := by
  rintro _ ⟨ξ, rfl⟩
  let ω' : HelperRand h := fun j => if y₂ j = 0 then ξ.2 j else (0, 0)
  refine ⟨(ξ.1, ω'), ?_⟩
  simp only [colMap, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hy2 : y₂ j = 0
  · have hy1 : y₁ j = 0 := by by_contra hne; exact hsub j hne hy2
    simp [ω', hy1, hy2]
  · simp [ω', hy2]

lemma colRank_mono {h : ℕ} (u v : Fin h → (Fin h → ZMod 2)) (uT vT y₁ y₂ : Fin h → ZMod 2)
    (hsub : ∀ j : Fin h, y₁ j ≠ 0 → y₂ j ≠ 0) :
    colRank u v uT vT y₂ ≤ colRank u v uT vT y₁ :=
  Submodule.finrank_mono (range_colMap_mono u v uT vT y₁ y₂ hsub)

lemma colRank_le_full {h : ℕ} (u v : Fin h → (Fin h → ZMod 2)) (uT vT y : Fin h → ZMod 2) :
    colRank u v uT vT y ≤ colRank u v uT vT 0 :=
  colRank_mono u v uT vT 0 y (fun _ h0 => absurd rfl h0)

lemma missProb_pos_iff {h : ℕ} {u v : Fin h → (Fin h → ZMod 2)}
    (hu : ∀ j k : Fin h, j.1 ≤ k.1 → u j k = 0)
    (hv : ∀ j k : Fin h, j.1 ≤ k.1 → v j k = 0)
    (c uT vT y : Fin h → ZMod 2) :
    0 < missProb u v c uT vT y ↔ y + (allOnes h + c) ∈ LinearMap.range (colMap u v uT vT y) := by
  rw [missProb_eq hu hv]
  split_ifs with hmem
  · simp only [hmem, iff_true]; positivity
  · simp [hmem]

lemma mem_range_full_of_missProb_pos {h : ℕ} {u v : Fin h → (Fin h → ZMod 2)}
    (hu : ∀ j k : Fin h, j.1 ≤ k.1 → u j k = 0)
    (hv : ∀ j k : Fin h, j.1 ≤ k.1 → v j k = 0)
    {c uT vT y : Fin h → ZMod 2}
    (hy : 0 < missProb u v c uT vT y) :
    y + (allOnes h + c) ∈ LinearMap.range (colMap u v uT vT 0) :=
  range_colMap_mono u v uT vT 0 y (fun _ h0 => absurd rfl h0)
    ((missProb_pos_iff hu hv c uT vT y).mp hy)

lemma mem_range_of_zero_reach {h : ℕ} {u v : Fin h → (Fin h → ZMod 2)}
    (hu : ∀ j k : Fin h, j.1 ≤ k.1 → u j k = 0)
    (hv : ∀ j k : Fin h, j.1 ≤ k.1 → v j k = 0)
    {c uT vT y : Fin h → ZMod 2}
    (h0 : 0 < missProb u v c uT vT 0) (hy : 0 < missProb u v c uT vT y) :
    y ∈ LinearMap.range (colMap u v uT vT 0) := by
  have h1 := mem_range_full_of_missProb_pos hu hv h0
  have h2 := mem_range_full_of_missProb_pos hu hv hy
  rw [zero_add] at h1
  have hadd := Submodule.add_mem _ h2 h1
  have heq : y + (allOnes h + c) + (allOnes h + c) = y := by
    ext k; simp only [Pi.add_apply]; ring_nf; simp [z2_two_eq_zero]
  rwa [heq] at hadd

lemma missProb_pos_of_mem_range_eq_rank {h : ℕ} {u v : Fin h → (Fin h → ZMod 2)}
    (hu : ∀ j k : Fin h, j.1 ≤ k.1 → u j k = 0)
    (hv : ∀ j k : Fin h, j.1 ≤ k.1 → v j k = 0)
    {c uT vT y : Fin h → ZMod 2}
    (h0 : 0 < missProb u v c uT vT 0)
    (hy_mem : y ∈ LinearMap.range (colMap u v uT vT 0))
    (hrk : colRank u v uT vT y = colRank u v uT vT 0) :
    0 < missProb u v c uT vT y := by
  rw [missProb_pos_iff hu hv]
  have hle := range_colMap_mono u v uT vT 0 y (fun _ h0' => absurd rfl h0')
  have heq : LinearMap.range (colMap u v uT vT y) = LinearMap.range (colMap u v uT vT 0) :=
    Submodule.eq_of_le_of_finrank_eq hle hrk
  rw [heq]
  have h1 := mem_range_full_of_missProb_pos hu hv h0
  rw [zero_add] at h1
  exact Submodule.add_mem _ hy_mem h1

/-- Integer multiplicity `2^r * p(y) ∈ ℕ` for a mask `y`. -/
noncomputable def maskMult {h : ℕ} (u v : Fin h → (Fin h → ZMod 2)) (c uT vT y : Fin h → ZMod 2) : ℕ :=
  if y + (allOnes h + c) ∈ LinearMap.range (colMap u v uT vT y)
  then 2 ^ (colRank u v uT vT 0 - colRank u v uT vT y)
  else 0

lemma maskMult_cast_eq {h : ℕ} {u v : Fin h → (Fin h → ZMod 2)}
    (hu : ∀ j k : Fin h, j.1 ≤ k.1 → u j k = 0)
    (hv : ∀ j k : Fin h, j.1 ≤ k.1 → v j k = 0)
    (c uT vT y : Fin h → ZMod 2) :
    (maskMult u v c uT vT y : ℚ) = (2 : ℚ) ^ (colRank u v uT vT 0) * missProb u v c uT vT y := by
  unfold maskMult
  rw [missProb_eq hu hv]
  split_ifs with hmem
  · have hle := colRank_le_full u v uT vT y
    have hpow : (2 : ℚ) ^ (colRank u v uT vT 0) =
        (2 : ℚ) ^ (colRank u v uT vT 0 - colRank u v uT vT y) * (2 : ℚ) ^ (colRank u v uT vT y) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow, Nat.cast_pow, Nat.cast_ofNat]
    have hpos : (2 : ℚ) ^ (colRank u v uT vT y) ≠ 0 := by positivity
    field_simp [hpos]
  · simp

lemma sum_maskMult_eq_pow {h : ℕ} {u v : Fin h → (Fin h → ZMod 2)}
    (hu : ∀ j k : Fin h, j.1 ≤ k.1 → u j k = 0)
    (hv : ∀ j k : Fin h, j.1 ≤ k.1 → v j k = 0)
    (c uT vT : Fin h → ZMod 2) :
    ∑ y : Fin h → ZMod 2, maskMult u v c uT vT y = 2 ^ (colRank u v uT vT 0) := by
  have hq : ((∑ y : Fin h → ZMod 2, maskMult u v c uT vT y : ℕ) : ℚ) =
      ((2 ^ (colRank u v uT vT 0) : ℕ) : ℚ) := by
    rw [Nat.cast_sum]
    simp_rw [maskMult_cast_eq hu hv]
    rw [← Finset.mul_sum, sum_missProb_eq_one, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  exact_mod_cast hq

lemma maskMult_pos_iff {h : ℕ} {u v : Fin h → (Fin h → ZMod 2)}
    (hu : ∀ j k : Fin h, j.1 ≤ k.1 → u j k = 0)
    (hv : ∀ j k : Fin h, j.1 ≤ k.1 → v j k = 0)
    (c uT vT y : Fin h → ZMod 2) :
    0 < maskMult u v c uT vT y ↔ 0 < missProb u v c uT vT y := by
  rw [missProb_pos_iff hu hv]
  unfold maskMult
  split_ifs with hmem
  · simp [hmem, Nat.pos_of_ne_zero (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))]
  · simp [hmem]

/-- Integer weight-2 / weight-≥3 inequality from `E[2^{-|Y|}] ≥ 1/2` when `0` is reachable:
`2 * M₂ + 3 * M_{≥3} ≤ 4`! -/
lemma score_ge_half_nat_ineq {h : ℕ} {u v : Fin h → (Fin h → ZMod 2)}
    (hu : ∀ j k : Fin h, j.1 ≤ k.1 → u j k = 0)
    (hv : ∀ j k : Fin h, j.1 ≤ k.1 → v j k = 0)
    {c uT vT : Fin h → ZMod 2}
    (hscore : (1 / 2 : ℚ) ≤ ∑ y : Fin h → ZMod 2, missProb u v c uT vT y * ((2 : ℚ) ^ wt y)⁻¹)
    (h0 : 0 < missProb u v c uT vT 0) :
    2 * (∑ y ∈ Finset.univ.filter (fun y : Fin h → ZMod 2 => wt y = 2), maskMult u v c uT vT y) +
    3 * (∑ y ∈ Finset.univ.filter (fun y : Fin h → ZMod 2 => 3 ≤ wt y), maskMult u v c uT vT y) ≤ 4 := by
  set r := colRank u v uT vT 0
  have h0_mem : 0 + (allOnes h + c) ∈ LinearMap.range (colMap u v uT vT 0) :=
    (missProb_pos_iff hu hv c uT vT 0).mp h0
  have hm0 : maskMult u v c uT vT 0 = 1 := by
    unfold maskMult; rw [ite_eq_left_iff.mpr fun h => absurd h0_mem h]; simp
  -- Multiply `hscore` by `4 * 2^r` and compare with `2 * 2^r`
  have h1 : 4 * (2 : ℚ) ^ r * (1 / 2 : ℚ) ≤
      ∑ y : Fin h → ZMod 2, (maskMult u v c uT vT y : ℚ) * (4 / (2 : ℚ) ^ wt y) := by
    have hmul := mul_le_mul_of_nonneg_left hscore (by positivity : (0 : ℚ) ≤ 4 * (2 : ℚ) ^ r)
    refine le_trans hmul ?_
    rw [Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun y _ => ?_)
    rw [maskMult_cast_eq hu hv]; ring
  -- Bound each term `(4 / 2^{wt y})` from above by `4, 2, 1, 1/2` -> better: multiply by 4 again!
  -- Actually `4 / 2^{wt y} ≤ 4 (wt=0), 2 (wt=1), 1 (wt=2), 1/2 (wt≥3)` => multiply by 2:
  -- `8 / 2^{wt y} ≤ 8 (wt=0), 4 (wt=1), 2 (wt=2), 1 (wt≥3)`!
  -- Then `4 * 2^r ≤ 8 * 1 + 4 * M1 + 2 * M2 + 1 * M3`, and `4 * (1 + M1 + M2 + M3) = 4 * 2^r`
  -- Subtracting gives `2 * M2 + 3 * M3 ≤ 4`!!
  have hterm : ∀ y : Fin h → ZMod 2,
      (maskMult u v c uT vT y : ℚ) * (8 / (2 : ℚ) ^ wt y) ≤
      (maskMult u v c uT vT y : ℚ) *
        (if wt y = 0 then 8 else if wt y = 1 then 4 else if wt y = 2 then 2 else 1) := by
    intro y
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    by_cases hw0 : wt y = 0
    · rw [hw0]; norm_num
    · by_cases hw1 : wt y = 1
      · rw [hw1]; norm_num
      · by_cases hw2 : wt y = 2
        · rw [hw2]; norm_num
        · have hw3 : 3 ≤ wt y := by omega
          simp only [hw0, hw1, hw2, ↓reduceIte]
          have hpow : (8 : ℚ) ≤ (2 : ℚ) ^ wt y := by
            calc (8 : ℚ) = (2 : ℚ) ^ 3 := by norm_num
              _ ≤ (2 : ℚ) ^ wt y := pow_le_pow_right₀ (by norm_num) hw3
          exact (div_le_one (by positivity : (0 : ℚ) < (2 : ℚ) ^ wt y)).mpr hpow
  have h2 : 4 * (2 : ℚ) ^ r ≤
      ∑ y : Fin h → ZMod 2, (maskMult u v c uT vT y : ℚ) *
        (if wt y = 0 then 8 else if wt y = 1 then 4 else if wt y = 2 then 2 else 1) := by
    calc 4 * (2 : ℚ) ^ r = 2 * (4 * (2 : ℚ) ^ r * (1 / 2 : ℚ)) := by ring
      _ ≤ 2 * ∑ y, (maskMult u v c uT vT y : ℚ) * (4 / (2 : ℚ) ^ wt y) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = ∑ y, (maskMult u v c uT vT y : ℚ) * (8 / (2 : ℚ) ^ wt y) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
      _ ≤ _ := Finset.sum_le_sum fun y _ => hterm y
  have h4pow : 4 * (2 : ℚ) ^ r = ∑ y : Fin h → ZMod 2, (maskMult u v c uT vT y : ℚ) * 4 := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, sum_maskMult_eq_pow hu hv]
    simp [r, mul_comm]
  rw [h4pow] at h2
  have hdiff : ∑ y : Fin h → ZMod 2, (maskMult u v c uT vT y : ℚ) *
      (4 - (if wt y = 0 then 8 else if wt y = 1 then 4 else if wt y = 2 then 2 else 1)) ≤ 0 := by
    have : ∑ y : Fin h → ZMod 2, (maskMult u v c uT vT y : ℚ) *
        (4 - (if wt y = 0 then 8 else if wt y = 1 then 4 else if wt y = 2 then 2 else 1)) =
        (∑ y, (maskMult u v c uT vT y : ℚ) * 4) -
        ∑ y, (maskMult u v c uT vT y : ℚ) *
          (if wt y = 0 then 8 else if wt y = 1 then 4 else if wt y = 2 then 2 else 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    linarith
  have hsplit : ∑ y : Fin h → ZMod 2, (maskMult u v c uT vT y : ℚ) *
      (4 - (if wt y = 0 then 8 else if wt y = 1 then 4 else if wt y = 2 then 2 else 1)) =
      2 * (∑ y ∈ Finset.univ.filter (fun y : Fin h → ZMod 2 => wt y = 2), (maskMult u v c uT vT y : ℚ)) +
      3 * (∑ y ∈ Finset.univ.filter (fun y : Fin h → ZMod 2 => 3 ≤ wt y), (maskMult u v c uT vT y : ℚ)) - 4 := by
    have h0term : ∑ y ∈ Finset.univ.filter (fun y : Fin h → ZMod 2 => wt y = 0),
        (maskMult u v c uT vT y : ℚ) = 1 := by
      have hf : (Finset.univ.filter fun y : Fin h → ZMod 2 => wt y = 0) = {0} := by
        ext y; simp [wt_eq_zero_iff]
      rw [hf, Finset.sum_singleton, hm0]; norm_num
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
    have h4term : (4 : ℚ) = ∑ y : Fin h → ZMod 2,
        if wt y = 0 then 4 * (maskMult u v c uT vT y : ℚ) else 0 := by
      rw [← Finset.sum_filter, ← Finset.mul_sum, h0term]; ring
    have hrhs : (∑ y : Fin h → ZMod 2, if wt y = 2 then 2 * (maskMult u v c uT vT y : ℚ) else 0) +
        (∑ y : Fin h → ZMod 2, if 3 ≤ wt y then 3 * (maskMult u v c uT vT y : ℚ) else 0) - 4 =
        ∑ y : Fin h → ZMod 2,
          ((if wt y = 2 then 2 * (maskMult u v c uT vT y : ℚ) else 0) +
           (if 3 ≤ wt y then 3 * (maskMult u v c uT vT y : ℚ) else 0) -
           (if wt y = 0 then 4 * (maskMult u v c uT vT y : ℚ) else 0)) := by
      conv_lhs => rw [h4term]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    rw [hrhs]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hw0 : wt y = 0
    · rw [hw0]; norm_num; ring
    · by_cases hw1 : wt y = 1
      · rw [hw1]; norm_num
      · by_cases hw2 : wt y = 2
        · rw [hw2]; norm_num; ring
        · have hw3 : 3 ≤ wt y := by omega
          simp only [hw0, hw1, hw2, hw3, ↓reduceIte]; ring
  have hq : (2 : ℚ) * (∑ y ∈ Finset.univ.filter (fun y : Fin h → ZMod 2 => wt y = 2),
      (maskMult u v c uT vT y : ℚ)) +
      (3 : ℚ) * (∑ y ∈ Finset.univ.filter (fun y : Fin h → ZMod 2 => 3 ≤ wt y),
      (maskMult u v c uT vT y : ℚ)) ≤ 4 := by linarith
  have hnat : ((2 * (∑ y ∈ Finset.univ.filter (fun y : Fin h → ZMod 2 => wt y = 2), maskMult u v c uT vT y) +
      3 * (∑ y ∈ Finset.univ.filter (fun y : Fin h → ZMod 2 => 3 ≤ wt y), maskMult u v c uT vT y) : ℕ) : ℚ) ≤
      ((4 : ℕ) : ℚ) := by
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_sum] using hq
  exact_mod_cast hnat

/-- Column index type `ColIdx h`: two terminal columns plus two columns per helper gate `j`. -/
abbrev ColIdx (h : ℕ) := Bool ⊕ (Fin h × Bool)

def colVec {h : ℕ} (u v : Fin h → (Fin h → ZMod 2)) (uT vT : Fin h → ZMod 2) :
    ColIdx h → (Fin h → ZMod 2)
  | .inl false => uT
  | .inl true => vT
  | .inr (j, false) => u j
  | .inr (j, true) => v j

lemma range_colMap_eq_span_colVec {h : ℕ} (u v : Fin h → (Fin h → ZMod 2)) (uT vT y : Fin h → ZMod 2) :
    LinearMap.range (colMap u v uT vT y) =
      Submodule.span (ZMod 2)
        (colVec u v uT vT '' {i : ColIdx h | match i with | .inl _ => True | .inr (j, _) => y j = 0}) := by
  apply le_antisymm
  · rintro _ ⟨ξ, rfl⟩
    simp only [colMap, LinearMap.coe_mk, AddHom.coe_mk]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl false, trivial, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl true, trivial, rfl⟩)
    · refine Submodule.sum_mem _ fun j _ => ?_
      split_ifs with hy
      · exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr (j, false), hy, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr (j, true), hy, rfl⟩))
      · exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    cases i with
    | inl b =>
        cases b
        · refine ⟨((1, 0), fun _ => (0, 0)), ?_⟩; simp [colMap, colVec]
        · refine ⟨((0, 1), fun _ => (0, 0)), ?_⟩; simp [colMap, colVec]
    | inr jb =>
        rcases jb with ⟨j, b⟩
        have hy : y j = 0 := hi
        cases b
        · refine ⟨((0, 0), Function.update (fun _ => (0, 0)) j (1, 0)), ?_⟩
          simp only [colMap, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, add_zero, zero_add, colVec]
          rw [Finset.sum_eq_single j]
          · simp [hy]
          · intro k _ hkj; simp [Function.update_of_ne hkj]
          · intro habs; exact absurd (Finset.mem_univ j) habs
        · refine ⟨((0, 0), Function.update (fun _ => (0, 0)) j (0, 1)), ?_⟩
          simp only [colMap, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, add_zero, zero_add, colVec]
          rw [Finset.sum_eq_single j]
          · simp [hy]
          · intro k _ hkj; simp [Function.update_of_ne hkj]
          · intro habs; exact absurd (Finset.mem_univ j) habs

/-- **Pivot Budget Lemma:** There exists a gate-wise pivot count `b : Fin h → ℕ` such that
`b j ≤ 2`, `∑ j, b j ≤ r`, `mult(e_j) ≤ 2^{b j}` for every `j`, and for the set `I` of
reachable singletons, if `|I| ≥ 2` or (`0` reachable and `|I| ≥ 1`), then `∑ j ∈ I, b j ≤ r - 1`! -/
lemma singleton_pivot_budget {h : ℕ} {u v : Fin h → (Fin h → ZMod 2)}
    (hu : ∀ j k : Fin h, j.1 ≤ k.1 → u j k = 0)
    (hv : ∀ j k : Fin h, j.1 ≤ k.1 → v j k = 0)
    (c uT vT : Fin h → ZMod 2) :
    ∃ b : Fin h → ℕ,
      (∀ j : Fin h, b j ≤ 2) ∧
      (∑ j : Fin h, b j ≤ colRank u v uT vT 0) ∧
      (∀ j : Fin h, maskMult u v c uT vT (unitVec j) ≤ 2 ^ b j) ∧
      (∀ (I : Finset (Fin h)),
        (∀ j ∈ I, 0 < maskMult u v c uT vT (unitVec j)) →
        (2 ≤ I.card ∨ (0 < maskMult u v c uT vT 0 ∧ 1 ≤ I.card)) →
        ∑ j ∈ I, b j ≤ colRank u v uT vT 0 - 1) := by
  classical
  set r := colRank u v uT vT 0
  have hfull : LinearMap.range (colMap u v uT vT 0) =
      Submodule.span (ZMod 2) (Set.range (colVec u v uT vT)) := by
    rw [range_colMap_eq_span_colVec]
    congr 1; ext w; constructor
    · rintro ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, by cases i <;> simp, rfl⟩
  -- Extract a subset of `Set.range colVec` forming a basis of `range (colMap 0)`
  rcases exists_linearIndependent (ZMod 2) (Set.range (colVec u v uT vT)) with
    ⟨Bset, hBsub, hBspan, hBli⟩
  -- Map each vector in `Bset` back to an index in `ColIdx h`
  have hpick : ∀ w : Bset, ∃ i : ColIdx h, colVec u v uT vT i = w.1 := fun w => hBsub w.2
  choose idx hidx using hpick
  let P : Finset (ColIdx h) := Finset.univ.image idx
  have hidx_inj : Function.Injective idx := by
    intro w₁ w₂ heq
    apply Subtype.ext
    rw [← hidx w₁, ← hidx w₂, heq]
  have hP_card : P.card = r := by
    have hcard_B : Fintype.card Bset = r := by
      have hsp : Submodule.span (ZMod 2) (Set.range (Subtype.val : Bset → (Fin h → ZMod 2))) =
          LinearMap.range (colMap u v uT vT 0) := by
        rw [Subtype.range_coe, hBspan, hfull]
      have := finrank_span_eq_card hBli
      rw [hsp] at this
      exact this.symm
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, hcard_B]
  have hP_li : LinearIndependent (ZMod 2) (fun i : P => colVec u v uT vT i.1) := by
    let e : P ≃ Bset :=
      { toFun := fun i =>
          let w := Classical.choose (Finset.mem_image.mp i.2)
          w
        invFun := fun w => ⟨idx w, Finset.mem_image_of_mem idx (Finset.mem_univ w)⟩
        left_inv := fun i => by
          apply Subtype.ext
          exact (Classical.choose_spec (Finset.mem_image.mp i.2)).2
        right_inv := fun w => by
          apply hidx_inj
          exact (Classical.choose_spec (Finset.mem_image.mp
            (Finset.mem_image_of_mem idx (Finset.mem_univ w)))).2 }
    have hcomp : (fun i : P => colVec u v uT vT i.1) = (Subtype.val : Bset → _) ∘ e := by
      funext i
      have hspec := (Classical.choose_spec (Finset.mem_image.mp i.2)).2
      change colVec u v uT vT i.1 = (Classical.choose (Finset.mem_image.mp i.2)).1
      rw [← hidx, hspec]
    rw [hcomp]
    exact hBli.comp e e.injective
  have hP_span : Submodule.span (ZMod 2) (colVec u v uT vT '' (P : Set (ColIdx h))) =
      LinearMap.range (colMap u v uT vT 0) := by
    have himg : colVec u v uT vT '' (P : Set (ColIdx h)) = Bset := by
      ext w; constructor
      · rintro ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hi with ⟨w', _, rfl⟩
        rw [hidx w']; exact w'.2
      · intro hw
        exact ⟨idx ⟨w, hw⟩, Finset.mem_image_of_mem idx (Finset.mem_univ _), hidx ⟨w, hw⟩⟩
    rw [himg, hBspan, hfull]
  -- Gate pivot count `b j`
  let Pgate (j : Fin h) : Finset (ColIdx h) :=
    P.filter fun i => match i with | .inr (k, _) => k = j | .inl _ => False
  let b : Fin h → ℕ := fun j => (Pgate j).card
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · -- `b j ≤ 2`
    intro j
    have hsub : Pgate j ⊆ {.inr (j, false), .inr (j, true)} := by
      intro i hi
      simp only [Pgate, Finset.mem_filter] at hi
      cases i with
      | inl _ => exact absurd hi.2 id
      | inr kb =>
          rcases kb with ⟨k, bl⟩
          have hkj : k = j := hi.2
          subst hkj
          cases bl <;> simp
    exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
  · -- `∑ j, b j ≤ r`
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin h)) Pgate := by
      intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro i h1 h2
      simp only [Pgate, Finset.mem_filter] at h1 h2
      cases i with
      | inl _ => exact h1.2
      | inr kb => exact hne (h1.2.symm.trans h2.2)
    have hbi : ∑ j : Fin h, b j = (Finset.univ.biUnion Pgate).card :=
      (Finset.card_biUnion hdisj).symm
    rw [hbi, ← hP_card]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun j _ => Finset.filter_subset _ P)
  · -- `maskMult (unitVec j) ≤ 2 ^ b j`
    intro j
    unfold maskMult
    split_ifs with hmem
    · refine Nat.pow_le_pow_right (by omega) ?_
      -- Deleting gate `j` keeps `P \ Pgate j`, which is linearly independent inside `range (colMap (unitVec j))`!
      let Prem : Finset (ColIdx h) := P \ Pgate j
      have hcard_rem : r - b j ≤ Prem.card := by
        have hsub : Pgate j ⊆ P := Finset.filter_subset _ P
        have hsd := Finset.card_sdiff_add_card_eq_card hsub
        dsimp only [Prem, b]; omega
      have hrem_in : ∀ i ∈ Prem, colVec u v uT vT i ∈ LinearMap.range (colMap u v uT vT (unitVec j)) := by
        intro i hi
        rw [range_colMap_eq_span_colVec]
        refine Submodule.subset_span ⟨i, ?_, rfl⟩
        cases i with
        | inl _ => trivial
        | inr kb =>
            rcases kb with ⟨k, bl⟩
            have hnot : (Sum.inr (k, bl) : ColIdx h) ∉ Pgate j := (Finset.mem_sdiff.mp hi).2
            have hPmem : (Sum.inr (k, bl) : ColIdx h) ∈ P := (Finset.mem_sdiff.mp hi).1
            have hkj : k ≠ j := fun heq => hnot (Finset.mem_filter.mpr ⟨hPmem, heq⟩)
            simp [unitVec, hkj]
      let fRem : Prem → LinearMap.range (colMap u v uT vT (unitVec j)) :=
        fun i => ⟨colVec u v uT vT i.1, hrem_in i.1 i.2⟩
      have hli_rem : LinearIndependent (ZMod 2) fRem := by
        have hinc : Function.Injective (fun i : Prem => (⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ : P)) :=
          fun a₁ a₂ hab => Subtype.ext (congrArg (fun x : P => x.1) hab)
        have hli' := hP_li.comp (fun i : Prem => (⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ : P)) hinc
        rw [Fintype.linearIndependent_iff] at hli' ⊢
        intro g hg
        apply hli' g
        have hval := congrArg Subtype.val hg
        simpa [fRem] using hval
      have hle_rk : Prem.card ≤ colRank u v uT vT (unitVec j) := by
        have hc := LinearIndependent.fintype_card_le_finrank hli_rem
        simpa [colRank] using hc
      omega
    · exact Nat.zero_le _
  · -- Singleton pivot budget: `∑ j ∈ I, b j ≤ r - 1`
    intro I hI hcond
    have hInonempty : I.Nonempty := by
      rcases hcond with h2 | ⟨_, h1⟩
      · exact Finset.card_pos.mp (by omega)
      · exact Finset.card_pos.mp (by omega)
    let jMax : Fin h := I.max' hInonempty
    have hjMax_mem : jMax ∈ I := Finset.max'_mem I hInonempty
    -- Exhibit a vector `w ∈ range (colMap 0)` with `w jMax = 1`
    have hw_exists : ∃ w ∈ LinearMap.range (colMap u v uT vT 0), w jMax = 1 := by
      rcases hcond with h2 | ⟨h0, _⟩
      · -- Two distinct singletons in I: pick `j₁ ∈ I` with `j₁ ≠ jMax`
        have hne_set : (I.erase jMax).Nonempty := by
          have hc : (I.erase jMax).card = I.card - 1 := Finset.card_erase_of_mem hjMax_mem
          exact Finset.card_pos.mp (by omega)
        rcases hne_set with ⟨j₁, hj₁⟩
        have hj₁_ne : j₁ ≠ jMax := (Finset.mem_erase.mp hj₁).1
        have hj₁_mem : j₁ ∈ I := (Finset.mem_erase.mp hj₁).2
        have hmMax := mem_range_full_of_missProb_pos hu hv
          ((maskMult_pos_iff hu hv c uT vT (unitVec jMax)).mp (hI jMax hjMax_mem))
        have hm1 := mem_range_full_of_missProb_pos hu hv
          ((maskMult_pos_iff hu hv c uT vT (unitVec j₁)).mp (hI j₁ hj₁_mem))
        refine ⟨unitVec jMax + unitVec j₁, ?_, ?_⟩
        · have hadd := Submodule.add_mem _ hmMax hm1
          have heq : (unitVec jMax + (allOnes h + c)) + (unitVec j₁ + (allOnes h + c)) =
              unitVec jMax + unitVec j₁ := by
            ext k; simp only [Pi.add_apply]; ring_nf; simp [z2_two_eq_zero]
          rwa [heq] at hadd
        · simp [unitVec, Pi.single_eq_of_ne hj₁_ne.symm]
      · refine ⟨unitVec jMax, ?_, by simp [unitVec]⟩
        exact mem_range_of_zero_reach hu hv
          ((maskMult_pos_iff hu hv c uT vT 0).mp h0)
          ((maskMult_pos_iff hu hv c uT vT (unitVec jMax)).mp (hI jMax hjMax_mem))
    rcases hw_exists with ⟨w, hw_mem, hw_jMax⟩
    -- Every `i ∈ I.biUnion Pgate` has `colVec i jMax = 0` by strict triangularity
    have hvanish : ∀ i ∈ I.biUnion Pgate, colVec u v uT vT i jMax = 0 := by
      intro i hi
      rcases Finset.mem_biUnion.mp hi with ⟨j, hjI, hiP⟩
      simp only [Pgate, Finset.mem_filter] at hiP
      cases i with
      | inl _ => exact absurd hiP.2 id
      | inr kb =>
          rcases kb with ⟨k, bl⟩
          have hkj : k = j := hiP.2
          subst hkj
          have hle : k.1 ≤ jMax.1 := Finset.le_max' I k hjI
          cases bl
          · exact hu k jMax hle
          · exact hv k jMax hle
    -- Hence `I.biUnion Pgate` is a STRICT subset of `P`!
    have hstrict : I.biUnion Pgate ⊂ P := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.biUnion_subset.mpr fun j _ => Finset.filter_subset _ P, fun heq => ?_⟩
      -- If `I.biUnion Pgate = P`, then every vector in `span (colVec '' P)` vanishes at `jMax`!
      rw [← hP_span] at hw_mem
      have hle_ker : Submodule.span (ZMod 2) (colVec u v uT vT '' (P : Set (ColIdx h))) ≤
          LinearMap.ker (LinearMap.proj jMax) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, hiP, rfl⟩
        change colVec u v uT vT i jMax = 0
        exact hvanish i (heq ▸ hiP)
      have hw0 : w jMax = 0 := hle_ker hw_mem
      rw [hw_jMax] at hw0
      exact absurd hw0 (by decide)
    have hdisj : Set.PairwiseDisjoint (I : Set (Fin h)) Pgate := by
      intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro i h1 h2
      simp only [Pgate, Finset.mem_filter] at h1 h2
      cases i with
      | inl _ => exact h1.2
      | inr kb => exact hne (h1.2.symm.trans h2.2)
    have hsum_eq : ∑ j ∈ I, b j = (I.biUnion Pgate).card := (Finset.card_biUnion hdisj).symm
    have hlt := Finset.card_lt_card hstrict
    rw [hP_card] at hlt
    omega

/-- Elementary bound `2 * 2^b ≤ 2 + 3 * b` for `b ≤ 2`. -/
private lemma two_mul_pow_le_of_le_two {b : ℕ} (hb : b ≤ 2) : 2 * 2 ^ b ≤ 2 + 3 * b := by
  interval_cases b <;> norm_num

private lemma five_mul_lt_pow_succ {r : ℕ} (hr : 3 ≤ r) : 5 * r < 2 ^ (r + 1) := by
  induction r with
  | zero => omega
  | succ r ih =>
      by_cases h3 : r < 3
      · have : r = 2 := by omega
        subst this; norm_num
      · have := ih (by omega)
        rw [pow_succ]; omega

private lemma five_mul_add_three_lt_pow_succ {r : ℕ} (hr : 4 ≤ r) : 5 * r + 3 < 2 ^ (r + 1) := by
  induction r with
  | zero => omega
  | succ r ih =>
      by_cases h4 : r < 4
      · have : r = 3 := by omega
        subst this; norm_num
      · have := ih (by omega)
        rw [pow_succ]; omega

/-- Number of unit vectors in an `r`-dimensional subspace of `Fin h → ZMod 2` is `≤ r`,
and in an `r`-dimensional affine translate is `≤ r + 1`. -/
private lemma card_unitVec_in_subspace_le {h : ℕ} (W : Submodule (ZMod 2) (Fin h → ZMod 2))
    (I : Finset (Fin h)) (hI : ∀ j ∈ I, unitVec j ∈ W) :
    I.card ≤ Module.finrank (ZMod 2) W := by
  let f : I → W := fun j => ⟨unitVec j.1, hI j.1 j.2⟩
  have hli : LinearIndependent (ZMod 2) f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hval := congrFun (congrArg Subtype.val hc) j.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_sum,
      Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero, Pi.zero_apply, f] at hval
    rw [Finset.sum_eq_single j] at hval
    · simpa [unitVec] using hval
    · intro k _ hkj
      have hne : j.1 ≠ k.1 := fun heq => hkj (Subtype.ext heq.symm)
      simp [unitVec, Pi.single_eq_of_ne hne]
    · intro habs; exact absurd (Finset.mem_univ j) habs
  have hc := LinearIndependent.fintype_card_le_finrank hli
  simpa using hc

private lemma card_unitVec_in_affine_le {h : ℕ} (W : Submodule (ZMod 2) (Fin h → ZMod 2))
    (s : Fin h → ZMod 2) (I : Finset (Fin h)) (hI : ∀ j ∈ I, unitVec j + s ∈ W) :
    I.card ≤ Module.finrank (ZMod 2) W + 1 := by
  by_cases hne : I.Nonempty
  · rcases hne with ⟨j₀, hj₀⟩
    let J := I.erase j₀
    let f : J → W := fun j => ⟨unitVec j.1 + unitVec j₀, by
      have hadd := Submodule.add_mem W (hI j.1 (Finset.mem_erase.mp j.2).2) (hI j₀ hj₀)
      have heq : (unitVec j.1 + s) + (unitVec j₀ + s) = unitVec j.1 + unitVec j₀ := by
        ext k; simp only [Pi.add_apply]; ring_nf; simp [z2_two_eq_zero]
      rwa [heq] at hadd⟩
    have hli : LinearIndependent (ZMod 2) f := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have hval := congrFun (congrArg Subtype.val hc) j.1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_sum,
        Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero, Pi.zero_apply, f] at hval
      have hjne : j.1 ≠ j₀ := (Finset.mem_erase.mp j.2).1
      rw [Finset.sum_eq_single j] at hval
      · simpa [unitVec, Pi.single_eq_of_ne hjne] using hval
      · intro k _ hkj
        have hne1 : j.1 ≠ k.1 := fun heq => hkj (Subtype.ext heq.symm)
        simp [unitVec, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hjne]
      · intro habs; exact absurd (Finset.mem_univ j) habs
    have hc := LinearIndependent.fintype_card_le_finrank hli
    have hJ : J.card = I.card - 1 := Finset.card_erase_of_mem hj₀
    have hIpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨j₀, hj₀⟩
    simp only [Fintype.card_coe, hJ] at hc
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega

/-- **Rank Bound (`r ≤ 3` at 1 bit of slack, and `r ≤ 2` when `0` is unreachable).** -/
theorem rank_le_three_of_score {h : ℕ} {u v : Fin h → (Fin h → ZMod 2)}
    (hu : ∀ j k : Fin h, j.1 ≤ k.1 → u j k = 0)
    (hv : ∀ j k : Fin h, j.1 ≤ k.1 → v j k = 0)
    {c uT vT : Fin h → ZMod 2}
    (hscore : (1 / 2 : ℚ) ≤ ∑ y : Fin h → ZMod 2, missProb u v c uT vT y * ((2 : ℚ) ^ wt y)⁻¹) :
    colRank u v uT vT 0 ≤ 3 ∧
      (missProb u v c uT vT 0 = 0 →
        colRank u v uT vT 0 ≤ 2 ∧
        ∀ y : Fin h → ZMod 2, 0 < missProb u v c uT vT y → wt y = 1) := by
  classical
  set r := colRank u v uT vT 0
  rcases singleton_pivot_budget hu hv c uT vT with ⟨b, hb_le, _, hmult_le, hbudget⟩
  let I : Finset (Fin h) := Finset.univ.filter fun j : Fin h => 0 < maskMult u v c uT vT (unitVec j)
  have hI_spec : ∀ j ∈ I, 0 < maskMult u v c uT vT (unitVec j) := fun j hj => (Finset.mem_filter.mp hj).2
  have hM1_eq : ∑ y ∈ Finset.univ.filter (fun y : Fin h → ZMod 2 => wt y = 1), maskMult u v c uT vT y =
      ∑ j ∈ I, maskMult u v c uT vT (unitVec j) := by
    have hsub : ∑ y ∈ Finset.univ.filter (fun y : Fin h → ZMod 2 => wt y = 1), maskMult u v c uT vT y =
        ∑ j : Fin h, maskMult u v c uT vT (unitVec j) := by
      refine Finset.sum_bij (fun y hy => Classical.choose (wt_eq_one_iff.mp (Finset.mem_filter.mp hy).2))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro y₁ hy₁ y₂ hy₂ heq
        have h1 := Classical.choose_spec (wt_eq_one_iff.mp (Finset.mem_filter.mp hy₁).2)
        have h2 := Classical.choose_spec (wt_eq_one_iff.mp (Finset.mem_filter.mp hy₂).2)
        rw [h1, h2, heq]
      · intro j _
        refine ⟨unitVec j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, wt_unitVec j⟩, ?_⟩
        set k := Classical.choose (wt_eq_one_iff.mp (wt_unitVec j))
        have hspec : unitVec j = unitVec k := Classical.choose_spec (wt_eq_one_iff.mp (wt_unitVec j))
        by_contra hne
        have h0 : unitVec j j = unitVec k j := congrFun hspec j
        dsimp only [unitVec] at h0
        rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)] at h0
        exact absurd h0 (by decide)
      · intro y hy
        have hspec := Classical.choose_spec (wt_eq_one_iff.mp (Finset.mem_filter.mp hy).2)
        conv_lhs => rw [hspec]
    rw [hsub]
    symm
    refine Finset.sum_subset (Finset.subset_univ I) fun j _ hj => ?_
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hj
    exact hj
  have hM1_bound : ∀ B : ℕ, ∑ j ∈ I, b j ≤ B →
      2 * (∑ j ∈ I, maskMult u v c uT vT (unitVec j)) ≤ 2 * I.card + 3 * B := by
    intro B hB
    calc 2 * ∑ j ∈ I, maskMult u v c uT vT (unitVec j)
        = ∑ j ∈ I, 2 * maskMult u v c uT vT (unitVec j) := Finset.mul_sum _ _ _
      _ ≤ ∑ j ∈ I, 2 * 2 ^ b j := Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left 2 (hmult_le j)
      _ ≤ ∑ j ∈ I, (2 + 3 * b j) := Finset.sum_le_sum fun j _ => two_mul_pow_le_of_le_two (hb_le j)
      _ = 2 * I.card + 3 * ∑ j ∈ I, b j := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]; ring
      _ ≤ 2 * I.card + 3 * B := by omega
  by_cases h0 : missProb u v c uT vT 0 = 0
  · -- Zero is unreachable: every reachable `y` must have `wt y = 1`
    have hall1 : ∀ y : Fin h → ZMod 2, 0 < missProb u v c uT vT y → wt y = 1 := by
      intro y hy
      have hne0 : y ≠ 0 := by rintro rfl; linarith
      have hw1 : 1 ≤ wt y := by
        by_contra hlt; have : wt y = 0 := by omega
        exact hne0 (wt_eq_zero_iff.mp this)
      by_contra hne1
      have hw2 : 2 ≤ wt y := by omega
      have hstrict : ∑ z : Fin h → ZMod 2, missProb u v c uT vT z * ((2 : ℚ) ^ wt z)⁻¹ <
          ∑ z : Fin h → ZMod 2, missProb u v c uT vT z * (1 / 2 : ℚ) := by
        refine Finset.sum_lt_sum ?_ ⟨y, Finset.mem_univ y, ?_⟩
        · intro z _
          by_cases hz0 : z = 0
          · subst hz0; simp [h0]
          · have hzw : 1 ≤ wt z := by
              by_contra hlt; exact hz0 (wt_eq_zero_iff.mp (by omega))
            have hpow : (2 : ℚ) ≤ (2 : ℚ) ^ wt z := by
              calc (2 : ℚ) = (2 : ℚ) ^ 1 := by norm_num
                _ ≤ (2 : ℚ) ^ wt z := pow_le_pow_right₀ (by norm_num) hzw
            have hinv : ((2 : ℚ) ^ wt z)⁻¹ ≤ 1 / 2 := by
              rw [one_div]; exact inv_anti₀ (by norm_num) hpow
            exact mul_le_mul_of_nonneg_left hinv (missProb_nonneg u v c uT vT z)
        · have hpow : (4 : ℚ) ≤ (2 : ℚ) ^ wt y := by
            calc (4 : ℚ) = (2 : ℚ) ^ 2 := by norm_num
              _ ≤ (2 : ℚ) ^ wt y := pow_le_pow_right₀ (by norm_num) hw2
          have hinv : ((2 : ℚ) ^ wt y)⁻¹ < 1 / 2 := by
            calc ((2 : ℚ) ^ wt y)⁻¹ ≤ (4 : ℚ)⁻¹ := inv_anti₀ (by norm_num) hpow
              _ < 1 / 2 := by norm_num
          exact mul_lt_mul_of_pos_left hinv hy
      rw [← Finset.sum_mul, sum_missProb_eq_one, one_mul] at hstrict
      linarith
    have hsum1 : ∑ j ∈ I, maskMult u v c uT vT (unitVec j) = 2 ^ r := by
      rw [← hM1_eq, ← sum_maskMult_eq_pow hu hv c uT vT]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      by_contra hne0
      have hpos : 0 < missProb u v c uT vT y := (maskMult_pos_iff hu hv c uT vT y).mp (Nat.pos_of_ne_zero hne0)
      exact hy (hall1 y hpos)
    have hI_aff : I.card ≤ r + 1 := by
      refine card_unitVec_in_affine_le (LinearMap.range (colMap u v uT vT 0)) (allOnes h + c) I ?_
      intro j hj
      exact mem_range_full_of_missProb_pos hu hv
        ((maskMult_pos_iff hu hv c uT vT (unitVec j)).mp (hI_spec j hj))
    have hr2 : r ≤ 2 := by
      by_contra hgt
      have hr3 : 3 ≤ r := by omega
      by_cases hI2 : 2 ≤ I.card
      · have hB := hbudget I hI_spec (Or.inl hI2)
        have hmb := hM1_bound (r - 1) hB
        rw [hsum1] at hmb
        have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, mul_comm]
        have hlt := five_mul_lt_pow_succ hr3
        omega
      · have hI1 : I.card ≤ 1 := by omega
        have hmb : ∑ j ∈ I, maskMult u v c uT vT (unitVec j) ≤ 4 := by
          calc ∑ j ∈ I, maskMult u v c uT vT (unitVec j)
              ≤ ∑ j ∈ I, 2 ^ b j := Finset.sum_le_sum fun j _ => hmult_le j
            _ ≤ ∑ _j ∈ I, 4 := Finset.sum_le_sum fun j _ => by
                have := hb_le j; calc 2 ^ b j ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) this
                  _ = 4 := by norm_num
            _ = I.card * 4 := by simp
            _ ≤ 4 := by omega
        rw [hsum1] at hmb
        have h8 : 8 ≤ 2 ^ r := calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr3
        omega
    exact ⟨by omega, fun _ => ⟨hr2, hall1⟩⟩
  · -- Zero is reachable: `0 < missProb 0`
    have h0pos : 0 < missProb u v c uT vT 0 :=
      lt_of_le_of_ne (missProb_nonneg u v c uT vT 0) (Ne.symm h0)
    have h0mpos : 0 < maskMult u v c uT vT 0 := (maskMult_pos_iff hu hv c uT vT 0).mpr h0pos
    have hineq := score_ge_half_nat_ineq hu hv hscore h0pos
    set M2 := ∑ y ∈ Finset.univ.filter (fun y : Fin h → ZMod 2 => wt y = 2), maskMult u v c uT vT y
    set M3 := ∑ y ∈ Finset.univ.filter (fun y : Fin h → ZMod 2 => 3 ≤ wt y), maskMult u v c uT vT y
    have hpart : 1 + (∑ j ∈ I, maskMult u v c uT vT (unitVec j)) + M2 + M3 = 2 ^ r := by
      have hm0 : maskMult u v c uT vT 0 = 1 := by
        unfold maskMult
        rw [ite_eq_left_iff.mpr fun h => absurd ((missProb_pos_iff hu hv c uT vT 0).mp h0pos) h]
        simp
      rw [← hM1_eq, ← sum_maskMult_eq_pow hu hv c uT vT]
      have hsum_all : ∑ y : Fin h → ZMod 2, maskMult u v c uT vT y =
          (∑ y ∈ Finset.univ.filter (fun y : Fin h → ZMod 2 => wt y = 0), maskMult u v c uT vT y) +
          (∑ y ∈ Finset.univ.filter (fun y : Fin h → ZMod 2 => wt y = 1), maskMult u v c uT vT y) +
          M2 + M3 := by
        dsimp only [M2, M3]
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases h0' : wt y = 0
        · rw [h0']; norm_num
        · by_cases h1' : wt y = 1
          · rw [h1']; norm_num
          · by_cases h2' : wt y = 2
            · rw [h2']; norm_num
            · have h3' : 3 ≤ wt y := by omega
              simp only [h0', h1', h2', h3', ↓reduceIte, zero_add]
      have h0sum : ∑ y ∈ Finset.univ.filter (fun y : Fin h → ZMod 2 => wt y = 0), maskMult u v c uT vT y = 1 := by
        have hf : (Finset.univ.filter fun y : Fin h → ZMod 2 => wt y = 0) = {0} := by
          ext y; simp [wt_eq_zero_iff]
        rw [hf, Finset.sum_singleton, hm0]
      rw [hsum_all, h0sum]
    have hI_lin : I.card ≤ r := by
      refine card_unitVec_in_subspace_le (LinearMap.range (colMap u v uT vT 0)) I ?_
      intro j hj
      exact mem_range_of_zero_reach hu hv h0pos
        ((maskMult_pos_iff hu hv c uT vT (unitVec j)).mp (hI_spec j hj))
    have hr3 : r ≤ 3 := by
      by_contra hgt
      have hr4 : 4 ≤ r := by omega
      have hM23 : M2 + M3 ≤ 2 := by omega
      by_cases hI0 : I.card = 0
      · have hIemp : I = ∅ := Finset.card_eq_zero.mp hI0
        rw [hIemp, Finset.sum_empty] at hpart
        have h16 : 16 ≤ 2 ^ r := calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr4
        omega
      · have hI1 : 1 ≤ I.card := by omega
        have hB := hbudget I hI_spec (Or.inr ⟨h0mpos, hI1⟩)
        have hmb := hM1_bound (r - 1) hB
        have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, mul_comm]
        have hlt := five_mul_add_three_lt_pow_succ hr4
        omega
    exact ⟨hr3, fun hbad => absurd hbad h0⟩

/-- Three mutually exclusive structural classes for any single expression with `E[2^{-|Y|}] ≥ 1/2`. -/
inductive ExprClass {h : ℕ} (u v : Fin h → (Fin h → ZMod 2)) (c uT vT : Fin h → ZMod 2) : Prop where
  | long (L : Fin h → ZMod 2)
      (hL_wt : 3 ≤ wt L)
      (hL_reach : 0 < missProb u v c uT vT L)
      (h0_reach : 0 < missProb u v c uT vT 0)
      (hpL_eq : missProb u v c uT vT L = missProb u v c uT vT 0)
      (hpL_le : missProb u v c uT vT L ≤ 1 / 2)
      (hother : ∀ y : Fin h → ZMod 2, 0 < missProb u v c uT vT y → y ≠ L →
        wt y ≤ 1 ∧ ∀ j : Fin h, y j ≠ 0 → L j = 0)
      (hshort_card : (Finset.univ.filter fun j : Fin h =>
        ∃ y : Fin h → ZMod 2, 0 < missProb u v c uT vT y ∧ y ≠ L ∧ y j ≠ 0).card ≤ 1)
  | nonExcShort
      (hshort : ∀ y : Fin h → ZMod 2, 0 < missProb u v c uT vT y → wt y ≤ 2)
      (hsupp : (Finset.univ.filter fun j : Fin h =>
        ∃ y : Fin h → ZMod 2, 0 < missProb u v c uT vT y ∧ y j ≠ 0).card ≤ 3)
      (hm2 : ∑ y : Fin h → ZMod 2, missProb u v c uT vT y * (4 : ℚ) ^ wt y ≤ 53 / 8)
  | excShort (D : Fin h → ZMod 2)
      (hD_wt : wt D = 2)
      (hD_prob : missProb u v c uT vT D = 1 / 2)
      (h0_pos : 0 < missProb u v c uT vT 0)
      (hshort : ∀ y : Fin h → ZMod 2, 0 < missProb u v c uT vT y → wt y ≤ 2)
      (hsupp : (Finset.univ.filter fun j : Fin h =>
        ∃ y : Fin h → ZMod 2, 0 < missProb u v c uT vT y ∧ y j ≠ 0).card ≤ 3)
      (hm2 : ∑ y : Fin h → ZMod 2, missProb u v c uT vT y * (4 : ℚ) ^ wt y ≤ 37 / 4)
      (hm1 : ∑ y : Fin h → ZMod 2, missProb u v c uT vT y * (2 : ℚ) ^ wt y ≤ 11 / 4)
      (hreach : ∀ y : Fin h → ZMod 2, 0 < missProb u v c uT vT y → y = D ∨ wt y ≤ 1)
      (hstruct :
        (colRank u v uT vT 0 = 1 ∧ LinearMap.range (colMap u v uT vT 0) = Submodule.span (ZMod 2) {D}) ∨
        (colRank u v uT vT 0 = 2 ∧ colRank u v uT vT D = 1 ∧
          ∃ k : Fin h, LinearMap.range (colMap u v uT vT 0) = Submodule.span (ZMod 2) {D, unitVec k}))

/-- Helper: second moment formula `E[4^{|Y|}] = 4 - 3 p(0) + 12 P₂` when all reachable masks have weight `≤ 2`. -/
private lemma short_second_moment {h : ℕ} (u v : Fin h → (Fin h → ZMod 2)) (c uT vT : Fin h → ZMod 2)
    (hshort : ∀ y : Fin h → ZMod 2, 0 < missProb u v c uT vT y → wt y ≤ 2) :
    ∑ y : Fin h → ZMod 2, missProb u v c uT vT y * (4 : ℚ) ^ wt y =
      4 - 3 * missProb u v c uT vT 0 +
      12 * ∑ y ∈ Finset.univ.filter (fun y : Fin h → ZMod 2 => wt y = 2), missProb u v c uT vT y := by
  have h1 := sum_missProb_eq_one u v c uT vT
  have h4 : (4 : ℚ) = ∑ y : Fin h → ZMod 2, missProb u v c uT vT y * 4 := by
    rw [← Finset.sum_mul, h1, one_mul]
  conv_rhs => rw [h4]
  rw [Finset.mul_sum, Finset.sum_filter]
  have h0sum : 3 * missProb u v c uT vT 0 =
      ∑ y : Fin h → ZMod 2, if wt y = 0 then 3 * missProb u v c uT vT y else 0 := by
    rw [← Finset.sum_filter]
    have hf : (Finset.univ.filter fun y : Fin h → ZMod 2 => wt y = 0) = {0} := by
      ext y; simp [wt_eq_zero_iff]
    rw [hf, Finset.sum_singleton]
  rw [h0sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hp0 : missProb u v c uT vT y = 0
  · simp [hp0]
  · have hpos : 0 < missProb u v c uT vT y :=
      lt_of_le_of_ne (missProb_nonneg u v c uT vT y) (Ne.symm hp0)
    have hle := hshort y hpos
    have hcases : wt y = 0 ∨ wt y = 1 ∨ wt y = 2 := by omega
    rcases hcases with hw | hw | hw <;> rw [hw] <;> simp <;> ring

/-- Helper: first moment formula `E[2^{|Y|}] = 2 - p(0) + 2 P₂` when all reachable masks have weight `≤ 2`. -/
private lemma short_first_moment {h : ℕ} (u v : Fin h → (Fin h → ZMod 2)) (c uT vT : Fin h → ZMod 2)
    (hshort : ∀ y : Fin h → ZMod 2, 0 < missProb u v c uT vT y → wt y ≤ 2) :
    ∑ y : Fin h → ZMod 2, missProb u v c uT vT y * (2 : ℚ) ^ wt y =
      2 - missProb u v c uT vT 0 +
      2 * ∑ y ∈ Finset.univ.filter (fun y : Fin h → ZMod 2 => wt y = 2), missProb u v c uT vT y := by
  have h1 := sum_missProb_eq_one u v c uT vT
  have h2 : (2 : ℚ) = ∑ y : Fin h → ZMod 2, missProb u v c uT vT y * 2 := by
    rw [← Finset.sum_mul, h1, one_mul]
  conv_rhs => lhs; lhs; rw [h2]
  rw [Finset.mul_sum, Finset.sum_filter]
  have h0sum : missProb u v c uT vT 0 =
      ∑ y : Fin h → ZMod 2, if wt y = 0 then missProb u v c uT vT y else 0 := by
    rw [← Finset.sum_filter]
    have hf : (Finset.univ.filter fun y : Fin h → ZMod 2 => wt y = 0) = {0} := by
      ext y; simp [wt_eq_zero_iff]
    rw [hf, Finset.sum_singleton]
  rw [h0sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hp0 : missProb u v c uT vT y = 0
  · simp [hp0]
  · have hpos : 0 < missProb u v c uT vT y :=
      lt_of_le_of_ne (missProb_nonneg u v c uT vT y) (Ne.symm hp0)
    have hle := hshort y hpos
    have hcases : wt y = 0 ∨ wt y = 1 ∨ wt y = 2 := by omega
    rcases hcases with hw | hw | hw <;> rw [hw] <;> simp <;> ring

/-- Strengthened `r = 3` impossibility lemma: when `0` is reachable, `r = 3`, no long mask is
reachable, and combined singleton multiplicity is `≥ 5` (forced by `score ≥ 1/2`), `|I| = 2` is impossible! -/
private lemma r3_short_not_two_singletons {h : ℕ} {u v : Fin h → (Fin h → ZMod 2)}
    (hu : ∀ j k : Fin h, j.1 ≤ k.1 → u j k = 0)
    (hv : ∀ j k : Fin h, j.1 ≤ k.1 → v j k = 0)
    {c uT vT : Fin h → ZMod 2}
    (hr3 : colRank u v uT vT 0 = 3)
    (h0pos : 0 < missProb u v c uT vT 0)
    (hshort : ∀ y : Fin h → ZMod 2, 0 < missProb u v c uT vT y → wt y ≤ 2)
    {a b : Fin h} (hab : a.1 < b.1)
    (ha : 0 < maskMult u v c uT vT (unitVec a))
    (hb : 0 < maskMult u v c uT vT (unitVec b))
    (hI_only : ∀ j : Fin h, 0 < maskMult u v c uT vT (unitVec j) → j = a ∨ j = b)
    (hsum5 : 5 ≤ maskMult u v c uT vT (unitVec a) + maskMult u v c uT vT (unitVec b)) :
    False := by
  classical
  have ha_mem : unitVec a ∈ LinearMap.range (colMap u v uT vT 0) :=
    mem_range_of_zero_reach hu hv h0pos ((maskMult_pos_iff hu hv c uT vT (unitVec a)).mp ha)
  have hb_mem : unitVec b ∈ LinearMap.range (colMap u v uT vT 0) :=
    mem_range_of_zero_reach hu hv h0pos ((maskMult_pos_iff hu hv c uT vT (unitVec b)).mp hb)
  -- Step 1: `colRank (unitVec a) ≥ 2` by projecting onto coordinates `(a, b)`
  have hra_ge2 : 2 ≤ colRank u v uT vT (unitVec a) := by
    let proj : (Fin h → ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
      { toFun := fun w => (w a, w b)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    -- Both `u a` and `v a` vanish on `(a, b)`, so `proj` has the same image on `range (colMap (unitVec a))` as on `range (colMap 0)`!
    have hsurj : ∀ p : ZMod 2 × ZMod 2, ∃ w ∈ LinearMap.range (colMap u v uT vT (unitVec a)), proj w = p := by
      intro p
      have hp0 : p.1 • unitVec a + p.2 • unitVec b ∈ LinearMap.range (colMap u v uT vT 0) :=
        Submodule.add_mem _ (Submodule.smul_mem _ _ ha_mem) (Submodule.smul_mem _ _ hb_mem)
      rcases hp0 with ⟨ξ, hξ⟩
      refine ⟨colMap u v uT vT (unitVec a) ξ, ⟨ξ, rfl⟩, ?_⟩
      have hdiff : colMap u v uT vT 0 ξ + colMap u v uT vT (unitVec a) ξ =
          (ξ.2 a).1 • u a + (ξ.2 a).2 • v a := by
        ext k
        simp only [colMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        have hsum_diff : (∑ j : Fin h, if (0 : Fin h → ZMod 2) j = 0 then (ξ.2 j).1 * u j k + (ξ.2 j).2 * v j k else 0) +
            (∑ j : Fin h, if unitVec a j = 0 then (ξ.2 j).1 * u j k + (ξ.2 j).2 * v j k else 0) =
            (ξ.2 a).1 * u a k + (ξ.2 a).2 * v a k := by
          rw [← Finset.sum_add_distrib, Finset.sum_eq_single a]
          · simp [unitVec]
          · intro j _ hja; simp [unitVec, Pi.single_eq_of_ne hja]
          · intro habs; exact absurd (Finset.mem_univ a) habs
        simp only [apply_ite (fun f : Fin h → ZMod 2 => f k), Pi.zero_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        calc ξ.1.1 * uT k + ξ.1.2 * vT k +
              (∑ j : Fin h, if (0 : Fin h → ZMod 2) j = 0 then (ξ.2 j).1 * u j k + (ξ.2 j).2 * v j k else 0) +
            (ξ.1.1 * uT k + ξ.1.2 * vT k +
              ∑ j : Fin h, if unitVec a j = 0 then (ξ.2 j).1 * u j k + (ξ.2 j).2 * v j k else 0)
            = ((ξ.1.1 * uT k + ξ.1.2 * vT k) + (ξ.1.1 * uT k + ξ.1.2 * vT k)) +
              ((∑ j : Fin h, if (0 : Fin h → ZMod 2) j = 0 then (ξ.2 j).1 * u j k + (ξ.2 j).2 * v j k else 0) +
               ∑ j : Fin h, if unitVec a j = 0 then (ξ.2 j).1 * u j k + (ξ.2 j).2 * v j k else 0) := by ring
          _ = (ξ.2 a).1 * u a k + (ξ.2 a).2 * v a k := by rw [z2_add_self, zero_add, hsum_diff]
      have hpa : colMap u v uT vT (unitVec a) ξ a = p.1 := by
        have h1 := congrFun hdiff a
        have h2 := congrFun hξ a
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu a a le_rfl, hv a a le_rfl,
          mul_zero, add_zero, unitVec, Pi.single_eq_same,
          Pi.single_eq_of_ne (show a ≠ b from fun heq => by subst heq; omega), mul_one] at h1 h2
        rw [h2] at h1
        exact ((z2_eq_iff_add_eq_zero _ _).mpr h1).symm
      have hpb : colMap u v uT vT (unitVec a) ξ b = p.2 := by
        have h1 := congrFun hdiff b
        have h2 := congrFun hξ b
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu a b (by omega), hv a b (by omega),
          mul_zero, add_zero, unitVec, Pi.single_eq_same,
          Pi.single_eq_of_ne (show b ≠ a from fun heq => by subst heq; omega), mul_one, zero_add] at h1 h2
        rw [h2] at h1
        exact ((z2_eq_iff_add_eq_zero _ _).mpr h1).symm
      exact Prod.ext hpa hpb
    -- Surjectivity of `proj` restricted to `range (colMap (unitVec a))` gives finrank ≥ 2
    let f := proj.comp (LinearMap.range (colMap u v uT vT (unitVec a))).subtype
    have hf_surj : Function.Surjective f := fun p => by
      rcases hsurj p with ⟨w, hw, hp⟩
      exact ⟨⟨w, hw⟩, hp⟩
    have hfr := LinearMap.finrank_range_add_finrank_ker f
    have hrange_eq : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hf_surj
    rw [hrange_eq, finrank_top] at hfr
    have hfin2 : Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) = 2 := by
      rw [Module.finrank_prod, Module.finrank_self]
    unfold colRank; omega
  have hma_le2 : maskMult u v c uT vT (unitVec a) ≤ 2 := by
    unfold maskMult
    split_ifs
    · have : colRank u v uT vT 0 - colRank u v uT vT (unitVec a) ≤ 1 := by omega
      calc 2 ^ (colRank u v uT vT 0 - colRank u v uT vT (unitVec a))
          ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) this
        _ = 2 := by norm_num
    · omega
  -- Step 2: `colRank (unitVec b) ≥ 1` (since `unitVec b ∈ range (colMap 0)` hits coord `b`) and `colRank (unitVec b) ≤ 1` (since `mult b ≥ 3 ⇒ = 4`)
  have hrb_ge1 : 1 ≤ colRank u v uT vT (unitVec b) := by
    by_contra hlt
    have hrb0 : colRank u v uT vT (unitVec b) = 0 := by omega
    have hbot : LinearMap.range (colMap u v uT vT (unitVec b)) = ⊥ :=
      Submodule.finrank_eq_zero.mp hrb0
    rcases hb_mem with ⟨ξ, hξ⟩
    have h0 : colMap u v uT vT (unitVec b) ξ = 0 := by
      have hm : colMap u v uT vT (unitVec b) ξ ∈ LinearMap.range (colMap u v uT vT (unitVec b)) := ⟨ξ, rfl⟩
      rwa [hbot, Submodule.mem_bot] at hm
    have hb1 := congrFun hξ b
    have hb0 := congrFun h0 b
    simp only [colMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, unitVec, Pi.single_eq_same, ↓reduceIte] at hb1
    simp only [colMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hb0
    have hsum0 : (∑ c : Fin h, (if unitVec b c = 0 then
          (ξ.2 c).1 • u c + (ξ.2 c).2 • v c else 0) b) =
        ∑ j : Fin h, if unitVec b j = 0 then
          (ξ.2 j).1 * u j b + (ξ.2 j).2 * v j b else 0 :=
      Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [hsum0] at hb0
    have hsum_eq : (∑ j : Fin h, ((ξ.2 j).1 * u j b + (ξ.2 j).2 * v j b)) =
        ∑ j : Fin h, if unitVec b j = 0 then
          (ξ.2 j).1 * u j b + (ξ.2 j).2 * v j b else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hjb : j = b
      · rw [hjb]; simp [hu b b le_rfl, hv b b le_rfl]
      · simp [unitVec, hjb]
    rw [hsum_eq, hb0] at hb1
    exact absurd hb1 (by decide)
  have hrb_eq1 : colRank u v uT vT (unitVec b) = 1 := by
    have hmb_ge3 : 3 ≤ maskMult u v c uT vT (unitVec b) := by omega
    unfold maskMult at hmb_ge3
    split_ifs at hmb_ge3
    · by_contra hne1
      have hge2 : 2 ≤ colRank u v uT vT (unitVec b) := by omega
      have : colRank u v uT vT 0 - colRank u v uT vT (unitVec b) ≤ 1 := by omega
      have hle2 : 2 ^ (colRank u v uT vT 0 - colRank u v uT vT (unitVec b)) ≤ 2 := by
        calc _ ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) this
          _ = 2 := by norm_num
      omega
    · omega
  -- Step 3: `range (colMap (unitVec b))` is 1-dim `{0, w}` with `w b = 1`, so `u j = v j = 0` for all `j < b`!
  set Wb := LinearMap.range (colMap u v uT vT (unitVec b))
  have hWb_nonzero : ∃ w ∈ Wb, w ≠ 0 := by
    by_contra hall0; push Not at hall0
    have hbot : Wb = ⊥ := eq_bot_iff.mpr fun w hw => hall0 w hw
    have : colRank u v uT vT (unitVec b) = 0 := by unfold colRank; change Module.finrank (ZMod 2) Wb = 0; rw [hbot]; simp
    omega
  rcases hWb_nonzero with ⟨w, hwWb, hw_ne0⟩
  have hWb_span : Wb = Submodule.span (ZMod 2) {w} := by
    have hle : Submodule.span (ZMod 2) {w} ≤ Wb := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwWb)
    have hrk1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {w}) = 1 :=
      finrank_span_singleton hw_ne0
    exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hrk1]; exact hrb_eq1.symm)).symm
  have hWb_mem_iff : ∀ z : Fin h → ZMod 2, z ∈ Wb ↔ z = 0 ∨ z = w := by
    intro z
    rw [hWb_span, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨r, rfl⟩
      rcases z2_eq_zero_or_one r with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
  have hrange_split : LinearMap.range (colMap u v uT vT 0) = Wb ⊔ Submodule.span (ZMod 2) {u b, v b} := by
    rw [range_colMap_eq_span_colVec, show Wb = LinearMap.range (colMap u v uT vT (unitVec b)) from rfl,
        range_colMap_eq_span_colVec, ← Submodule.span_union]
    congr 1; ext z; constructor
    · rintro ⟨i, _, rfl⟩
      cases i with
      | inl bl => left; exact ⟨.inl bl, trivial, rfl⟩
      | inr kb =>
          rcases kb with ⟨k, bl⟩
          by_cases hkb : k = b
          · subst hkb; right; cases bl <;> simp [colVec]
          · left; exact ⟨.inr (k, bl), by simp [unitVec, hkb], rfl⟩
    · rintro (⟨i, _, rfl⟩ | hz)
      · exact ⟨i, by cases i <;> simp, rfl⟩
      · rcases hz with rfl | rfl
        · exact ⟨.inr (b, false), rfl, rfl⟩
        · exact ⟨.inr (b, true), rfl, rfl⟩
  have hwb1 : w b = 1 := by
    rcases z2_eq_zero_or_one (w b) with hwb0 | hwb1
    · exfalso
      have hle_ker : LinearMap.range (colMap u v uT vT 0) ≤ LinearMap.ker (LinearMap.proj b) := by
        rw [hrange_split]
        refine sup_le ?_ (Submodule.span_le.mpr ?_)
        · intro z hz
          rcases (hWb_mem_iff z).mp hz with rfl | rfl <;> simp [hwb0]
        · rintro z (rfl | rfl) <;> simp [hu b b le_rfl, hv b b le_rfl]
      have h0 : unitVec b b = 0 := hle_ker hb_mem
      simp [unitVec] at h0
    · exact hwb1
  -- Every gate `j < b` has `u j = 0` and `v j = 0`!
  have huv_lt_zero : ∀ j : Fin h, j.1 < b.1 → u j = 0 ∧ v j = 0 := by
    intro j hjb
    have huj_mem : u j ∈ Wb := by
      rw [show Wb = LinearMap.range (colMap u v uT vT (unitVec b)) from rfl, range_colMap_eq_span_colVec]
      exact Submodule.subset_span ⟨.inr (j, false), by
        have hne : j ≠ b := fun heq => by subst heq; omega
        simp [unitVec, hne], rfl⟩
    have hvj_mem : v j ∈ Wb := by
      rw [show Wb = LinearMap.range (colMap u v uT vT (unitVec b)) from rfl, range_colMap_eq_span_colVec]
      exact Submodule.subset_span ⟨.inr (j, true), by
        have hne : j ≠ b := fun heq => by subst heq; omega
        simp [unitVec, hne], rfl⟩
    constructor
    · rcases (hWb_mem_iff (u j)).mp huj_mem with h0 | hw
      · exact h0
      · have h1 := congrFun hw b
        rw [hu j b (by omega), hwb1] at h1; exact absurd h1 (by decide)
    · rcases (hWb_mem_iff (v j)).mp hvj_mem with h0 | hw
      · exact h0
      · have h1 := congrFun hw b
        rw [hv j b (by omega), hwb1] at h1; exact absurd h1 (by decide)
  -- Step 4: `P := span {u b, v b}` has dimension 2, contains `unitVec a`, and EVERY vector in `P` is reachable!
  set P := Submodule.span (ZMod 2) ({u b, v b} : Set (Fin h → ZMod 2))
  have hP_supp : ∀ y ∈ P, ∀ j : Fin h, b.1 ≤ j.1 → y j = 0 := by
    intro y hy j hbj
    have hle : P ≤ LinearMap.ker (LinearMap.proj j) := by
      rw [Submodule.span_le]; rintro z (rfl | rfl)
      · exact hu b j hbj
      · exact hv b j hbj
    exact hle hy
  have hP_dim : Module.finrank (ZMod 2) P = 2 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq Wb P
    rw [← hrange_split] at h1
    have hP_le2 : Module.finrank (ZMod 2) P ≤ 2 := by
      calc Module.finrank (ZMod 2) P
          ≤ (({u b, v b} : Set (Fin h → ZMod 2)).toFinset).card := finrank_span_le_card _
        _ ≤ ({u b, v b} : Finset (Fin h → ZMod 2)).card := by
            refine Finset.card_le_card fun x hx => ?_
            simpa using hx
        _ ≤ 2 := Finset.card_le_two
    have : colRank u v uT vT 0 = Module.finrank (ZMod 2) (LinearMap.range (colMap u v uT vT 0)) := rfl
    have : colRank u v uT vT (unitVec b) = Module.finrank (ZMod 2) Wb := rfl
    omega
  have ha_in_P : unitVec a ∈ P := by
    rw [hrange_split, Submodule.mem_sup] at ha_mem
    rcases ha_mem with ⟨z, hzWb, y, hyP, hzy⟩
    rcases (hWb_mem_iff z).mp hzWb with rfl | rfl
    · rw [zero_add] at hzy; rwa [← hzy]
    · exfalso
      have hb_coord := congrFun hzy b
      simp only [Pi.add_apply, hwb1, hP_supp y hyP b le_rfl, add_zero, unitVec,
        Pi.single_eq_of_ne (show b ≠ a from fun heq => by subst heq; omega)] at hb_coord
      exact absurd hb_coord (by decide)
  have hP_reach : ∀ y ∈ P, 0 < missProb u v c uT vT y := by
    intro y hyP
    refine missProb_pos_of_mem_range_eq_rank hu hv h0pos (by rw [hrange_split]; exact Submodule.mem_sup_right hyP) ?_
    have hcol_eq : colMap u v uT vT y = colMap u v uT vT 0 := by
      apply LinearMap.ext; intro ξ; funext k
      simp only [colMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Finset.sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hjb : j.1 < b.1
      · simp [(huv_lt_zero j hjb).1, (huv_lt_zero j hjb).2]
      · simp [hP_supp y hyP j (by omega)]
    unfold colRank; rw [hcol_eq]
  -- Step 5: `card P = 4`, so pick `z ∈ P` with `z ≠ 0` and `z ≠ unitVec a`; then either `z` or `z + unitVec a` is a 3rd singleton!
  have hP_card : Fintype.card P = 4 := by
    have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := P)
    rw [ZMod.card, hP_dim] at hc; exact hc
  have hz_ex : ∃ z ∈ P, z ≠ 0 ∧ z ≠ unitVec a := by
    have hgt : 2 < Fintype.card P := by omega
    have hne : (Finset.univ \ ({⟨0, P.zero_mem⟩, ⟨unitVec a, ha_in_P⟩} : Finset P)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : (Finset.univ : Finset P) ⊆ {⟨0, P.zero_mem⟩, ⟨unitVec a, ha_in_P⟩} :=
        Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hc := Finset.card_le_card hsub
      rw [Finset.card_univ] at hc
      have h2 : ({⟨0, P.zero_mem⟩, ⟨unitVec a, ha_in_P⟩} : Finset P).card ≤ 2 := Finset.card_le_two
      omega
    rcases hne with ⟨⟨z, hzP⟩, hz⟩
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      Subtype.mk.injEq, not_or] at hz
    exact ⟨z, hzP, hz.1, hz.2⟩
  rcases hz_ex with ⟨z, hzP, hz0, hza⟩
  have hzaP : z + unitVec a ∈ P := P.add_mem hzP ha_in_P
  have hz_wt : wt z ≤ 2 := hshort z (hP_reach z hzP)
  have hza_wt : wt (z + unitVec a) ≤ 2 := hshort (z + unitVec a) (hP_reach (z + unitVec a) hzaP)
  have hz_pos : 1 ≤ wt z := by
    by_contra hlt; exact hz0 (wt_eq_zero_iff.mp (by omega))
  have hza_ne0 : z + unitVec a ≠ 0 := by
    intro h0'; apply hza; ext k
    have hk := congrFun h0' k; simp only [Pi.add_apply, Pi.zero_apply] at hk
    exact (z2_eq_iff_add_eq_zero _ _).mpr hk
  have hza_pos : 1 ≤ wt (z + unitVec a) := by
    by_contra hlt; exact hza_ne0 (wt_eq_zero_iff.mp (by omega))
  have hmod := wt_add_mod_two z (unitVec a)
  rw [wt_unitVec] at hmod
  -- Since `wt z, wt (z + e_a) ∈ {1, 2}` and have opposite parity, one of them has weight 1!
  have hthird : ∃ y ∈ P, wt y = 1 ∧ y ≠ unitVec a := by
    by_cases h1 : wt z = 1
    · exact ⟨z, hzP, h1, hza⟩
    · have h2 : wt z = 2 := by omega
      have h1' : wt (z + unitVec a) = 1 := by omega
      refine ⟨z + unitVec a, hzaP, h1', ?_⟩
      intro heq
      apply hz0; ext k
      have hk := congrFun heq k; simp only [Pi.add_apply] at hk
      have := congrArg (fun t => t + unitVec a k) hk
      simpa [add_assoc] using this
  rcases hthird with ⟨y, hyP, hy1, hya⟩
  rcases wt_eq_one_iff.mp hy1 with ⟨j, rfl⟩
  have hj_mult : 0 < maskMult u v c uT vT (unitVec j) :=
    (maskMult_pos_iff hu hv c uT vT (unitVec j)).mpr (hP_reach (unitVec j) hyP)
  rcases hI_only j hj_mult with hja' | hjb'
  · exact hya (by rw [hja'])
  · rw [hjb'] at hyP
    have hb0 := hP_supp (unitVec b) hyP b le_rfl
    simp [unitVec] at hb0

/-- **Single-Expression Classification Theorem (`single_expr_classify`):**
Every triangular expression with `E[2^{-|Y|}] ≥ 1/2` falls cleanly into `ExprClass`:
either `long`, `nonExcShort`, or `excShort`. -/
theorem single_expr_classify {h : ℕ} {u v : Fin h → (Fin h → ZMod 2)}
    (hu : ∀ j k : Fin h, j.1 ≤ k.1 → u j k = 0)
    (hv : ∀ j k : Fin h, j.1 ≤ k.1 → v j k = 0)
    {c uT vT : Fin h → ZMod 2}
    (hscore : (1 / 2 : ℚ) ≤ ∑ y : Fin h → ZMod 2, missProb u v c uT vT y * ((2 : ℚ) ^ wt y)⁻¹) :
    ExprClass u v c uT vT := by
  classical
  set r := colRank u v uT vT 0
  rcases rank_le_three_of_score hu hv hscore with ⟨hr3, hp0_case⟩
  by_cases h0eq : missProb u v c uT vT 0 = 0
  · -- Zero unreachable: only singletons occur, `r ≤ 2`, support size `≤ 3`, `E[4^|Y|] = 4 ≤ 53/8`
    rcases hp0_case h0eq with ⟨hr2, hall1⟩
    have hshort : ∀ y, 0 < missProb u v c uT vT y → wt y ≤ 2 := fun y hy => by
      have := hall1 y hy; omega
    have hsupp : (Finset.univ.filter fun j : Fin h =>
        ∃ y : Fin h → ZMod 2, 0 < missProb u v c uT vT y ∧ y j ≠ 0).card ≤ 3 := by
      set S := Finset.univ.filter fun j : Fin h =>
        ∃ y : Fin h → ZMod 2, 0 < missProb u v c uT vT y ∧ y j ≠ 0
      have hS_aff : ∀ j ∈ S, unitVec j + (allOnes h + c) ∈ LinearMap.range (colMap u v uT vT 0) := by
        intro j hj
        rcases (Finset.mem_filter.mp hj).2 with ⟨y, hy, hyj⟩
        rcases wt_eq_one_iff.mp (hall1 y hy) with ⟨k, rfl⟩
        have hjk : j = k := by
          by_contra hne; exact hyj (by simp [unitVec, Pi.single_eq_of_ne hne])
        subst hjk
        exact mem_range_full_of_missProb_pos hu hv hy
      have hc := card_unitVec_in_affine_le (LinearMap.range (colMap u v uT vT 0)) (allOnes h + c) S hS_aff
      have : r = Module.finrank (ZMod 2) (LinearMap.range (colMap u v uT vT 0)) := rfl
      omega
    have hm2 : ∑ y : Fin h → ZMod 2, missProb u v c uT vT y * (4 : ℚ) ^ wt y ≤ 53 / 8 := by
      rw [short_second_moment u v c uT vT hshort, h0eq]
      have hP2 : ∑ y ∈ Finset.univ.filter (fun y : Fin h → ZMod 2 => wt y = 2),
          missProb u v c uT vT y = 0 := by
        refine Finset.sum_eq_zero fun y hy => ?_
        by_contra hne
        have hpos := lt_of_le_of_ne (missProb_nonneg u v c uT vT y) (Ne.symm hne)
        have := hall1 y hpos
        have := (Finset.mem_filter.mp hy).2
        omega
      rw [hP2]; norm_num
    exact ExprClass.nonExcShort hshort hsupp hm2
  · -- Zero is reachable (`0 < missProb 0`)
    have h0pos : 0 < missProb u v c uT vT 0 :=
      lt_of_le_of_ne (missProb_nonneg u v c uT vT 0) (Ne.symm h0eq)
    have h0mpos : 0 < maskMult u v c uT vT 0 := (maskMult_pos_iff hu hv c uT vT 0).mpr h0pos
    have hm0 : maskMult u v c uT vT 0 = 1 := by
      unfold maskMult
      rw [ite_eq_left_iff.mpr fun h => absurd ((missProb_pos_iff hu hv c uT vT 0).mp h0pos) h]
      simp
    have hp0_val : missProb u v c uT vT 0 = ((2 : ℚ) ^ r)⁻¹ := by
      rw [missProb_eq hu hv]
      rw [ite_eq_left_iff.mpr fun h => absurd ((missProb_pos_iff hu hv c uT vT 0).mp h0pos) h]
    have hineq := score_ge_half_nat_ineq hu hv hscore h0pos
    set M1 := ∑ y ∈ Finset.univ.filter (fun y : Fin h → ZMod 2 => wt y = 1), maskMult u v c uT vT y
    set M2 := ∑ y ∈ Finset.univ.filter (fun y : Fin h → ZMod 2 => wt y = 2), maskMult u v c uT vT y
    set M3 := ∑ y ∈ Finset.univ.filter (fun y : Fin h → ZMod 2 => 3 ≤ wt y), maskMult u v c uT vT y
    have hpart : 1 + M1 + M2 + M3 = 2 ^ r := by
      rw [← sum_maskMult_eq_pow hu hv c uT vT]
      have hsum_all : ∑ y : Fin h → ZMod 2, maskMult u v c uT vT y =
          (∑ y ∈ Finset.univ.filter (fun y : Fin h → ZMod 2 => wt y = 0), maskMult u v c uT vT y) +
          M1 + M2 + M3 := by
        dsimp only [M1, M2, M3]
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases h0' : wt y = 0
        · rw [h0']; norm_num
        · by_cases h1' : wt y = 1
          · rw [h1']; norm_num
          · by_cases h2' : wt y = 2
            · rw [h2']; norm_num
            · have h3' : 3 ≤ wt y := by omega
              simp only [h0', h1', h2', h3', ↓reduceIte, zero_add]
      have h0sum : ∑ y ∈ Finset.univ.filter (fun y : Fin h → ZMod 2 => wt y = 0), maskMult u v c uT vT y = 1 := by
        have hf : (Finset.univ.filter fun y : Fin h → ZMod 2 => wt y = 0) = {0} := by
          ext y; simp [wt_eq_zero_iff]
        rw [hf, Finset.sum_singleton, hm0]
      rw [hsum_all, h0sum]
    let I : Finset (Fin h) := Finset.univ.filter fun j : Fin h => 0 < maskMult u v c uT vT (unitVec j)
    have hI_spec : ∀ j ∈ I, 0 < maskMult u v c uT vT (unitVec j) := fun j hj => (Finset.mem_filter.mp hj).2
    have hM1_I : M1 = ∑ j ∈ I, maskMult u v c uT vT (unitVec j) := by
      have hsub : M1 = ∑ j : Fin h, maskMult u v c uT vT (unitVec j) := by
        refine Finset.sum_bij (fun y hy => Classical.choose (wt_eq_one_iff.mp (Finset.mem_filter.mp hy).2))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro y₁ hy₁ y₂ hy₂ heq
          have h1 := Classical.choose_spec (wt_eq_one_iff.mp (Finset.mem_filter.mp hy₁).2)
          have h2 := Classical.choose_spec (wt_eq_one_iff.mp (Finset.mem_filter.mp hy₂).2)
          rw [h1, h2, heq]
        · intro j _
          refine ⟨unitVec j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, wt_unitVec j⟩, ?_⟩
          set k := Classical.choose (wt_eq_one_iff.mp (wt_unitVec j))
          have hspec : unitVec j = unitVec k := Classical.choose_spec (wt_eq_one_iff.mp (wt_unitVec j))
          by_contra hne
          have h0' : unitVec j j = unitVec k j := congrFun hspec j
          dsimp only [unitVec] at h0'
          rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)] at h0'
          exact absurd h0' (by decide)
        · intro y hy
          have hspec := Classical.choose_spec (wt_eq_one_iff.mp (Finset.mem_filter.mp hy).2)
          conv_lhs => rw [hspec]
      rw [hsub]
      symm
      refine Finset.sum_subset (Finset.subset_univ I) fun j _ hj => ?_
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hj
      exact hj
    have hI_le_r : I.card ≤ r := by
      refine card_unitVec_in_subspace_le (LinearMap.range (colMap u v uT vT 0)) I ?_
      intro j hj
      exact mem_range_of_zero_reach hu hv h0pos
        ((maskMult_pos_iff hu hv c uT vT (unitVec j)).mp (hI_spec j hj))
    rcases singleton_pivot_budget hu hv c uT vT with ⟨b, hb_le, _, hmult_le, hbudget⟩
    -- Split on whether a long mask exists (`M3 > 0` vs `M3 = 0`)
    by_cases hM3 : 0 < M3
    · -- LONG MASK CASE!
      have hM3_eq1 : M3 = 1 := by omega
      have hM2_eq0 : M2 = 0 := by omega
      -- Extract the unique long mask `L` with `maskMult L = 1`
      have hL_ex : ∃ L : Fin h → ZMod 2, 3 ≤ wt L ∧ maskMult u v c uT vT L = 1 := by
        have hne : (Finset.univ.filter fun y : Fin h → ZMod 2 => 3 ≤ wt y ∧ 0 < maskMult u v c uT vT y).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have : M3 = 0 := Finset.sum_eq_zero fun y hy => by
            by_contra hne0
            have hmem : y ∈ Finset.univ.filter fun y : Fin h → ZMod 2 => 3 ≤ wt y ∧ 0 < maskMult u v c uT vT y :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2, Nat.pos_of_ne_zero hne0⟩
            rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
          omega
        rcases hne with ⟨L, hL⟩
        rcases (Finset.mem_filter.mp hL).2 with ⟨hLwt, hLpos⟩
        have hLle : maskMult u v c uT vT L ≤ M3 :=
          Finset.single_le_sum (f := maskMult u v c uT vT) (fun _ _ => Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLwt⟩)
        exact ⟨L, hLwt, by omega⟩
      rcases hL_ex with ⟨L, hLwt, hLm1⟩
      have hL_reach : 0 < missProb u v c uT vT L := (maskMult_pos_iff hu hv c uT vT L).mp (by omega)
      have hL_rk : colRank u v uT vT L = r := by
        unfold maskMult at hLm1
        have hmem := (missProb_pos_iff hu hv c uT vT L).mp hL_reach
        rw [ite_eq_left_iff.mpr fun h => absurd hmem h] at hLm1
        have hle := colRank_le_full u v uT vT L
        have h0' : r - colRank u v uT vT L = 0 := by
          by_contra hne0
          have : 2 ≤ 2 ^ (r - colRank u v uT vT L) :=
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (r - colRank u v uT vT L) := Nat.pow_le_pow_right (by omega) (by omega)
          change 2 ^ (r - colRank u v uT vT L) = 1 at hLm1
          omega
        omega
      have hpL_eq : missProb u v c uT vT L = missProb u v c uT vT 0 := by
        rw [missProb_eq hu hv, hp0_val,
            ite_eq_left_iff.mpr fun h => absurd ((missProb_pos_iff hu hv c uT vT L).mp hL_reach) h,
            hL_rk]
      have hr_ge1 : 1 ≤ r := by
        by_contra hr0
        have : r = 0 := by omega
        rw [this] at hpart; omega
      have hpL_le : missProb u v c uT vT L ≤ 1 / 2 := by
        rw [hpL_eq, hp0_val, one_div]
        exact inv_anti₀ (by norm_num) (by
          calc (2 : ℚ) = (2 : ℚ) ^ 1 := by norm_num
            _ ≤ (2 : ℚ) ^ r := pow_le_pow_right₀ (by norm_num) hr_ge1)
      -- Rule out `r = 3` in the long case!
      have hr_le2 : r ≤ 2 := by
        by_contra hgt
        have hr_eq3 : r = 3 := by omega
        have hM1_eq6 : M1 = 6 := by rw [hr_eq3] at hpart; omega
        have hI_cases : I.card = 0 ∨ I.card = 1 ∨ I.card = 2 ∨ I.card = 3 := by omega
        rcases hI_cases with hI0 | hI1 | hI2 | hI3
        · have : I = ∅ := Finset.card_eq_zero.mp hI0
          rw [this, Finset.sum_empty] at hM1_I; omega
        · rcases Finset.card_eq_one.mp hI1 with ⟨j, hIeq⟩
          rw [hIeq, Finset.sum_singleton] at hM1_I
          have hle4 : maskMult u v c uT vT (unitVec j) ≤ 4 := by
            calc _ ≤ 2 ^ b j := hmult_le j
              _ ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) (hb_le j)
              _ = 4 := by norm_num
          omega
        · have hB := hbudget I hI_spec (Or.inl (by omega))
          have hmb : 2 * M1 ≤ 2 * I.card + 3 * (r - 1) := by
            rw [hM1_I]
            calc 2 * ∑ j ∈ I, maskMult u v c uT vT (unitVec j)
                = ∑ j ∈ I, 2 * maskMult u v c uT vT (unitVec j) := Finset.mul_sum _ _ _
              _ ≤ ∑ j ∈ I, 2 * 2 ^ b j := Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left 2 (hmult_le j)
              _ ≤ ∑ j ∈ I, (2 + 3 * b j) := Finset.sum_le_sum fun j _ => two_mul_pow_le_of_le_two (hb_le j)
              _ = 2 * I.card + 3 * ∑ j ∈ I, b j := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]; ring
              _ ≤ 2 * I.card + 3 * (r - 1) := by omega
          omega
        · -- `|I| = 3`: unit vectors in `I` span `range (colMap 0)`, so `L = ∑_{j ∈ I} e_j`, hence `supp(e_j) ⊆ supp(L)`, forcing `colRank (e_j) = 3` and `M1 = 3 < 6`!
          have hspanI : Submodule.span (ZMod 2) (Set.range fun j : I => unitVec j.1) =
              LinearMap.range (colMap u v uT vT 0) := by
            have hle : Submodule.span (ZMod 2) (Set.range fun j : I => unitVec j.1) ≤
                LinearMap.range (colMap u v uT vT 0) := by
              rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
              exact mem_range_of_zero_reach hu hv h0pos
                ((maskMult_pos_iff hu hv c uT vT (unitVec j.1)).mp (hI_spec j.1 j.2))
            have hli : LinearIndependent (ZMod 2) (fun j : I => unitVec j.1) := by
              rw [Fintype.linearIndependent_iff]; intro f hf j
              have hj := congrFun hf j.1
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
              rw [Finset.sum_eq_single j] at hj
              · simpa [unitVec] using hj
              · intro k _ hkj; simp [unitVec, Pi.single_eq_of_ne (show j.1 ≠ k.1 from fun e => hkj (Subtype.ext e.symm))]
              · intro habs; exact absurd (Finset.mem_univ j) habs
            have hrkI : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun j : I => unitVec j.1)) = 3 := by
              rw [finrank_span_eq_card hli, Fintype.card_coe, hI3]
            exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hrkI]; exact hr_eq3.symm)
          have hL_in : L ∈ Submodule.span (ZMod 2) (Set.range fun j : I => unitVec j.1) := by
            rw [hspanI]; exact mem_range_of_zero_reach hu hv h0pos hL_reach
          have hL_sub : (Finset.univ.filter fun j : Fin h => L j ≠ 0) ⊆ I := by
            intro j hj
            rw [Submodule.mem_span_range_iff_exists_fun] at hL_in
            rcases hL_in with ⟨coeff, hcoeff⟩
            by_contra hjnot
            have hLj := congrFun hcoeff j
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hLj
            have h0' : (∑ k : I, coeff k * unitVec k.1 j) = 0 :=
              Finset.sum_eq_zero fun k _ => by
                have hne : j ≠ k.1 := fun heq => hjnot (heq ▸ k.2)
                simp [unitVec, Pi.single_eq_of_ne hne]
            rw [h0'] at hLj
            exact (Finset.mem_filter.mp hj).2 hLj.symm
          have hL_eq_I : (Finset.univ.filter fun j : Fin h => L j ≠ 0) = I :=
            Finset.eq_of_subset_of_card_le hL_sub (by change I.card ≤ wt L; omega)
          have hmult1 : ∀ j ∈ I, maskMult u v c uT vT (unitVec j) = 1 := by
            intro j hj
            have hLj : L j ≠ 0 := by
              have : j ∈ Finset.univ.filter fun k : Fin h => L k ≠ 0 := hL_eq_I ▸ hj
              exact (Finset.mem_filter.mp this).2
            have hr_ge : r ≤ colRank u v uT vT (unitVec j) := by
              rw [← hL_rk]
              refine colRank_mono u v uT vT (unitVec j) L fun k hk => ?_
              have hkj : k = j := by by_contra hne; exact hk (by simp [unitVec, Pi.single_eq_of_ne hne])
              subst hkj; exact hLj
            have hr_le := colRank_le_full u v uT vT (unitVec j)
            have hr_eq : colRank u v uT vT (unitVec j) = r := le_antisymm hr_le hr_ge
            have hpos := hI_spec j hj
            have hmem := (missProb_pos_iff hu hv c uT vT (unitVec j)).mp ((maskMult_pos_iff hu hv c uT vT _).mp hpos)
            unfold maskMult
            rw [ite_eq_left_iff.mpr fun h => absurd hmem h]
            change 2 ^ (r - colRank u v uT vT (unitVec j)) = 1
            simp [hr_eq]
          have hM1_eq3 : M1 = 3 := by
            rw [hM1_I, Finset.sum_congr rfl hmult1]; simp [hI3]
          omega
      -- Now `r ∈ {1, 2}`! Check uniqueness of `L`, `wt y ≤ 1` for `y ≠ L`, disjointness, and short support size ≤ 1!
      have huniq_L : ∀ y : Fin h → ZMod 2, 0 < missProb u v c uT vT y → y ≠ L → wt y ≤ 1 := by
        intro y hy hyne
        have hympos : 0 < maskMult u v c uT vT y := (maskMult_pos_iff hu hv c uT vT y).mpr hy
        by_contra hgt1
        by_cases hw2 : wt y = 2
        · have hle : maskMult u v c uT vT y ≤ M2 :=
            Finset.single_le_sum (f := maskMult u v c uT vT) (fun _ _ => Nat.zero_le _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2⟩)
          omega
        · have hw3 : 3 ≤ wt y := by omega
          have hpair : maskMult u v c uT vT L + maskMult u v c uT vT y ≤ M3 := by
            have hsub : ({L, y} : Finset (Fin h → ZMod 2)) ⊆
                Finset.univ.filter (fun z : Fin h → ZMod 2 => 3 ≤ wt z) := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
            calc maskMult u v c uT vT L + maskMult u v c uT vT y
                = ∑ z ∈ ({L, y} : Finset _), maskMult u v c uT vT z := by
                  rw [Finset.sum_pair hyne.symm]
              _ ≤ M3 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
          omega
      have hI_le1 : I.card ≤ 1 := by
        by_cases hr1 : r = 1
        · have hM1_0 : M1 = 0 := by rw [hr1] at hpart; omega
          have hIe : I = ∅ := by
            by_contra hne
            rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨j, hj⟩
            have h1 : maskMult u v c uT vT (unitVec j) ≤ M1 := by
              rw [hM1_I]
              exact Finset.single_le_sum (f := fun k => maskMult u v c uT vT (unitVec k))
                (fun _ _ => Nat.zero_le _) hj
            have := hI_spec j hj; omega
          simp [hIe]
        · have hr2 : r = 2 := by omega
          have hM1_2 : M1 = 2 := by rw [hr2] at hpart; omega
          -- If `|I| = 2`, two singletons span `range (colMap 0)` so every vector has weight ≤ 2, contradicting `wt L ≥ 3`!
          by_contra hgt1
          have hI2 : I.card = 2 := by omega
          rcases Finset.card_eq_two.mp hI2 with ⟨j₁, j₂, hne12, hIeq⟩
          have hspan2 : Submodule.span (ZMod 2) ({unitVec j₁, unitVec j₂} : Set (Fin h → ZMod 2)) =
              LinearMap.range (colMap u v uT vT 0) := by
            have hle : Submodule.span (ZMod 2) ({unitVec j₁, unitVec j₂} : Set (Fin h → ZMod 2)) ≤
                LinearMap.range (colMap u v uT vT 0) := by
              rw [Submodule.span_le]; rintro _ (rfl | rfl)
              · exact mem_range_of_zero_reach hu hv h0pos
                  ((maskMult_pos_iff hu hv c uT vT _).mp (hI_spec j₁ (by rw [hIeq]; simp)))
              · exact mem_range_of_zero_reach hu hv h0pos
                  ((maskMult_pos_iff hu hv c uT vT _).mp (hI_spec j₂ (by rw [hIeq]; simp)))
            have hli : LinearIndependent (ZMod 2) (fun b : Bool => if b then unitVec j₁ else unitVec j₂) := by
              rw [Fintype.linearIndependent_iff]; intro f hf b
              cases b
              · have h2 := congrFun hf j₂
                simp [unitVec, Pi.single_eq_of_ne hne12.symm] at h2; exact h2
              · have h1 := congrFun hf j₁
                simp [unitVec, Pi.single_eq_of_ne hne12] at h1; exact h1
            have hrk2 : Module.finrank (ZMod 2)
                (Submodule.span (ZMod 2) ({unitVec j₁, unitVec j₂} : Set (Fin h → ZMod 2))) = 2 := by
              have hrg : Set.range (fun b : Bool => if b then unitVec j₁ else unitVec j₂) =
                  {unitVec j₁, unitVec j₂} := by
                ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
                constructor
                · rintro ⟨b, rfl⟩; cases b <;> simp
                · rintro (rfl | rfl)
                  · exact ⟨true, rfl⟩
                  · exact ⟨false, rfl⟩
              rw [← hrg, finrank_span_eq_card hli]; simp
            exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hrk2]; exact hr2.symm)
          have hLin : L ∈ Submodule.span (ZMod 2) ({unitVec j₁, unitVec j₂} : Set (Fin h → ZMod 2)) := by
            rw [hspan2]; exact mem_range_of_zero_reach hu hv h0pos hL_reach
          have hLsub : (Finset.univ.filter fun k : Fin h => L k ≠ 0) ⊆ {j₁, j₂} := by
            intro k hk
            by_contra knot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at knot
            have hker : Submodule.span (ZMod 2) ({unitVec j₁, unitVec j₂} : Set (Fin h → ZMod 2)) ≤
                LinearMap.ker (LinearMap.proj k) := by
              rw [Submodule.span_le]; rintro _ (rfl | rfl) <;>
                simp [unitVec, Pi.single_eq_of_ne knot.1, Pi.single_eq_of_ne knot.2]
            exact (Finset.mem_filter.mp hk).2 (hker hLin)
          have hwtL_le2 : wt L ≤ 2 := le_trans (Finset.card_le_card hLsub) Finset.card_le_two
          omega
      -- Every reachable singleton `e_k` has multiplicity 2 (since `r = 2, |I| = 1, M1 = 2`), so `colRank (e_k) = 1 < 2 = colRank L`, hence `L k = 0`!
      have hdisj_I : ∀ j ∈ I, L j = 0 := by
        intro j hj
        have hI1 : I.card = 1 := le_antisymm hI_le1 (Finset.card_pos.mpr ⟨j, hj⟩)
        have hIeq : I = {j} := by
          rcases Finset.card_eq_one.mp hI1 with ⟨k, hk⟩
          have hjk : j = k := by rw [hk] at hj; exact Finset.mem_singleton.mp hj
          subst hjk; exact hk
        have hr2 : r = 2 := by
          by_contra hne2
          have hr1 : r = 1 := by omega
          have hM1_0 : M1 = 0 := by rw [hr1] at hpart; omega
          rw [hIeq, Finset.sum_singleton] at hM1_I
          have := hI_spec j hj; omega
        have hM1_2 : M1 = 2 := by rw [hr2] at hpart; omega
        rw [hIeq, Finset.sum_singleton] at hM1_I
        have hrj_lt : colRank u v uT vT (unitVec j) < r := by
          have hmem := (missProb_pos_iff hu hv c uT vT (unitVec j)).mp ((maskMult_pos_iff hu hv c uT vT _).mp (hI_spec j hj))
          unfold maskMult at hM1_I
          rw [ite_eq_left_iff.mpr fun h => absurd hmem h] at hM1_I
          by_contra hge
          have hsub0 : r - colRank u v uT vT (unitVec j) = 0 := by omega
          have hpow1 : 2 ^ (r - colRank u v uT vT (unitVec j)) = 1 := by rw [hsub0]; norm_num
          change M1 = 2 ^ (r - colRank u v uT vT (unitVec j)) at hM1_I
          omega
        by_contra hLj
        have hle := colRank_mono u v uT vT (unitVec j) L fun k hk => by
          have hkj : k = j := by by_contra hne; exact hk (by simp [unitVec, Pi.single_eq_of_ne hne])
          subst hkj; exact hLj
        omega
      refine ExprClass.long L hLwt hL_reach h0pos hpL_eq hpL_le ?_ ?_
      · intro y hy hyne
        have hw1 := huniq_L y hy hyne
        refine ⟨hw1, fun j hyj => ?_⟩
        have hne0 : y ≠ 0 := fun h0' => hyj (by simp [h0'])
        have hweq1 : wt y = 1 := by
          have hpos : 1 ≤ wt y := by by_contra hlt; exact hne0 (wt_eq_zero_iff.mp (by omega))
          omega
        rcases wt_eq_one_iff.mp hweq1 with ⟨k, rfl⟩
        have hjk : j = k := by by_contra hne; exact hyj (by simp [unitVec, Pi.single_eq_of_ne hne])
        subst hjk
        exact hdisj_I j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (maskMult_pos_iff hu hv c uT vT _).mpr hy⟩)
      · refine le_trans (Finset.card_le_card ?_) hI_le1
        intro j hj
        rcases (Finset.mem_filter.mp hj).2 with ⟨y, hy, hyne, hyj⟩
        have hw1 := huniq_L y hy hyne
        have hne0 : y ≠ 0 := fun h0' => hyj (by simp [h0'])
        have hweq1 : wt y = 1 := by
          have hpos : 1 ≤ wt y := by by_contra hlt; exact hne0 (wt_eq_zero_iff.mp (by omega))
          omega
        rcases wt_eq_one_iff.mp hweq1 with ⟨k, rfl⟩
        have hjk : j = k := by by_contra hne; exact hyj (by simp [unitVec, Pi.single_eq_of_ne hne])
        subst hjk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (maskMult_pos_iff hu hv c uT vT _).mpr hy⟩
    · -- SHORT CASE (`M3 = 0`, `0 < missProb 0`, `r ≤ 3`, `M2 ≤ 2`)!
      have hM3_0 : M3 = 0 := by omega
      have hM2_le2 : M2 ≤ 2 := by omega
      have hshort : ∀ y : Fin h → ZMod 2, 0 < missProb u v c uT vT y → wt y ≤ 2 := by
        intro y hy
        by_contra hgt2
        have hw3 : 3 ≤ wt y := by omega
        have hmpos := (maskMult_pos_iff hu hv c uT vT y).mpr hy
        have hle : maskMult u v c uT vT y ≤ M3 :=
          Finset.single_le_sum (f := maskMult u v c uT vT) (fun _ _ => Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw3⟩)
        omega
      -- Helper: `P2 = M2 / 2^r`
      have hP2_eq : ∑ y ∈ Finset.univ.filter (fun y : Fin h → ZMod 2 => wt y = 2),
          missProb u v c uT vT y = (M2 : ℚ) / (2 : ℚ) ^ r := by
        have hpos : (2 : ℚ) ^ r ≠ 0 := by positivity
        rw [eq_div_iff hpos, Finset.sum_mul]
        dsimp only [M2]
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [maskMult_cast_eq hu hv]; ring
      -- Prove support size `≤ 3` in all cases `r ∈ {0, 1, 2, 3}`!
      have hsupp : (Finset.univ.filter fun j : Fin h =>
          ∃ y : Fin h → ZMod 2, 0 < missProb u v c uT vT y ∧ y j ≠ 0).card ≤ 3 := by
        have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
        rcases hr_cases with hr0 | hr1 | hr2 | hr3'
        · -- `r = 0`: `M1 = M2 = 0`, only `0` reachable
          have hbot : LinearMap.range (colMap u v uT vT 0) = ⊥ := Submodule.finrank_eq_zero.mp hr0
          refine le_trans (Finset.card_le_card (t := ∅) ?_) (by simp)
          intro j hj
          rcases (Finset.mem_filter.mp hj).2 with ⟨y, hy, hyj⟩
          have hy0 : y = 0 := by
            have := mem_range_of_zero_reach hu hv h0pos hy
            rwa [hbot, Submodule.mem_bot] at this
          exact absurd (by simp [hy0]) hyj
        · -- `r = 1`: `range (colMap 0) = span {y₀}` for a single reachable `y₀` with `wt y₀ ≤ 2`
          have hM12 : M1 + M2 = 1 := by rw [hr1] at hpart; omega
          have hex : ∃ y₀ : Fin h → ZMod 2, y₀ ≠ 0 ∧ 0 < missProb u v c uT vT y₀ := by
            by_contra hall; push Not at hall
            have h1 : M1 = 0 := Finset.sum_eq_zero fun y hy => by
              have hne : y ≠ 0 := fun h0' => by have := (Finset.mem_filter.mp hy).2; simp [h0', wt_zero] at this
              have hp0 : missProb u v c uT vT y = 0 := le_antisymm (hall y hne) (missProb_nonneg u v c uT vT y)
              by_contra hm; exact absurd ((maskMult_pos_iff hu hv c uT vT y).mp (Nat.pos_of_ne_zero hm)) (by linarith)
            have h2 : M2 = 0 := Finset.sum_eq_zero fun y hy => by
              have hne : y ≠ 0 := fun h0' => by have := (Finset.mem_filter.mp hy).2; simp [h0', wt_zero] at this
              have hp0 : missProb u v c uT vT y = 0 := le_antisymm (hall y hne) (missProb_nonneg u v c uT vT y)
              by_contra hm; exact absurd ((maskMult_pos_iff hu hv c uT vT y).mp (Nat.pos_of_ne_zero hm)) (by linarith)
            omega
          rcases hex with ⟨y₀, hy₀_ne, hy₀_pos⟩
          have hspan : LinearMap.range (colMap u v uT vT 0) = Submodule.span (ZMod 2) {y₀} := by
            have hle : Submodule.span (ZMod 2) {y₀} ≤ LinearMap.range (colMap u v uT vT 0) :=
              Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_range_of_zero_reach hu hv h0pos hy₀_pos))
            exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hy₀_ne]; exact hr1.symm)).symm
          have hsub : (Finset.univ.filter fun j : Fin h =>
              ∃ y : Fin h → ZMod 2, 0 < missProb u v c uT vT y ∧ y j ≠ 0) ⊆
              Finset.univ.filter fun j : Fin h => y₀ j ≠ 0 := by
            intro j hj
            rcases (Finset.mem_filter.mp hj).2 with ⟨y, hy, hyj⟩
            have hy_mem : y ∈ Submodule.span (ZMod 2) {y₀} := hspan ▸ mem_range_of_zero_reach hu hv h0pos hy
            rw [Submodule.mem_span_singleton] at hy_mem
            rcases hy_mem with ⟨t, rfl⟩
            rcases z2_eq_zero_or_one t with rfl | rfl
            · exact absurd (by simp) hyj
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hyj⟩
          have hwt : wt y₀ ≤ 2 := hshort y₀ hy₀_pos
          exact le_trans (Finset.card_le_card hsub) (by change wt y₀ ≤ 3; omega)
        · -- `r = 2`: `M1 = 3 - M2 ≥ 1`, so pick a reachable singleton `e_a`; either all reachable lie in `{0, e_a}` or one more `y₀` spans `range (colMap 0)` with `|{a} ∪ supp(y₀)| ≤ 3`!
          have hM1_ge1 : 1 ≤ M1 := by rw [hr2] at hpart; omega
          have hIne : I.Nonempty := by
            by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hM1_I; omega
          rcases hIne with ⟨a, haI⟩
          have ha_pos : 0 < missProb u v c uT vT (unitVec a) :=
            (maskMult_pos_iff hu hv c uT vT _).mp (hI_spec a haI)
          by_cases hex : ∃ y₀ : Fin h → ZMod 2, 0 < missProb u v c uT vT y₀ ∧ y₀ ≠ 0 ∧ y₀ ≠ unitVec a
          · rcases hex with ⟨y₀, hy₀_pos, hy₀_ne0, hy₀_nea⟩
            have hspan : LinearMap.range (colMap u v uT vT 0) = Submodule.span (ZMod 2) {unitVec a, y₀} := by
              have hle : Submodule.span (ZMod 2) ({unitVec a, y₀} : Set (Fin h → ZMod 2)) ≤
                  LinearMap.range (colMap u v uT vT 0) := by
                rw [Submodule.span_le]; rintro _ (rfl | rfl)
                · exact mem_range_of_zero_reach hu hv h0pos ha_pos
                · exact mem_range_of_zero_reach hu hv h0pos hy₀_pos
              have hli : LinearIndependent (ZMod 2) (fun b : Bool => if b then unitVec a else y₀) := by
                rw [Fintype.linearIndependent_iff]; intro f hf
                simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true] at hf
                rcases z2_eq_zero_or_one (f true) with ht | ht <;>
                  rcases z2_eq_zero_or_one (f false) with hfa | hfa
                · intro b; cases b <;> assumption
                · simp [ht, hfa] at hf; exact absurd hf hy₀_ne0
                · simp [ht, hfa] at hf
                  have := congrFun hf a; simp [unitVec] at this
                · simp [ht, hfa] at hf
                  have heq : y₀ = unitVec a := by
                    ext k; have hk := congrFun hf k; simp only [Pi.add_apply, Pi.zero_apply] at hk
                    exact ((z2_eq_iff_add_eq_zero _ _).mpr hk).symm
                  exact absurd heq hy₀_nea
              have hrk2' : Module.finrank (ZMod 2)
                  (Submodule.span (ZMod 2) ({unitVec a, y₀} : Set (Fin h → ZMod 2))) = 2 := by
                have hrg : Set.range (fun b : Bool => if b then unitVec a else y₀) = {unitVec a, y₀} := by
                  ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
                  constructor
                  · rintro ⟨b, rfl⟩; cases b <;> simp
                  · rintro (rfl | rfl)
                    · exact ⟨true, rfl⟩
                    · exact ⟨false, rfl⟩
                rw [← hrg, finrank_span_eq_card hli]; simp
              exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hrk2']; exact hr2.symm)).symm
            have hsub : (Finset.univ.filter fun j : Fin h =>
                ∃ y : Fin h → ZMod 2, 0 < missProb u v c uT vT y ∧ y j ≠ 0) ⊆
                insert a (Finset.univ.filter fun j : Fin h => y₀ j ≠ 0) := by
              intro j hj
              rcases (Finset.mem_filter.mp hj).2 with ⟨y, hy, hyj⟩
              have hy_in : y ∈ Submodule.span (ZMod 2) ({unitVec a, y₀} : Set (Fin h → ZMod 2)) :=
                hspan ▸ mem_range_of_zero_reach hu hv h0pos hy
              by_contra jnot
              simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at jnot
              have hker : Submodule.span (ZMod 2) ({unitVec a, y₀} : Set (Fin h → ZMod 2)) ≤
                  LinearMap.ker (LinearMap.proj j) := by
                rw [Submodule.span_le]; rintro _ (rfl | rfl)
                · simp [unitVec, Pi.single_eq_of_ne jnot.1]
                · exact jnot.2
              exact hyj (hker hy_in)
            have hwt : wt y₀ ≤ 2 := hshort y₀ hy₀_pos
            calc _ ≤ (insert a (Finset.univ.filter fun j : Fin h => y₀ j ≠ 0)).card :=
                  Finset.card_le_card hsub
              _ ≤ (Finset.univ.filter fun j : Fin h => y₀ j ≠ 0).card + 1 := Finset.card_insert_le _ _
              _ ≤ 3 := by change wt y₀ + 1 ≤ 3; omega
          · push Not at hex
            have hsub : (Finset.univ.filter fun j : Fin h =>
                ∃ y : Fin h → ZMod 2, 0 < missProb u v c uT vT y ∧ y j ≠ 0) ⊆ {a} := by
              intro j hj
              rcases (Finset.mem_filter.mp hj).2 with ⟨y, hy, hyj⟩
              have hyne0 : y ≠ 0 := fun h0' => hyj (by simp [h0'])
              have hya := hex y hy hyne0
              subst hya
              by_contra hja
              exact hyj (by simp [unitVec, Pi.single_eq_of_ne (Finset.mem_singleton.not.mp hja)])
            exact le_trans (Finset.card_le_card hsub) (by simp)
        · -- `r = 3`: `M1 ≥ 5`, so `|I| = 3` (by `r3_short_not_two_singletons`!), so `I` spans `range (colMap 0)` and support size `≤ 3`!
          have hM1_ge5 : 5 ≤ M1 := by rw [hr3'] at hpart; omega
          have hI3 : I.card = 3 := by
            have hI_cases : I.card = 0 ∨ I.card = 1 ∨ I.card = 2 ∨ I.card = 3 := by omega
            rcases hI_cases with hI0 | hI1 | hI2 | hI3
            · have : I = ∅ := Finset.card_eq_zero.mp hI0
              rw [this, Finset.sum_empty] at hM1_I; omega
            · rcases Finset.card_eq_one.mp hI1 with ⟨j, hIeq⟩
              rw [hIeq, Finset.sum_singleton] at hM1_I
              have hle4 : maskMult u v c uT vT (unitVec j) ≤ 4 := by
                calc _ ≤ 2 ^ b j := hmult_le j
                  _ ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) (hb_le j)
                  _ = 4 := by norm_num
              omega
            · exfalso
              rcases Finset.card_eq_two.mp hI2 with ⟨j₁, j₂, hne12, hIeq⟩
              have hsum5' : 5 ≤ maskMult u v c uT vT (unitVec j₁) + maskMult u v c uT vT (unitVec j₂) := by
                rw [hIeq, Finset.sum_pair hne12] at hM1_I; omega
              have hj1 : 0 < maskMult u v c uT vT (unitVec j₁) := hI_spec j₁ (by rw [hIeq]; simp)
              have hj2 : 0 < maskMult u v c uT vT (unitVec j₂) := hI_spec j₂ (by rw [hIeq]; simp)
              have honly : ∀ j, 0 < maskMult u v c uT vT (unitVec j) → j = j₁ ∨ j = j₂ := by
                intro j hj
                have : j ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
                rw [hIeq] at this; simpa using this
              by_cases hlt : j₁.1 < j₂.1
              · exact r3_short_not_two_singletons hu hv hr3' h0pos hshort hlt hj1 hj2 honly hsum5'
              · have hlt' : j₂.1 < j₁.1 := by
                  have : j₁.1 ≠ j₂.1 := fun h => hne12 (Fin.ext h)
                  omega
                exact r3_short_not_two_singletons hu hv hr3' h0pos hshort hlt' hj2 hj1
                  (fun j hj => (honly j hj).symm) (by omega)
            · exact hI3
          have hspanI : Submodule.span (ZMod 2) (Set.range fun j : I => unitVec j.1) =
              LinearMap.range (colMap u v uT vT 0) := by
            have hle : Submodule.span (ZMod 2) (Set.range fun j : I => unitVec j.1) ≤
                LinearMap.range (colMap u v uT vT 0) := by
              rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
              exact mem_range_of_zero_reach hu hv h0pos
                ((maskMult_pos_iff hu hv c uT vT _).mp (hI_spec j.1 j.2))
            have hli : LinearIndependent (ZMod 2) (fun j : I => unitVec j.1) := by
              rw [Fintype.linearIndependent_iff]; intro f hf j
              have hj := congrFun hf j.1
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
              rw [Finset.sum_eq_single j] at hj
              · simpa [unitVec] using hj
              · intro k _ hkj; simp [unitVec, Pi.single_eq_of_ne (show j.1 ≠ k.1 from fun e => hkj (Subtype.ext e.symm))]
              · intro habs; exact absurd (Finset.mem_univ j) habs
            have hrkI : Module.finrank (ZMod 2)
                (Submodule.span (ZMod 2) (Set.range fun j : I => unitVec j.1)) = 3 := by
              rw [finrank_span_eq_card hli, Fintype.card_coe, hI3]
            exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hrkI]; exact hr3'.symm)
          have hsub : (Finset.univ.filter fun j : Fin h =>
              ∃ y : Fin h → ZMod 2, 0 < missProb u v c uT vT y ∧ y j ≠ 0) ⊆ I := by
            intro j hj
            rcases (Finset.mem_filter.mp hj).2 with ⟨y, hy, hyj⟩
            have hy_in : y ∈ Submodule.span (ZMod 2) (Set.range fun k : I => unitVec k.1) :=
              hspanI.symm ▸ mem_range_of_zero_reach hu hv h0pos hy
            by_contra jnot
            have hker : Submodule.span (ZMod 2) (Set.range fun k : I => unitVec k.1) ≤
                LinearMap.ker (LinearMap.proj j) := by
              rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
              simp [unitVec, Pi.single_eq_of_ne (show j ≠ k.1 from fun heq => jnot (heq ▸ k.2))]
            exact hyj (hker hy_in)
          exact le_trans (Finset.card_le_card hsub) (by omega)
      -- Now split on `(r, M2)` to classify `nonExcShort` vs `excShort`!
      have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases hr_cases with hr0 | hr1 | hr2 | hr3'
      · -- `r = 0`: `M2 = 0`, `E[4^|Y|] = 1 ≤ 53/8`
        have hM2_0 : M2 = 0 := by rw [hr0] at hpart; omega
        refine ExprClass.nonExcShort hshort hsupp ?_
        rw [short_second_moment u v c uT vT hshort, hp0_val, hP2_eq, hr0, hM2_0]; norm_num
      · -- `r = 1`: `M1 + M2 = 1`
        by_cases hM2_0 : M2 = 0
        · refine ExprClass.nonExcShort hshort hsupp ?_
          rw [short_second_moment u v c uT vT hshort, hp0_val, hP2_eq, hr1, hM2_0]; norm_num
        · -- `r = 1, M2 = 1`: EXCEPTIONAL family 1 (`{0, D}` each prob `1/2`)!
          have hM2_1 : M2 = 1 := by rw [hr1] at hpart; omega
          have hM1_0 : M1 = 0 := by rw [hr1] at hpart; omega
          have hD_ex : ∃ D : Fin h → ZMod 2, wt D = 2 ∧ maskMult u v c uT vT D = 1 := by
            have hne : (Finset.univ.filter fun y : Fin h → ZMod 2 => wt y = 2 ∧ 0 < maskMult u v c uT vT y).Nonempty := by
              by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
              have : M2 = 0 := Finset.sum_eq_zero fun y hy => by
                by_contra hm
                have hmem : y ∈ Finset.univ.filter fun y : Fin h → ZMod 2 => wt y = 2 ∧ 0 < maskMult u v c uT vT y :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2, Nat.pos_of_ne_zero hm⟩
                rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
              omega
            rcases hne with ⟨D, hD⟩
            rcases (Finset.mem_filter.mp hD).2 with ⟨hDwt, hDpos⟩
            have hDle : maskMult u v c uT vT D ≤ M2 :=
              Finset.single_le_sum (f := maskMult u v c uT vT) (fun _ _ => Nat.zero_le _)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDwt⟩)
            exact ⟨D, hDwt, by omega⟩
          rcases hD_ex with ⟨D, hDwt, hDm1⟩
          have hD_pos : 0 < missProb u v c uT vT D := (maskMult_pos_iff hu hv c uT vT D).mp (by omega)
          have hD_prob : missProb u v c uT vT D = 1 / 2 := by
            have hcast := maskMult_cast_eq hu hv c uT vT D
            change (maskMult u v c uT vT D : ℚ) = (2 : ℚ) ^ r * missProb u v c uT vT D at hcast
            rw [hDm1, hr1] at hcast; norm_num at hcast; linarith
          have hD_ne0 : D ≠ 0 := fun h0' => by simp [h0', wt_zero] at hDwt
          have hspanD : LinearMap.range (colMap u v uT vT 0) = Submodule.span (ZMod 2) {D} := by
            have hle : Submodule.span (ZMod 2) {D} ≤ LinearMap.range (colMap u v uT vT 0) :=
              Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_range_of_zero_reach hu hv h0pos hD_pos))
            exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hD_ne0]; exact hr1.symm)).symm
          refine ExprClass.excShort D hDwt hD_prob h0pos hshort hsupp ?_ ?_ ?_ (Or.inl ⟨hr1, hspanD⟩)
          · rw [short_second_moment u v c uT vT hshort, hp0_val, hP2_eq, hr1, hM2_1]; norm_num
          · rw [short_first_moment u v c uT vT hshort, hp0_val, hP2_eq, hr1, hM2_1]; norm_num
          · intro y hy
            have hyin : y ∈ Submodule.span (ZMod 2) {D} := hspanD ▸ mem_range_of_zero_reach hu hv h0pos hy
            rw [Submodule.mem_span_singleton] at hyin
            rcases hyin with ⟨t, rfl⟩
            rcases z2_eq_zero_or_one t with rfl | rfl
            · right; simp [wt_zero]
            · left; simp
      · -- `r = 2`: `M2 ≤ 1` gives `E[4^|Y|] ≤ 25/4 < 53/8`; `M2 = 2` gives EXCEPTIONAL family 2!
        by_cases hM2_le1 : M2 ≤ 1
        · refine ExprClass.nonExcShort hshort hsupp ?_
          rw [short_second_moment u v c uT vT hshort, hp0_val, hP2_eq, hr2]
          have hM2q : (M2 : ℚ) ≤ 1 := by exact_mod_cast hM2_le1
          norm_num; linarith
        · have hM2_2 : M2 = 2 := by omega
          have hM1_1 : M1 = 1 := by rw [hr2] at hpart; omega
          -- Unique reachable singleton `e_k` (since `M1 = 1`)
          have hk_ex : ∃ k : Fin h, 0 < maskMult u v c uT vT (unitVec k) := by
            have hIne : I.Nonempty := by
              by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hM1_I; omega
            rcases hIne with ⟨k, hk⟩; exact ⟨k, hI_spec k hk⟩
          rcases hk_ex with ⟨k, hk_pos⟩
          have hk_prob : 0 < missProb u v c uT vT (unitVec k) := (maskMult_pos_iff hu hv c uT vT _).mp hk_pos
          -- Show there CANNOT be two distinct reachable doubletons `D₁ ≠ D₂` (by weight parity in the 2D binary plane `range (colMap 0)`)!
          have hD_ex : ∃ D : Fin h → ZMod 2, wt D = 2 ∧ maskMult u v c uT vT D = 2 := by
            have hne : (Finset.univ.filter fun y : Fin h → ZMod 2 => wt y = 2 ∧ 0 < maskMult u v c uT vT y).Nonempty := by
              by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
              have : M2 = 0 := Finset.sum_eq_zero fun y hy => by
                by_contra hm
                have hmem : y ∈ Finset.univ.filter fun y : Fin h → ZMod 2 => wt y = 2 ∧ 0 < maskMult u v c uT vT y :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2, Nat.pos_of_ne_zero hm⟩
                rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
              omega
            rcases hne with ⟨D, hD⟩
            rcases (Finset.mem_filter.mp hD).2 with ⟨hDwt, hDpos⟩
            have hDle : maskMult u v c uT vT D ≤ 2 := by
              have hmemD : D ∈ Finset.univ.filter (fun y : Fin h → ZMod 2 => wt y = 2) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDwt⟩
              have := Finset.single_le_sum (f := maskMult u v c uT vT) (fun _ _ => Nat.zero_le _) hmemD
              omega
            by_cases hDm2 : maskMult u v c uT vT D = 2
            · exact ⟨D, hDwt, hDm2⟩
            · -- Otherwise `maskMult D = 1`, so there must be a SECOND distinct doubleton `D₂`!
              exfalso
              have hDm1 : maskMult u v c uT vT D = 1 := by omega
              have hne2 : (Finset.univ.filter fun y : Fin h → ZMod 2 =>
                  wt y = 2 ∧ y ≠ D ∧ 0 < maskMult u v c uT vT y).Nonempty := by
                by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
                have hM2_eq : M2 = maskMult u v c uT vT D := by
                  dsimp only [M2]
                  rw [Finset.sum_eq_single D]
                  · intro y hy hyD
                    by_contra hm
                    have hmem : y ∈ Finset.univ.filter fun y : Fin h → ZMod 2 =>
                        wt y = 2 ∧ y ≠ D ∧ 0 < maskMult u v c uT vT y :=
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2, hyD, Nat.pos_of_ne_zero hm⟩
                    rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
                  · intro hnot
                    exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ D, hDwt⟩)
                omega
              rcases hne2 with ⟨D₂, hD₂⟩
              rcases (Finset.mem_filter.mp hD₂).2 with ⟨hD₂wt, hD₂ne, hD₂pos⟩
              -- The 4-element subspace `range (colMap 0)` contains `0, unitVec k, D, D₂` (all distinct!), so `D + D₂ = unitVec k`, contradicting weight parity!
              have hD_in := mem_range_of_zero_reach hu hv h0pos ((maskMult_pos_iff hu hv c uT vT D).mp hDpos)
              have hD₂_in := mem_range_of_zero_reach hu hv h0pos ((maskMult_pos_iff hu hv c uT vT D₂).mp hD₂pos)
              have hk_in := mem_range_of_zero_reach hu hv h0pos hk_prob
              have hcard4 : Fintype.card (LinearMap.range (colMap u v uT vT 0)) = 4 := by
                have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.range (colMap u v uT vT 0))
                rw [ZMod.card] at hc; change _ = 2 ^ r at hc; rw [hr2] at hc; exact hc
              have hD_ne0 : D ≠ 0 := fun h0' => by simp [h0', wt_zero] at hDwt
              have hD₂_ne0 : D₂ ≠ 0 := fun h0' => by simp [h0', wt_zero] at hD₂wt
              have hk_ne0 : unitVec k ≠ 0 := fun h0' => by have := wt_unitVec k; rw [h0', wt_zero] at this; omega
              have hD_nek : D ≠ unitVec k := fun h' => by rw [h', wt_unitVec] at hDwt; omega
              have hD₂_nek : D₂ ≠ unitVec k := fun h' => by rw [h', wt_unitVec] at hD₂wt; omega
              have hset : ({⟨0, Submodule.zero_mem _⟩, ⟨unitVec k, hk_in⟩, ⟨D, hD_in⟩, ⟨D₂, hD₂_in⟩} :
                  Finset (LinearMap.range (colMap u v uT vT 0))) = Finset.univ := by
                apply Finset.eq_univ_of_card
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                    Finset.card_insert_of_notMem, Finset.card_singleton, hcard4]
                · simp [hD₂ne.symm]
                · simp [hD_nek.symm, hD₂_nek.symm]
                · simp [hk_ne0.symm, hD_ne0.symm, hD₂_ne0.symm]
              have hsum_in : (⟨D + D₂, Submodule.add_mem _ hD_in hD₂_in⟩ :
                  LinearMap.range (colMap u v uT vT 0)) ∈ Finset.univ := Finset.mem_univ _
              rw [← hset] at hsum_in
              simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq] at hsum_in
              rcases hsum_in with h1 | h2 | h3 | h4
              · apply hD₂ne; ext j
                have hj := congrFun h1 j; simp only [Pi.add_apply, Pi.zero_apply] at hj
                exact ((z2_eq_iff_add_eq_zero _ _).mpr hj).symm
              · have hpar := wt_add_mod_two D D₂
                rw [h2, wt_unitVec, hDwt, hD₂wt] at hpar; omega
              · apply hD₂_ne0; ext j
                have hj := congrFun h3 j; simp only [Pi.add_apply] at hj
                have := congrArg (fun t => D j + t) hj
                simpa [← add_assoc] using this
              · apply hD_ne0; ext j
                have hj := congrFun h4 j; simp only [Pi.add_apply] at hj
                have := congrArg (fun t => t + D₂ j) hj
                simpa [add_assoc] using this
          rcases hD_ex with ⟨D, hDwt, hDm2⟩
          have hD_pos : 0 < missProb u v c uT vT D := (maskMult_pos_iff hu hv c uT vT D).mp (by omega)
          have hD_prob : missProb u v c uT vT D = 1 / 2 := by
            have hcast := maskMult_cast_eq hu hv c uT vT D
            change (maskMult u v c uT vT D : ℚ) = (2 : ℚ) ^ r * missProb u v c uT vT D at hcast
            rw [hDm2, hr2] at hcast; norm_num at hcast; linarith
          have hD_rk1 : colRank u v uT vT D = 1 := by
            have hcast := missProb_eq hu hv c uT vT D
            rw [hD_prob, ite_eq_left_iff.mpr fun h => absurd ((missProb_pos_iff hu hv c uT vT D).mp hD_pos) h] at hcast
            have h2eq : (2 : ℚ) ^ colRank u v uT vT D = (2 : ℚ) ^ 1 := by
              have hpos : (2 : ℚ) ^ colRank u v uT vT D ≠ 0 := by positivity
              rw [one_div] at hcast; have := congrArg Inv.inv hcast; simpa using this.symm
            have hnat : 2 ^ colRank u v uT vT D = 2 ^ 1 := by exact_mod_cast h2eq
            exact Nat.pow_right_injective (by omega : 1 < 2) hnat
          have hspanDk : LinearMap.range (colMap u v uT vT 0) = Submodule.span (ZMod 2) {D, unitVec k} := by
            have hle : Submodule.span (ZMod 2) ({D, unitVec k} : Set (Fin h → ZMod 2)) ≤
                LinearMap.range (colMap u v uT vT 0) := by
              rw [Submodule.span_le]; rintro _ (rfl | rfl)
              · exact mem_range_of_zero_reach hu hv h0pos hD_pos
              · exact mem_range_of_zero_reach hu hv h0pos hk_prob
            have hli : LinearIndependent (ZMod 2) (fun b : Bool => if b then D else unitVec k) := by
              rw [Fintype.linearIndependent_iff]; intro f hf
              simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true] at hf
              rcases z2_eq_zero_or_one (f true) with ht | ht <;>
                rcases z2_eq_zero_or_one (f false) with hfa | hfa
              · intro b; cases b <;> assumption
              · simp [ht, hfa] at hf; have := congrFun hf k; simp [unitVec] at this
              · simp [ht, hfa] at hf; simp [hf, wt_zero] at hDwt
              · simp [ht, hfa] at hf
                have heq : D = unitVec k := by
                  ext j; have hj := congrFun hf j; simp only [Pi.add_apply, Pi.zero_apply] at hj
                  exact (z2_eq_iff_add_eq_zero _ _).mpr hj
                rw [heq, wt_unitVec] at hDwt; omega
            have hrk2' : Module.finrank (ZMod 2)
                (Submodule.span (ZMod 2) ({D, unitVec k} : Set (Fin h → ZMod 2))) = 2 := by
              have hrg : Set.range (fun b : Bool => if b then D else unitVec k) = {D, unitVec k} := by
                ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
                constructor
                · rintro ⟨b, rfl⟩; cases b <;> simp
                · rintro (rfl | rfl)
                  · exact ⟨true, rfl⟩
                  · exact ⟨false, rfl⟩
              rw [← hrg, finrank_span_eq_card hli]; simp
            exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hrk2']; exact hr2.symm)).symm
          have hreach_only : ∀ y : Fin h → ZMod 2, 0 < missProb u v c uT vT y → y = D ∨ wt y ≤ 1 := by
            intro y hy
            have hyle := hshort y hy
            by_cases hw2 : wt y = 2
            · left
              by_contra hyD
              have hympos := (maskMult_pos_iff hu hv c uT vT y).mpr hy
              have hpair : maskMult u v c uT vT D + maskMult u v c uT vT y ≤ M2 := by
                have hsub : ({D, y} : Finset (Fin h → ZMod 2)) ⊆
                    Finset.univ.filter (fun z : Fin h → ZMod 2 => wt z = 2) := by
                  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
                calc maskMult u v c uT vT D + maskMult u v c uT vT y
                    = ∑ z ∈ ({D, y} : Finset _), maskMult u v c uT vT z := by
                      rw [Finset.sum_pair (Ne.symm hyD)]
                  _ ≤ M2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
              omega
            · right; omega
          refine ExprClass.excShort D hDwt hD_prob h0pos hshort hsupp ?_ ?_ hreach_only
            (Or.inr ⟨hr2, hD_rk1, k, hspanDk⟩)
          · rw [short_second_moment u v c uT vT hshort, hp0_val, hP2_eq, hr2, hM2_2]; norm_num
          · rw [short_first_moment u v c uT vT hshort, hp0_val, hP2_eq, hr2, hM2_2]; norm_num
      · -- `r = 3`: `P2 ≤ 2/8`, `E[4^|Y|] ≤ 4 - 3/8 + 12 * (2/8) = 53/8`!
        refine ExprClass.nonExcShort hshort hsupp ?_
        rw [short_second_moment u v c uT vT hshort, hp0_val, hP2_eq, hr3']
        have hM2q : (M2 : ℚ) ≤ 2 := by exact_mod_cast hM2_le2
        norm_num; linarith

end Section4KeyCountAndClassify

end BeyondDegUnaryEC.BiasSharing
