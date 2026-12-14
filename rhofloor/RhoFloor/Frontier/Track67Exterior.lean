module

public import RhoFloor.Frontier.Track67Degree

/-!
# Exterior-power detection on small operand spaces

Paper proofs from cave-math/geometry/reverse/ (commit 00150da).
-/

@[expose] public section
noncomputable section
namespace RhoFloor.Track67
open Finset Module Submodule

open exteriorPower Set.powersetCard
variable {X I : Type} {d m n k : ℕ} {K : Type} [Field K] [CharP K 2]

abbrev Wedge (K : Type) [Field K] (m d : ℕ) := ↥(⋀[K]^d (Fin m → K))
abbrev Lift (X K : Type) [Field K] (m : ℕ) := Word X →+ (Fin m → K)

def minorCol {I : Type} [LinearOrder I] (v : I → Word X)
    (M : Lift X K m) (s : Layer I d) : Wedge K m d :=
  ιMulti_family K d (M ∘ v) s

/-- Exact prescription on one degree, with larger columns left free. -/
structure Reads (v : Fin n → Word X) (M : Lift X K m) (d : ℕ)
    (A : Word X →+ Wedge K m d) : Prop where
  low : ∀ s, s.card < d → A (mon v s) = 0
  top : ∀ s : Layer (Fin n) d, A (mon v s.val) = minorCol v M s

variable {v : Fin n → Word X} {M : Lift X K m} {A : Word X →+ Wedge K m d}

theorem mon_order [LinearOrder I] (w : I → Word X) (s : Layer I d) :
    mon w s.val = ∏ i, w (ofFinEmbEquiv.symm s i) := by
  have he : univ.image (ofFinEmbEquiv.symm s) = s.val := by
    ext i; rw [mem_image]; simp only [mem_univ,true_and]; exact mem_range_ofFinEmbEquiv_symm_iff_mem s i
  exact (congrArg (mon w) he.symm).trans (mon_image ..)

private theorem sign_off (σ : Equiv.Perm (Fin d)) (x : Wedge K m d) :
    Equiv.Perm.sign σ • x = x := by
  have h : -x = x := neg_eq_iff_add_eq_zero.mpr (by
    simpa [add_smul] using congrArg (fun a : K => a • x) (CharTwo.add_self_eq_zero 1))
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs <;>
    simp [hs,Units.smul_def,h]

theorem Reads.tuple (h : Reads v M d A) (g : Fin d → Fin n) :
    A (∏ i, v (g i)) = ιMulti K d (M ∘ (v ∘ g)) := by
  rw [← mon_image]
  by_cases hg : Function.Injective g
  · let s : Layer (Fin n) d := ⟨univ.image g, by
      change (univ.image g).card = d
      rw [card_image_of_injective _ hg,card_univ,Fintype.card_fin]⟩
    have he (i : Fin d) : ∃ j, ofFinEmbEquiv.symm s j = g i :=
      (mem_range_ofFinEmbEquiv_symm_iff_mem s _).mpr (mem_image_of_mem _ (mem_univ i))
    choose p hp using he
    have hi : Function.Injective p := fun i j hij =>
      hg ((hp i).symm.trans ((congrArg _ hij).trans (hp j)))
    let σ := Equiv.ofBijective p hi.bijective_of_finite
    have heq : M ∘ (v ∘ g) = ((M ∘ v) ∘ ofFinEmbEquiv.symm s) ∘ σ := by
      ext i; simp [σ,hp]
    rw [heq,AlternatingMap.map_perm,sign_off]
    exact h.top s
  · rw [AlternatingMap.map_eq_zero_of_not_injective _ _ (fun he => hg (fun _ _ h' =>
      he (by simp [h'])))]
    apply h.low
    have le : (univ.image g).card ≤ d := by simpa using (card_image_le (s := univ) (f := g))
    exact lt_of_le_of_ne le (fun he => hg (fun a b hab =>
      card_image_iff.mp (by simpa using he) (mem_univ a) (mem_univ b) hab))

/-- Multilinearity transfers the coordinate minor identities to arbitrary forms. -/
theorem Reads.forms (h : Reads v M d A) (w : Fin d → Word X) (hw : ∀ i, w i ∈ lin v) :
    A (∏ i, w i) = ιMulti K d (M ∘ w) := by
  suffices ∀ s : Finset (Fin d), ∀ w : Fin d → Word X, (∀ i ∈ s, w i ∈ lin v) →
      (∀ i ∉ s, w i ∈ Set.range v) → A (∏ i, w i) = ιMulti K d (M ∘ w) from
    this univ w (fun i _ => hw i) (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro w _ hr
    choose g hg using (show ∀ i, ∃ j, v j = w i from fun i => hr i (notMem_empty _))
    rw [← show v ∘ g = w from funext hg]
    exact h.tuple g
  | @insert i s hi ih =>
    intro u hu hr
    have aux (a : Word X) (ha : a ∈ lin v) :
        A (∏ j, Function.update u i a j) = ιMulti K d (M ∘ Function.update u i a) := by
      unfold lin at ha
      induction ha using Submodule.span_induction with
      | mem a ha =>
        apply ih
        · intro j hj
          have ne : j ≠ i := by rintro rfl; contradiction
          rw [Function.update_of_ne ne]; exact hu j (mem_insert_of_mem hj)
        · intro j hj
          by_cases ne : j = i
          · subst j; simpa using ha
          rw [Function.update_of_ne ne]; exact hr j (by simp [ne,hj])
      | zero => simp [prod_update_of_mem (mem_univ i),Function.comp_update]
      | add a b _ _ ha hb =>
        simp only [prod_update_of_mem (mem_univ i),Function.comp_update,add_mul,map_add,
          AlternatingMap.map_update_add] at *
        rw [ha,hb]
      | smul c a _ ha =>
        rcases bit c with rfl|rfl
        · simp [prod_update_of_mem (mem_univ i),Function.comp_update]
        · simpa using ha
    simpa using aux _ (hu i (mem_insert_self ..))

variable {A : Word X →+ Wedge K m (d+1)}
omit [CharP K 2] in
theorem Reads.vanish (h : Reads v M (d+1) A) {f : Word X} (hf : f ∈ aff v ^ d) :
    A f = 0 := by
  refine degree_induction (C := fun x => A x = 0) hf (map_zero _)
    (fun a b ha hb => by rw [map_add,ha,hb,add_zero]) ?_
  exact fun s hs => h.low s (by omega)

def Preserves (v : Fin n → Word X) (M : Lift X K m) : Prop :=
  ∀ b ≤ m, ∀ w : Fin b → Word X, (∀ i, w i ∈ lin v) →
    LinearIndependent B w → LinearIndependent K (M ∘ w)

def basisRows [Fintype X] (U : Space X) := U.subtype ∘ finBasis B U

theorem basisRows_lin [Fintype X] (U : Space X) : lin (basisRows U) = U := by
  rw [lin,basisRows,Set.range_comp,← map_span,Basis.span_eq,map_subtype_top]

theorem basisRows_indep [Fintype X] (U : Space X) : LinearIndependent B (basisRows U) :=
  (finBasis B U).linearIndependent.map' U.subtype (LinearMap.ker_eq_bot.mpr U.injective_subtype)

theorem Reads.drop [Fintype X] [Algebra B K] (h : Reads v M (d+1) A) (hm : Preserves v M)
    {U : Space X} (hu : U ≤ lin v) (hd : dim U ≤ m)
    {f : Word X} (hf : f ∈ (1 ⊔ U)^(d+1)) (hz : A f = 0) : f ∈ (1 ⊔ U)^d := by
  let w := basisRows U
  have hl : lin w = U := basisRows_lin U
  have ha : aff w = 1 ⊔ U := by rw [aff,hl]
  have hw (i) : w i ∈ lin v := hu (hl ▸ lin_mem w i)
  have he := ιMulti_family_linearIndependent_field (d+1)
    (hm _ hd w hw (basisRows_indep _))
  rw [← ha] at hf ⊢
  obtain ⟨a,h₁,b,h₂,rfl⟩ := mem_sup.mp (degree_split hf)
  obtain ⟨c,rfl⟩ := (mem_span_range_iff_exists_fun B).mp h₂
  have hv := h.vanish (pow_mono (aff_le (aff_one _) (fun i => mem_sup_right (hw i))) d h₁)
  rw [map_add,hv,zero_add,map_sum] at hz
  have eq (s : Layer (Fin (dim U)) (d+1)) :
      A (c s • mon w s.val) = algebraMap B K (c s) • ιMulti_family K (d+1) (M ∘ w) s := by
    rcases bit (c s) with hc|hc
    · simp [hc]
    rw [hc,one_smul,map_one,one_smul,mon_order]
    exact h.forms _ (fun i => hw _)
  have hh : ∑ s, algebraMap B K (c s) • ιMulti_family K (d+1) (M ∘ w) s = 0 :=
    (sum_congr rfl (fun s _ => (eq s).symm)).trans hz
  have hc (s) : c s = 0 :=
    (algebraMap B K).injective ((Fintype.linearIndependent_iff.mp he _ hh s).trans (map_zero _).symm)
  simpa [hc] using h₁

end RhoFloor.Track67
