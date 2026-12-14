module

public import RhoFloor.Frontier.Track58GrassmannianBorderDC

@[expose] public section

namespace RhoFloor.Track61
noncomputable section
open Module Submodule Finset Equiv RhoFloor.Track58

open Matrix
variable {I J A B : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype B]

/-- Extract a basis of coordinate functionals from any separating family. -/
theorem information_set (V : Space I) (g : J → I)
    (h : ∀ x ∈ V, (∀ j, x (g j) = 0) → x = 0) :
    ∃ a : Fin (finrank ℂ V) → J, ∃ e : V ≃ₗ[ℂ] (Fin (finrank ℂ V) → ℂ),
      ∀ x i, e x i = x.val (g (a i)) := by
  classical
  let L : J → Dual ℂ V := fun j => (LinearMap.proj (g j)).comp V.subtype
  obtain ⟨κ,b,hb,hs,hi⟩ := exists_linearIndependent' ℂ L
  let : Fintype κ := Fintype.ofInjective b hb
  let D := LinearMap.pi (L ∘ b)
  have hd : Function.Injective D := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    have hz : span ℂ (Set.range L) ≤ (Dual.eval ℂ V x).ker := by
      rw [← hs]
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact congrFun (LinearMap.mem_ker.mp hx) i
    apply Subtype.ext
    exact h _ x.property fun j => hz (subset_span (Set.mem_range_self j))
  have hc : Fintype.card κ = finrank ℂ V := by
    have h₁ := (span ℂ (Set.range (L ∘ b))).finrank_le
    rw [finrank_span_eq_card hi, Subspace.dual_finrank_eq] at h₁
    have h₂ := LinearMap.finrank_le_finrank_of_injective hd
    rw [Module.finrank_pi] at h₂
    exact le_antisymm h₁ h₂
  have ht : D.range = ⊤ := eq_of_le_of_finrank_le le_top (by
    rw [finrank_top,Module.finrank_pi,hc,LinearMap.finrank_range_of_inj hd])
  let r := Fintype.equivFinOfCardEq hc
  exact ⟨b ∘ r.symm,(LinearEquiv.ofBijective D ⟨hd,LinearMap.range_eq_top.mp ht⟩).trans
    (LinearEquiv.funCongrLeft ℂ ℂ r.symm),fun _ _ => rfl⟩

abbrev Mixed (A : Type) := {p : A × A // p.1 ≠ p.2}

def offRows (U : Matrix B A ℂ) : Matrix B (Mixed A) ℂ :=
  Matrix.of fun b p => U b p.val.1 * U b p.val.2

/-- Isolate a row using a right inverse. Each output column of the
diagonal congruence depends on just one diagonal coefficient. -/
theorem isolate_congruence [DecidableEq B] (U : Matrix B A ℂ)
    (x : B → ℂ) (hx : (offRows U)ᵀ *ᵥ x = 0)
    (i : A) (b : B) (w : A → ℂ) (hw : U *ᵥ w = Pi.single b 1) :
    U b i * x b = w i * ∑ c, U c i * U c i * x c := by
  classical
  have he : U b i * x b = ∑ c, (U *ᵥ w) c * (U c i * x c) := by
    rw [hw]; simp [Pi.single_apply]
  rw [he]
  simp only [mulVec,dotProduct,Finset.sum_mul]
  rw [sum_comm,Fintype.sum_eq_single i]
  · rw [Finset.mul_sum]
    exact sum_congr rfl fun c _ => by ring
  intro j hj
  have hz : ∑ c, U c j * U c i * x c = 0 := congrFun hx ⟨(j,i),hj⟩
  rw [← mul_zero (w j),← hz,Finset.mul_sum]
  exact sum_congr rfl fun c _ => by ring

/-- The supports of any information set for the diagonal kernel are
pairwise disjoint. This avoids choosing a generic diagonal. -/
theorem diagonal_congruence_offDiag_rank_ge_half [DecidableEq A] (U : Matrix B A ℂ)
    (hs : Function.Surjective U.mulVec)
    (hc : Fintype.card A = Fintype.card B)
    (hm : ∀ b, ∃ i j, i ≠ j ∧ U b i ≠ 0 ∧ U b j ≠ 0) :
    Fintype.card B ≤ 2 * (offRows U).rank := by
  classical
  let K := (offRows U)ᵀ.mulVecLin.ker
  obtain ⟨a,e,he⟩ := information_set K id (fun x _ h => funext h)
  let f (j : Fin (finrank ℂ K)) := e.symm (Pi.single j 1)
  have hf (j k) : (f j).val (a k) = if k = j then 1 else 0 := by
    simpa [f,Pi.single_apply] using (he (f j) k).symm
  have dis (j k : Fin (finrank ℂ K)) (hjk : j ≠ k) (i : A)
      (hj : U (a j) i ≠ 0) (hk : U (a k) i ≠ 0) : False := by
    obtain ⟨w,hw⟩ := hs (Pi.single (a j) 1)
    obtain ⟨v,hv⟩ := hs (Pi.single (a k) 1)
    have h₁ := isolate_congruence U _ (f j).property i _ w hw
    have h₂ := isolate_congruence U _ (f k).property i _ w hw
    have h₃ := isolate_congruence U _ (f k).property i _ v hv
    rw [hf,ite_eq_left rfl,mul_one] at h₁ h₃
    rw [hf,ite_eq_right hjk,mul_zero] at h₂
    rcases mul_eq_zero.mp h₂.symm with h|h
    · exact hj (h₁.trans (by rw [h,zero_mul]))
    · exact hk (h₃.trans (by rw [h,mul_zero]))
  choose u v huv hu hv using hm
  let g (j : Fin (finrank ℂ K)) (s : Bool) := if s then u (a j) else v (a j)
  have hg (j s) : U (a j) (g j s) ≠ 0 := by unfold g; split; exact hu _; exact hv _
  have hi : Function.Injective (fun p : Fin (finrank ℂ K) × Bool => g p.1 p.2) := by
    rintro ⟨j,s⟩ ⟨k,t⟩ (h : g j s = g k t)
    by_cases hj : j = k
    · subst k
      cases s <;> cases t
      · rfl
      · exact (huv _ h.symm).elim
      · exact (huv _ h).elim
      · rfl
    exact (dis j k hj _ (hg j s) (h.symm ▸ hg k t)).elim
  have h := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,hc] at h
  have hd := (offRows U)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  change (offRows U)ᵀ.rank + finrank ℂ K = _ at hd
  rw [rank_transpose,Module.finrank_pi] at hd
  omega

theorem diagonal_congruence_GL {m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ)
    (hi : IsUnit U) (hm : ∀ b, ∃ i j, i ≠ j ∧ U b i ≠ 0 ∧ U b j ≠ 0) :
    m ≤ 2 * finrank ℂ (span ℂ (Set.range (offRows U).row)) := by
  have h := diagonal_congruence_offDiag_rank_ge_half U
    (mulVec_surjective_iff_isUnit.mpr hi) rfl hm
  rw [Fintype.card_fin,← rank_transpose,rank_eq_finrank_span_cols] at h
  exact h

end
end RhoFloor.Track61
