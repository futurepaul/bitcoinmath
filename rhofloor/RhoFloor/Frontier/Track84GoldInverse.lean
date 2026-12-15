module

public import RhoFloor.Frontier.Track84Powers

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule

variable {m n d k : ℕ} {K : Type} [Field K] [Fintype K] [Algebra B K]


theorem complement_exp (m : ℕ) :
    invExp m + (∑ i ∈ range m, 2^(2*i+1)) + 1 = 2^(2*m+1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [invExp,sum_range_succ,← invExp,sum_range_succ,show 2*(m+1) = 2*m+1+1 by omega,
      pow_succ _ (2*m+1+1),pow_succ _ (2*m+1)]
    omega

theorem inv_high (e : Cube (2*m+1) ≃ₗ[B] K) {a : K} (ha : a ≠ 0) :
    trPower e (invExp m) a ∉ vars (Fin (2*m+1)) ^ m := by
  intro hf
  have hc : Fintype.card K = 2^(2*m+1) := by
    rw [← Fintype.card_congr e.toEquiv]; simp [Cube,Word,B,ZMod.card]
  have hl : TrLow (fun x => (e x)^invExp m) m := by
    intro b
    let g (x) := e.symm ((b/a)^3*e x)
    have he : (fun x => Algebra.trace B K (b * (e x)^invExp m)) = trPower e (invExp m) a ∘ g := by
      ext x
      simp only [Function.comp_apply,g,trPower,LinearMap.coe_mk,AddHom.coe_mk,
        e.apply_symm_apply,mul_pow,exp_inverse hc,← mul_assoc,mul_div_cancel₀ b ha]
    rw [he]
    apply restrict_power (v := coords id) _ (aff_one _) _ hf
    intro i
    apply affine_criterion
    intro x y
    simp [coords,g,mul_add]
  have more (j : ℕ) :
      TrLow (fun x => e x^(invExp m + ∑ i ∈ range j, 2^(2*i+1))) (m+j) := by
    induction j with
    | zero => simpa using hl
    | succ j ih =>
      rw [sum_range_succ,← Nat.add_assoc,← Nat.add_assoc]
      exact tr_pow_step e ih _
  have he := complement_exp m
  rw [← hc] at he
  have hm := more m
  rw [show invExp m + (∑ i ∈ range m, 2^(2*i+1)) = Fintype.card K-1 by omega] at hm
  apply one_ne_zero (α := K)
  apply (traceForm_nondegenerate B K).1
  intro z
  have h := low_sum (hm z) (by rw [Fintype.card_fin]; omega)
  have eq (x : Cube (2*m+1)) : Algebra.trace B K (z * e x ^ (Fintype.card K - 1)) =
      Algebra.trace B K z + (if x = 0 then Algebra.trace B K z else 0) := by
    by_cases hx : x = 0
    · simp [hx,zero_pow (show Fintype.card K-1 ≠ 0 by have := Fintype.one_lt_card (α := K); omega)]
    simp [hx,FiniteField.pow_card_sub_one_eq_one (e x) ((map_ne_zero_iff e e.injective).mpr hx)]
  have hh : ∑ _ : Cube (2*m+1), Algebra.trace B K z = 0 := by
    apply low_sum (d := 0) _ (by rw [Fintype.card_fin]; omega)
    rw [pow_zero]
    rcases bit (Algebra.trace B K z) with h|h <;> rw [h]
    · exact zero_mem _
    exact one_le.mp le_rfl
  simp only [eq,sum_add_distrib,hh,zero_add,sum_ite_eq',mem_univ,ite_true] at h
  rwa [Algebra.traceForm_apply,one_mul]

theorem gold_inverse_lower (hm : 1 ≤ m) (e : Cube (2*m+1) ≃ₗ[B] K)
    (h : Computes (goldPerm e).symm k) : 3*m ≤ k := by
  classical
  obtain ⟨P,p,hp⟩ := h
  let L := trPower e (invExp m)
  have hi : Function.Injective L := (injective_iff_map_eq_zero L).mpr (fun a ha =>
    Classical.byContradiction fun hn => inv_high e hn (by change L a ∈ _; rw [ha]; exact zero_mem _))
  have hr : dim L.range = 2*m+1 := by
    rw [dim,LinearMap.finrank_range_of_inj hi,← e.finrank_eq,finrank_pi,Fintype.card_fin]
  have hl : L.range ≤ P := (tr_outputs e _).trans hp
  obtain ⟨Q,hq,j,hj,q,hd⟩ := p.flag (m-1)
  have hv : Q ≤ vars (Fin (2*m+1))^m := (q.degree (aff_one _)).trans
    (pow_up (aff_one _) (by omega))
  have he : Disjoint L.range Q := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨a,rfl⟩ hu
    by_cases ha : a = 0
    · rw [ha,map_zero]
    exact (inv_high e ha (hv hu)).elim
  have heq := finrank_sup_add_finrank_inf_eq L.range Q
  rw [he.eq_bot,finrank_bot,add_zero] at heq
  have ht : dim (L.range ⊔ Q) ≤ dim P := finrank_mono (sup_le hl hq)
  have := p.cost
  change dim (L.range ⊔ Q) = dim L.range + dim Q at heq
  rw [heq,hr,hd] at ht
  omega

end RhoFloor.Track84
