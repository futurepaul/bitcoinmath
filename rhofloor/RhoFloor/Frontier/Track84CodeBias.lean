module

public import RhoFloor.Frontier.Track84Ceilings

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule


open RhoFloor.Track58 hiding Cube twice

variable {b n m r s d a δ : ℕ} {C : Submodule B (Fin b → Cube r)}
  {F : Cube n → Cube m} {H : Cube r →ₗ[B] Word (Cube m)}

def blockMap (C : Submodule B (Fin b → Cube r)) (H : Cube r →ₗ[B] Word (Cube m)) :
    C →ₗ[B] Word (Fin b → Cube m) where
  toFun x := ∑ i, (H (x.val i)) ∘ (fun z => z i)
  map_add' x y := by
    ext z
    simp [Finset.sum_apply,sum_add_distrib]
  map_smul' c x := by
    ext z
    simp [Finset.sum_apply,Finset.mul_sum]

theorem cube_block (f : Word (Cube m)) (i : Fin b) (v : Fin d → Fin b → Cube m)
    (z : Fin b → Cube m) :
    cube d v (f ∘ (fun u => u i)) z = cube d (fun j => v j i) f (z i) := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih => exact ih (diff (v 0 i) f) (Fin.tail v)

theorem block_bias (h : Computes F s) (hs : Function.Surjective F) (hd : 2 ≤ d)
    (hH : ∀ u, H u ∈ RM _ d ∧ H u ∘ F ∈ vars (Fin n))
    (x : C) (hf : blockMap C H x ∈ RM _ d) :
    (1/2 : ℚ)^(weight x.val * (d*s)) ≤ bias d (blockMap C H x) := by
  classical
  obtain ⟨S,y,hm,ha⟩ := large_piece h hs
  let T := univ.filter (fun i => x.val i ≠ 0)
  let L : (Fin b → Cube m) →ₗ[B] (↥T → (Cube m ⧸ S)) :=
    LinearMap.pi fun i => S.mkQ.comp (LinearMap.proj i.val)
  have hW (v : Fin d → L.ker) :
      Phi_d d (blockMap C H x) (fun j => (v j).val) = 0 := by
    unfold Phi_d
    change cube d (fun j => (v j).val) (∑ i, (H (x.val i)) ∘ (fun z : Fin b → Cube m => z i)) 0 = 0
    rw [map_sum,Finset.sum_apply]
    refine sum_eq_zero fun i _ => ?_
    rw [cube_block]
    by_cases hi : x.val i = 0
    · rw [hi,map_zero,map_zero]; rfl
    have hv (j) : (v j).val i ∈ S :=
      (Submodule.Quotient.mk_eq_zero _).mp
        (congrFun (show L (v j).val = 0 from (v j).property) ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
    exact flat_tensor hd (hH _).1 (ha _ (hH _).2) (fun j => ⟨_,hv j⟩)
  have hc : finrank B (Fin b → Cube m) ≤ weight x.val * s + finrank B L.ker := by
    rw [← L.finrank_range_add_finrank_ker]
    apply Nat.add_le_add_right
    apply (finrank_le L.range).trans
    rw [finrank_pi_fintype]
    simp only [sum_const,card_univ,Fintype.card_coe,smul_eq_mul]
    apply Nat.mul_le_mul_left
    have e := S.finrank_quotient_add_finrank
    rw [finrank_pi,Fintype.card_fin] at e
    omega
  apply le_trans _ (bias_ge_subspace L.ker hd hf hW)
  rw [show weight x.val * (d*s) = weight x.val*s*d by ring,pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [Module.card_eq_pow_finrank (K := B),Module.card_eq_pow_finrank (K := B) (V := Fin b → Cube m),
    show Fintype.card B = 2 from ZMod.card _,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,div_pow,
    one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hc

theorem track61_code_wall (h : Computes F s) (hs : Function.Surjective F) (hd : 2 ≤ d)
    (hc : Distance C δ) (hH : ∀ u, H u ∈ RM _ d ∧ H u ∘ F ∈ vars (Fin n))
    (hi : Function.Injective (blockMap C H)) (hg : RhoFloor.Track58.Gap d a (blockMap C H).range) :
    a ≤ δ*(d*s) ∧
    finrank B (blockMap C H).range + d - 3 + (a+d-1)/d ≤ b*max r s + d-2+max r s := by
  obtain ⟨x,hx,hn,ht⟩ := hc.2
  let z : C := ⟨x,hx⟩
  have hm : blockMap C H z ∈ (blockMap C H).range := ⟨z,rfl⟩
  have he := (block_bias h hs hd hH z (hg.1 hm)).trans
    (hg.2 _ hm (fun h => hn (congrArg Subtype.val (hi (h.trans (map_zero _).symm)))))
  change (1/2 : ℚ)^(weight x * (d*s)) ≤ _ at he
  rw [ht] at he
  have ha : a ≤ δ*(d*s) :=
    le_of_not_gt (fun h => (pow_right_strictAnti₀ (by norm_num : (0:ℚ) < 1/2)
      (by norm_num : (1:ℚ)/2 < 1) h).not_ge he)
  rw [LinearMap.finrank_range_of_inj hi]
  exact ⟨ha,le_trans (Nat.add_le_add_left (Nat.div_le_div_right
    (Nat.sub_le_sub_right (Nat.add_le_add_right ha d) 1)) _) (code_ceiling hc hd le_rfl)⟩

end RhoFloor.Track84
