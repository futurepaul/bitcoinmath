module

public import RhoFloor.Frontier.Track84Pieces
public import RhoFloor.Frontier.Track61TwoEnd

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule

open RhoFloor.Track80
variable {n m k s : ℕ} {U W Y D P : Bank n} {F : Cube n → Cube m}

open RhoFloor.Track58 hiding Cube twice
open RhoFloor.Track61
variable {d a : ℕ} {f : Signal m}

private theorem cube_zero_on {S : Submodule B (Cube m)} {y : Cube m}
    (h : ∀ u ∈ S, f (y+u) = 0) (v : Fin d → S) :
    cube d (fun i => (v i).val) f y = 0 := by
  induction d generalizing f with
  | zero => exact (show f y = 0 by simpa using h 0 S.zero_mem)
  | succ d ih =>
    apply ih (f := diff (v 0).val f) _ (Fin.tail v)
    intro u hu
    rw [diff_apply,add_assoc,h _ (S.add_mem hu (v 0).property),h u hu,sub_self]

theorem flat_tensor {S : Submodule B (Cube m)} {y : Cube m} (hd : 2 ≤ d)
    (hf : f ∈ RM _ d) (he : FlatOn S y f) (v : Fin d → S) :
    Phi_d d f (fun i => (v i).val) = 0 := by
  unfold Phi_d
  rw [← hf _ y]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' hd
  let a := v 0
  let b := Fin.tail v 0
  apply cube_zero_on (f := diff b.val (diff a.val f)) _ (Fin.tail (Fin.tail v))
  intro u hu
  have eq (w) (hw : w ∈ S) : diff a.val f (y+w) = f (y+a.val) + f y := by
    rw [diff_apply,he _ hw _ a.property,CharTwo.sub_eq_add]
    exact (show ∀ u v w : B, u+v+w+u = v+w by decide) _ _ _
  rw [diff_apply,add_assoc,eq _ (S.add_mem hu b.property),eq _ hu,sub_self]

theorem bias_floor (hd : 2 ≤ d) (hf : f ∈ RM _ d) :
    (1/2 : ℚ)^m ≤ bias d f := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hh := single_le_sum (s := univ) (f := fun u => bias (d+1) (diff u f))
    (fun u _ => bias_nonneg (rm_succ.mp hf u)) (mem_univ 0)
  rw [show diff 0 f = 0 by ext; simp,bias_zero] at hh
  rw [bias_succ,avg,cube_card,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow]
  exact div_le_div_of_nonneg_right hh (by positivity)

theorem bias_ceiling (h : Computes F s) (hs : Function.Surjective F)
    (hd : 2 ≤ d) (hf : f ∈ RM _ d) (ha : f ∘ F ∈ A n) :
    (1/2 : ℚ)^(d*s) ≤ bias d f ∧ (1/2 : ℚ)^m ≤ bias d f := by
  classical
  obtain ⟨S,y,hm,he⟩ := large_piece h hs
  refine ⟨le_trans ?_ (bias_ge_subspace S hd hf (flat_tensor hd hf (he f ha))),bias_floor hd hf⟩
  rw [mul_comm,pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [Module.card_eq_pow_finrank (K := B),cube_card,show Fintype.card B = 2 from ZMod.card _,
    Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow,div_le_div_iff₀ (by positivity)
      (by positivity),one_mul,mul_comm,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hm

theorem analytic_rank (h : Computes F s) (hs : Function.Surjective F)
    (hd : 2 ≤ d) (hf : f ∈ RM _ d) (ha : f ∘ F ∈ A n) (hb : bias d f ≤ (1/2 : ℚ)^a) :
    a ≤ d*s ∧ a ≤ m ∧ (d = 2 → a ≤ 2*s) := by
  obtain ⟨h1,h2⟩ := bias_ceiling h hs hd hf ha
  have h0 : StrictAnti (fun n : ℕ => (1/2 : ℚ)^n) :=
    pow_right_strictAnti₀ (by norm_num) (by norm_num)
  have hl : a ≤ d*s := le_of_not_gt (fun hh => (h0 hh).not_ge (h1.trans hb))
  exact ⟨hl,le_of_not_gt (fun hh => (h0 hh).not_ge (h2.trans hb)),by rintro rfl; exact hl⟩

theorem affine_RM (n : ℕ) : A n ≤ RM (Cube n) 1 := by
  intro a ha y x
  obtain ⟨L,c,hc⟩ := affine_parts ha
  change diff (y 0) a x = diff (y 0) a 0
  simp [hc]

theorem program_circuit (hp : Program (A n) k P) :
    ∃ C : Circuit (Cube n), C.mcSize = k ∧ P ≤ wires C.gates := by
  induction hp with
  | start => exact ⟨⟨[],trivial⟩,rfl,affine_RM _⟩
  | @gate j P u v _ hu hv ih =>
    obtain ⟨C,hc,hp⟩ := ih
    refine ⟨⟨(u,v)::C.gates,C.legal,hp hu,hp hv⟩,?_,sup_le_sup_right hp _⟩
    simp [Circuit.mcSize] at hc ⊢
    exact hc

end RhoFloor.Track84
