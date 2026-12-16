module
public import RhoFloor.Frontier.Track105Assembly
public import RhoFloor.Frontier.Track105Branch
public import RhoFloor.Frontier.Track105Terminal

@[expose] public section
namespace RhoFloor.Track105
open Finset Module
open scoped Classical
variable {X : Type} [AddCommGroup X] [Module Bit X] [Fintype X]

theorem recursive_count {s : ℕ} (A B : Fin s → Dual Bit (X × Cube s))
    (a b : Cube s) (L : Dual Bit (X × Cube s)) (c : Bit)
    (tri : ∀ x i z w, (∀ j < i, (z : Cube s) j = (w : Cube s) j) →
      (A i (x,z)+a i)*(B i (x,z)+b i) = (A i (x,w)+a i)*(B i (x,w)+b i)) :
    ∃ run : X → Cube s,
      (∀ x i, run x i = (A i (x,run x)+a i)*(B i (x,run x)+b i)) ∧
      (∑ x, signBit (L (x,run x)+c)) * 2^s =
        Fintype.card X * branch (fun t => signBit (phaseSum a b c t))
          (univ.toList.map (fun i (t : Fin s → Port) => t i))
          (univ.filter (fun t => rowSum A B L t = 0)).toList := by
  obtain ⟨run,h,eq⟩ := triangular_count A B a b L c tri
  refine ⟨run,h,?_⟩
  rw [eq,branch_correct,sum_map_toList,sum_filter]
  simp only [List.map_map,Function.comp_def,prod_map_toList]

theorem outside_span (S : Submodule Bit (Dual Bit X)) (L : Dual Bit X) (f : X → Bit)
    (outside : L ∉ S)
    (stable : ∀ x u, (∀ g ∈ S, g u = 0) → f (x+u) = f x) :
    ∑ x, signBit (f x + L x) = 0 := by
  have ne : L ∉ S.dualCoannihilator.dualAnnihilator := by
    rw [Subspace.dualCoannihilator_dualAnnihilator_eq]; exact outside
  rw [Submodule.mem_dualAnnihilator] at ne
  push Not at ne
  obtain ⟨u,hu,nz⟩ := ne
  have flip : signBit (L u) = -1 := by simp [signBit,nz]
  have e := Fintype.sum_equiv (Equiv.addRight u) (fun x => -signBit (f x + L x))
    (fun x => signBit (f x + L x)) (by
      intro x
      simp only [Equiv.coe_addRight,stable x u ((Submodule.mem_dualCoannihilator _).mp hu),
        map_add,← add_assoc,sign_sum,flip,mul_neg_one])
  rw [sum_neg_distrib] at e
  omega

theorem primal_sum (S : Submodule Bit (Dual Bit X)) (L : Dual Bit X) (f : X → Bit)
    (inside : L ∈ S)
    (stable : ∀ x u, (∀ g ∈ S, g u = 0) → f (x+u) = f x) :
    ∃ rep : Fin (2^finrank Bit S) → X,
      (∑ x, signBit (f x + L x)) =
      (Nat.card S.dualCoannihilator : ℤ) * ∑ i, signBit (f (rep i) + L (rep i)) := by
  let U := S.dualCoannihilator
  let Q := U.mkQ
  let _ := Fintype.ofFinite (X ⧸ U)
  have dim : finrank Bit (X ⧸ U) = finrank Bit S := by
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq S
    have i := U.finrank_quotient_add_finrank
    unfold U at *
    omega
  have card : Fintype.card (X ⧸ U) = 2^finrank Bit S := by
    rw [Module.card_eq_pow_finrank (K := Bit),dim]; rfl
  let index := Fintype.equivFinOfCardEq card
  choose rep hrep using U.mkQ_surjective
  let pair : ((X ⧸ U) × U) ≃ X := {
    toFun := fun p => rep p.1 + p.2.val
    invFun := fun x => (Q x,⟨x-rep (Q x),by
      apply (Submodule.Quotient.mk_eq_zero U).mp
      change Q _ = 0
      rw [map_sub,show Q (rep (Q x)) = Q x from hrep _,sub_self]⟩)
    left_inv := by
      rintro ⟨y,u⟩
      have e : Q (rep y+u.val) = y := by
        rw [map_add,show Q (rep y) = y from hrep _,show Q u.val = 0 from
          (Submodule.Quotient.mk_eq_zero U).mpr u.property,add_zero]
      ext <;> simp [e]
    right_inv := by intro x; simp }
  refine ⟨fun i => rep (index.symm i),?_⟩
  rw [← Equiv.sum_comp pair (fun x => signBit (f x + L x)),Fintype.sum_prod_type,
    ← Equiv.sum_comp index (fun i => signBit (f (rep (index.symm i)) + L (rep (index.symm i)))),
    mul_sum]
  apply sum_congr rfl
  intro y _
  have h (u : U) := (Submodule.mem_dualCoannihilator _).mp u.property
  change ∑ u : U, signBit (f (rep y + u.val) + L (rep y + u.val)) = _
  simp only [stable _ _ (h _),map_add,show ∀ u : U, L u.val = 0 from fun u => h u L inside,
    add_zero,sum_const,card_univ,nsmul_eq_mul,index.symm_apply_apply,Nat.card_eq_fintype_card]
  rfl

omit [Fintype X] in
theorem stable_trace {s : ℕ} (A B : Fin s → Dual Bit (X × Cube s))
    (a b : Cube s) (run : X → Cube s)
    (graph : ∀ x z, (∀ i, z i = (A i (x,z)+a i)*(B i (x,z)+b i)) ↔ z = run x)
    (x u : X) (silent : ∀ g ∈ (rawMap
      (fun i => (A i).comp (LinearMap.inl Bit X (Cube s)))
      (fun i => (B i).comp (LinearMap.inl Bit X (Cube s)))).range, g u = 0) :
    run (x+u) = run x := by
  symm
  apply (graph _ _).mp
  intro i
  have cell := (graph x (run x)).mpr rfl i
  have h := fun t : Cube s × Cube s => silent _ (LinearMap.mem_range_self _ t)
  have left : A i (u,0) = 0 := by
    simpa [rawMap,Pi.single_apply,LinearMap.sum_apply] using h (Pi.single i 1,0)
  have right : B i (u,0) = 0 := by
    simpa [rawMap,Pi.single_apply,LinearMap.sum_apply] using h (0,Pi.single i 1)
  rw [show (x+u,run x) = (x,run x)+(u,0) by simp,map_add,map_add,left,right,add_zero,add_zero]
  exact cell

def summand (j : ℕ) (i : Fin 4) : ℤ :=
  if i = 0 then (if j%2 = 0 then 10 else 0)
  else if i = 1 then (if j%2 = 0 then -6 * (-1:ℤ)^(j.choose 2) else 0)
  else if i = 2 then (if j = 0 then 60 else 0)
  else (if j = 6 then -15 else 0)

theorem four_terms (j : ℕ) (le : j ≤ 6) : (∑ i, summand j i) = blockValue j := by
  interval_cases j <;> decide +kernel

omit [AddCommGroup X] [Module Bit X] in
theorem weighted_expansion (l : ℕ) (ports : X → Fin l → Fin 6 → Bit) (phase : X → ℤ) :
    (∑ x, phase x * ∏ i, (if #{j | ports x i j ≠ 0}%2 = 0 then ∏ j, w (ports x i j) else 0)) =
    ∑ t : Fin l → Fin 4, ∑ x, phase x * ∏ i, summand #{j | ports x i j ≠ 0} (t i) := by
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum,← Fintype.prod_sum (fun i t => summand #{j | ports x i j ≠ 0} t)]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [four_terms _ (by simpa using card_filter_le univ (fun j => ports x i j ≠ 0))]
  exact port_weights _

theorem terminal_charge (k m l : ℕ) (positive : 0 < m) (cover : m+1 ≤ 4*l+2)
    (tight : l = 1 ∨ 4*l ≤ m+2) :
    min ((2:ℝ)^k) (2*4^l) / 8 ≤ 2^min (k:ℝ) ((m:ℝ)/2) := by
  have e := (expansion_size m l positive cover tight).2.2
  have sq : ((4:ℝ)^l)^2 ≤ 16*2^m := by exact_mod_cast e
  have eq : ((2:ℝ)^((m:ℝ)/2))^2 = 2^m := by
    rw [← Real.rpow_mul_natCast (by norm_num),Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num),
      Real.rpow_natCast]
  rw [div_le_iff₀ (by norm_num)]
  rcases le_total (k:ℝ) (m/2:ℝ) with h|h
  · rw [min_eq_left h,Real.rpow_natCast]
    exact min_le_of_left_le (by linarith [show 0 < (2:ℝ)^k by positivity])
  rw [min_eq_right h]
  apply min_le_of_right_le
  nlinarith [show 0 < (2:ℝ)^((m:ℝ)/2) by positivity]

theorem choose_counter (s r m : ℕ) (hr : r ≤ 2*s) (hm : m ≤ s)
    (work : ℝ) (bounded : work ≤ 2^budget (2*s-r) m) :
    (if 762*r ≤ 643*s then (2:ℝ)^r else work) ≤ (2:ℝ)^(643/762*(s:ℝ)) := by
  split_ifs with h
  · rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith [show 762*(r:ℝ) ≤ 643*s by exact_mod_cast h]
  apply bounded.trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have le := primal_dual s r m hr hm
  have ne : 643*(s:ℝ) < 762*r := by exact_mod_cast lt_of_not_ge h
  exact (min_le_iff.mp le).resolve_left (by linarith)

end RhoFloor.Track105
