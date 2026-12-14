module

public import RhoFloor.Frontier.Track61PermJets

@[expose] public section

namespace RhoFloor.Track61
noncomputable section
open Module Submodule Finset Equiv RhoFloor.Track58

variable {m : ℕ}
abbrev Block (m : ℕ) := Fin m → Fin m → ℝ
abbrev Edge (m : ℕ) := Fin m → ℝ
abbrev Data4 (m : ℕ) := Block m × Edge m × Edge m × ℝ

def constraints (m : ℕ) : Data4 m →ₗ[ℝ] Edge m × Edge m × ℝ × ℝ where
  toFun z := (fun i => ∑ j, z.1 i j, fun j => ∑ i, z.1 i j, ∑ i, z.2.1 i, ∑ i, z.2.2.1 i)
  map_add' := by intros; simp [sum_add_distrib]; exact ⟨rfl,rfl⟩
  map_smul' := by intros; simp [Finset.mul_sum]; constructor <;> funext i <;> simp [Finset.mul_sum]

abbrev Centered (m : ℕ) := (constraints m).ker

theorem centered_lower (hm : 1 ≤ m) : m^2 ≤ finrank ℝ (Centered m) := by
  have hp : (constraints m).range < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro h
    obtain ⟨⟨Y,u,v,c⟩,he⟩ := LinearMap.range_eq_top.mp h (1,0,0,0)
    have hr : (fun i => ∑ j, Y i j) = 1 := congrArg Prod.fst he
    have hc : (fun j => ∑ i, Y i j) = 0 := congrArg (fun x => x.2.1) he
    have hs := sum_comm (s := univ) (t := univ) (f := Y)
    rw [hr,hc] at hs
    simp at hs
    omega
  have h := finrank_lt_finrank_of_lt hp
  have hh := (constraints m).finrank_range_add_finrank_ker
  simp only [finrank_top,Data4,Edge,Block,Module.finrank_prod,Module.finrank_pi,
    Module.finrank_pi_fintype,Module.finrank_self,Fintype.card_fin] at h hh
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hh
  have hz : finrank ℝ (constraints m).range + finrank ℝ (Centered m) = m*m+(m+(m+1)) := hh
  rw [sq]
  apply Nat.le_of_add_le_add_left (a := finrank ℝ (constraints m).range)
  rw [hz]
  exact le_trans (Nat.add_le_add_right (Nat.le_of_lt_succ h) _) (Nat.add_comm _ _).le

def pieces (Y : Block m) (u v : Edge m) (c : ℝ) : Entries (Rows m) :=
  fun p => match p with
    | (none,none) => 0
    | (some i,none) => 2*u i - c
    | (none,some j) => 2*v j + c
    | (some i,some j) => Y i j + u i + v j

def assemble (m : ℕ) : Data4 m →ₗ[ℝ] Entries (Rows m) where
  toFun z := pieces z.1 z.2.1 z.2.2.1 z.2.2.2
  map_add' := by
    intro x y
    funext ⟨i,j⟩
    cases i <;> cases j <;> simp [pieces] <;> ring
  map_smul' := by
    intro a x
    funext ⟨i,j⟩
    cases i <;> cases j <;> simp [pieces] <;> ring

def innerFactor : ℕ → ℝ
  | 0 | 1 => 1
  | k+2 => k.factorial

theorem inner_eq (i k : Fin m) (h : k ≠ i) :
    innerFactor m = ((m+1-3).factorial : ℝ) := by
  match m with
  | 0 => exact Fin.elim0 i
  | 1 => exact (h (Subsingleton.elim _ _)).elim
  | _+2 => rfl

theorem edge_factor (u : Edge m) (hu : ∑ i, u i = 0) (i : Fin m) :
    innerFactor m * ((m : ℝ) - 1) * u i = ((m-1).factorial : ℝ) * u i := by
  match m with
  | 0 => exact Fin.elim0 i
  | 1 =>
    rw [Fintype.sum_unique] at hu
    rw [Subsingleton.elim i default,hu,mul_zero,mul_zero]
  | k+2 =>
    simp only [innerFactor,show k+2-1 = k+1 by omega,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,
      Nat.cast_one,Nat.cast_ofNat]
    ring

def hAction (x : Entries (Rows m)) (p : Rows m × Rows m) :=
  ∑ q, hessA none p q * x q

theorem skip_sum (i : Fin m) (f : Fin m → ℝ) :
    (∑ k, if k = i then 0 else f k) = ∑ k ∈ univ.erase i, f k := by
  rw [← sum_erase_add _ _ (mem_univ i),ite_eq_left rfl,add_zero]
  exact sum_congr rfl fun k hk => ite_eq_right (mem_erase.mp hk).1

theorem interior_sum (i j : Fin m) (x : Entries (Rows m)) :
    hAction x (some i,some j) =
      ((m-1).factorial : ℝ) * ((∑ k ∈ univ.erase i, x (some k,none)) +
        (∑ l ∈ univ.erase j, x (none,some l)) + x (none,none)) +
      (-2 * innerFactor m) * ∑ k ∈ univ.erase i, ∑ l ∈ univ.erase j, x (some k,some l) := by
  have h (k l : Fin m) : hessA none (some i,some j) (some k,some l) =
      if k = i then 0 else if l = j then 0 else -2 * innerFactor m := by
    by_cases hk : k = i
    · simp [hk,hessA]
    simp [hessA,hk,inner_eq i k hk]
  simp only [hAction,Fintype.sum_prod_type,Rows,Fintype.sum_option,h]
  simp only [hessA,Option.some.injEq,reduceCtorEq,or_false,false_or,true_or,
    ite_true,ite_false,Fintype.card_option,Fintype.card_fin,show m+1-2 = m-1 by omega,
    ite_mul,zero_mul,Finset.sum_add_distrib]
  simp only [sum_ite_irrel,sum_const_zero,skip_sum,← Finset.mul_sum]
  ring

theorem edge_sum (i : Fin m) (x : Entries (Rows m)) :
    hAction x (some i,none) =
      ((m-1).factorial : ℝ) * ((∑ l, x (none,some l)) +
        ∑ k ∈ univ.erase i, ∑ l, x (some k,some l)) := by
  simp only [hAction,Fintype.sum_prod_type,Rows,Fintype.sum_option,hessA,reduceCtorEq,
    Option.some.injEq,or_false,true_or,or_true,ite_true,ite_false,
    Fintype.card_option,Fintype.card_fin,show m+1-2 = m-1 by omega,ite_mul,zero_mul,
    zero_add,← Finset.mul_sum,sum_ite_irrel,sum_const_zero]
  rw [skip_sum,← Finset.mul_sum,← mul_add]

theorem other_sum (j : Fin m) (x : Entries (Rows m)) :
    hAction x (none,some j) =
      ((m-1).factorial : ℝ) * ((∑ k, x (some k,none)) +
        ∑ l ∈ univ.erase j, ∑ k, x (some k,some l)) := by
  unfold hAction
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [Rows,Fintype.sum_option,hessA,reduceCtorEq,
    Option.some.injEq,false_or,true_or,ite_true,ite_false,
    Fintype.card_option,Fintype.card_fin,show m+1-2 = m-1 by omega,ite_mul,zero_mul,
    zero_add,← Finset.mul_sum,sum_ite_irrel,sum_const_zero]
  rw [skip_sum,← Finset.mul_sum,← mul_add]

variable (Y : Block m) (u v : Edge m) (c : ℝ)
  (hr : ∀ i, ∑ j, Y i j = 0) (hc : ∀ j, ∑ i, Y i j = 0)
  (hu : ∑ i, u i = 0) (hv : ∑ j, v j = 0)

include hr hu hv in
theorem pieces_tangent : differential none (pieces Y u v c) = 0 := by
  simp only [differential,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_prod_type,
    Fintype.sum_option,pieces,gradA,reduceCtorEq,or_false,or_true,
    ite_true,ite_false,mul_zero,zero_add,← Finset.mul_sum,sum_add_distrib,
    sum_sub_distrib,hr,hv,hu,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

include hr hc hu hv in
theorem pieces_interior (i j : Fin m) :
    hAction (pieces Y u v c) (some i,some j) = -2 * innerFactor m * Y i j := by
  rw [interior_sum]
  simp only [sum_erase_eq_sub (mem_univ _),pieces,sum_add_distrib,sum_sub_distrib,
    hr,hc,hu,hv,← Finset.mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linear_combination 2 * edge_factor u hu i + 2 * edge_factor v hv j

include hr hu hv in
theorem pieces_edge (i : Fin m) :
    hAction (pieces Y u v c) (some i,none) = (m.factorial : ℝ) * (c - u i) := by
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  rw [edge_sum,factorial_step hm,Nat.cast_mul]
  simp only [sum_erase_eq_sub (mem_univ _),pieces,sum_add_distrib,hr,hu,hv,← Finset.mul_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

include hc hu hv in
theorem pieces_other (j : Fin m) :
    hAction (pieces Y u v c) (none,some j) = (m.factorial : ℝ) * (-c - v j) := by
  have hm : 0 < m := Nat.zero_lt_of_lt j.isLt
  rw [other_sum,factorial_step hm,Nat.cast_mul]
  simp only [sum_erase_eq_sub (mem_univ _),pieces,sum_add_distrib,sum_sub_distrib,hc,hu,hv,
    ← Finset.mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

def fourSquares (z : Data4 m) :=
  2 * innerFactor m * (∑ i, ∑ j, z.1 i j ^ 2) +
  2 * (m.factorial : ℝ) * (∑ i, z.2.1 i ^ 2) +
  2 * (m.factorial : ℝ) * (∑ j, z.2.2.1 j ^ 2) +
  2 * m * (m.factorial : ℝ) * z.2.2.2 ^ 2

include hr hc hu hv in
theorem pieces_squares :
    -second none (pieces Y u v c) (pieces Y u v c) = fourSquares (Y,u,v,c) := by
  let a := innerFactor m
  let b := (m.factorial : ℝ)
  have hy :
      (∑ i, ∑ j, -2 * a * Y i j * (Y i j + u i + v j)) =
        -2 * a * (∑ i, ∑ j, Y i j ^ 2) := by
    simp only [mul_add,Finset.sum_add_distrib, mul_assoc,← Finset.mul_sum,← Finset.sum_mul,
      hr,zero_mul,mul_zero,add_zero,sq]
    have he : ∑ i, ∑ j, Y i j * v j = 0 := by
      rw [sum_comm]; simp [← Finset.sum_mul,hc]
    rw [he,mul_zero,mul_zero,add_zero]
  have he (w : Edge m) (hw : ∑ i, w i = 0) (s : ℝ) :
      (∑ i, b * (s - w i) * (2*w i - s)) =
        -2*b * (∑ i, w i ^ 2) - m*b*s^2 := by
    have h (i : Fin m) : b * (s - w i) * (2*w i - s) =
        -2*b * w i^2 + 3*b*s*w i - b*s^2 := by ring
    simp only [h,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,hw,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    ring
  change -(∑ p, hAction (pieces Y u v c) p * pieces Y u v c p) = _
  rw [Fintype.sum_prod_type]
  simp only [Rows,Fintype.sum_option,pieces_interior Y u v c hr hc hu hv,
    pieces_edge Y u v c hr hu hv,pieces_other Y u v c hc hu hv,pieces,
    mul_zero,zero_add,sum_add_distrib]
  rw [hy,he u hu c,show (∑ j, b * (-c - v j) * (2 * v j + c)) =
    -2*b * (∑ j, v j ^ 2) - m*b*(-c)^2 by simpa using he v hv (-c)]
  dsimp only [fourSquares,a,b]
  ring


theorem centered_spec (z : Centered m) :
    differential none (assemble m z) = 0 ∧
    -second none (assemble m z) (assemble m z) = fourSquares z.val := by
  obtain ⟨⟨Y,u,v,c⟩,hz⟩ := z
  change constraints m (Y,u,v,c) = 0 at hz
  simp only [constraints,LinearMap.coe_mk,AddHom.coe_mk,Prod.mk_eq_zero,
    funext_iff,Pi.zero_apply] at hz
  obtain ⟨hr,hc,hu,hv⟩ := hz
  exact ⟨pieces_tangent Y u v c hr hu hv,pieces_squares Y u v c hr hc hu hv⟩

theorem fourSquares_pos (hm : 1 ≤ m) (z : Data4 m) (hz : z ≠ 0) :
    0 < fourSquares z := by
  have hp : 0 < innerFactor m := by
    match m with
    | 0 | 1 => exact one_pos
    | _+2 => simp only [innerFactor]; positivity
  have hn {A : Type} [Fintype A] (f : A → ℝ) : 0 ≤ ∑ i, f i^2 := by positivity
  by_contra! h
  unfold fourSquares at h
  have h₁ : (∑ i, ∑ j, z.1 i j ^ 2) = 0 := by
    by_contra he
    have : 0 < ∑ i, ∑ j, z.1 i j ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm he)
    exact h.not_gt (by positivity)
  have h₂ : (∑ i, z.2.1 i ^ 2) = 0 := by
    by_contra he
    have := lt_of_le_of_ne (hn z.2.1) (Ne.symm he)
    exact h.not_gt (by positivity)
  have h₃ : (∑ j, z.2.2.1 j ^ 2) = 0 := by
    by_contra he
    have := lt_of_le_of_ne (hn z.2.2.1) (Ne.symm he)
    exact h.not_gt (by positivity)
  have h₄ : z.2.2.2 = 0 := by
    by_contra he
    exact h.not_gt (by positivity)
  have hzero (f : Edge m) (e : ∑ i, f i^2 = 0) : f = 0 := by
    funext i
    exact eq_zero_of_pow_eq_zero ((sum_eq_zero_iff_of_nonneg
      (fun j _ => sq_nonneg (f j))).mp e i (mem_univ i))
  exact hz (Prod.ext (funext fun i => hzero _ ((sum_eq_zero_iff_of_nonneg
    (fun j _ => hn (z.1 j))).mp h₁ i (mem_univ i)))
    (Prod.ext (hzero _ h₂) (Prod.ext (hzero _ h₃) h₄)))

def negSpace (m : ℕ) := ((assemble m).comp (Centered m).subtype).range

theorem negative_properties (hm : 1 ≤ m) :
    m^2 ≤ finrank ℝ (negSpace m) ∧ negSpace m ≤ (differential none).ker ∧
    ∀ x ∈ negSpace m, x ≠ 0 → second none x x < 0 := by
  let L := (assemble m).comp (Centered m).subtype
  have hs (z : Centered m) (hz : z ≠ 0) : second none (L z) (L z) < 0 := by
    have hp := fourSquares_pos hm z.val (fun he => hz (Subtype.ext he))
    rw [← (centered_spec z).2] at hp
    exact neg_pos.mp hp
  have hi : L.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    by_contra h
    have he := hs x h
    simp [LinearMap.mem_ker.mp hx,second] at he
  refine ⟨?_,?_,?_⟩
  · change _ ≤ finrank ℝ L.range
    rw [LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hi)]
    exact centered_lower hm
  · rintro _ ⟨z,rfl⟩
    exact (centered_spec z).1
  · rintro _ ⟨z,rfl⟩ h
    exact hs z (by rintro rfl; exact h (map_zero _))

end
end RhoFloor.Track61
