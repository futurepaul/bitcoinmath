module
public import RhoFloor.Frontier.Track110Assembly

@[expose] public section
namespace RhoFloor.Track110
open Finset Module Track105
open scoped Classical
noncomputable section

theorem output_count {n : ℕ} (read : Cube n → Bit) :
    2*(#{x | read x ≠ 0} : ℤ) = 2^n - ∑ x, signBit (read x) := by
  have h := ones_recovery read
  rw [show Fintype.card (Cube n) = 2^n by simp [Cube,Bit,ZMod.card],
    Nat.cast_pow,Nat.cast_ofNat] at h
  linarith

theorem choose_raw {X : Type} (P : Finset X) (s r : ℕ)
    (count : (P.card:ℝ) ≤ (2:ℝ)^((s:ℝ)-973*r/10000)) :
    min ((2:ℝ)^(2*r)) P.card ≤ (2:ℝ)^(20000*(s:ℝ)/20973) := by
  have h := (raw_crossing s r).1
  rw [min_le_iff] at h ⊢
  rcases h with e|e
  · left
    rw [← Real.rpow_natCast,Nat.cast_mul,Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) e
  exact Or.inr (count.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) e))

/-- One charge per retained history. H and L are the two procedures'
work counts after removal of the common polynomial overhead. -/
theorem paired_work {X : Type} (s : ℕ) (S : Finset X) (u C : X → ℝ)
    (p : Finset (List Bool)) (free : InformationTheory.IsPrefixFree (p : Set (List Bool)))
    (q b : List Bool → ℕ) (size : ∀ x ∈ p, q x = x.length+b x)
    (moment : ∑ x ∈ S, (2:ℝ)^(u x-s)*2^(lam*C x-delta*u x) ≤ 1)
    (T : ℕ) (cutoff : T = ⌈97300000*(s:ℝ)/2106926607⌉₊)
    (low : ∀ x ∈ p, 3*x.length+b x < T) :
    (∑ x ∈ S with T ≤ C x, (2:ℝ)^(1139*u x/1250)) +
      (∑ x ∈ p, (2:ℝ)^(q x+x.length))*2^(20000*(s:ℝ)/20973) ≤
      3*2^(2106480000*(s:ℝ)/2106926607) := by
  have cross := pair_crossing s (by positivity)
  have first := high_work S u C s T moment
  have second := (low_charge p free b q T size low).2
  have h := cross.2.2.1
  have k := cross.2.2.2
  rw [← cutoff] at h k
  have hh := first.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) h)
  have ll := mul_le_mul_of_nonneg_right second
    (show (0:ℝ) ≤ 2^(20000*(s:ℝ)/20973) by positivity)
  rw [← Real.rpow_natCast,← Real.rpow_add (by norm_num),add_comm (T:ℝ)] at ll
  have e := ll.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) k.le)
  rw [Real.rpow_add (by norm_num),Real.rpow_one] at e
  linarith

theorem formal_instance (E : Fin 2 → Cube 2) (α : Cube 2) :
    let P : Finset (Cube 2) := {0}
    MaskTree (fun x => #{i | (pushRow E x) i = 0}) (fun _ => 2)
      (fun x => #{i | (pushRow E x) i = 0 ∧ x i = 0})
      (fun x => #{A | passes E 0 0 α x A}) 2 4 0 0 0 P ∧
    (∀ A, passes E 0 0 α 0 A) := by
  have all (A) : passes E 0 0 α 0 A := by
    refine ⟨0,fun i => ?_⟩
    simp [scanTest,propagate,pushRow]
  intro P
  refine ⟨?_,all⟩
  apply MaskTree.forced 1
  apply MaskTree.forced 1
  have mass : #{A | passes E 0 0 α 0 A} = 4 := by simp [all,Cube,Bit,ZMod.card]
  have a : #{i | pushRow E 0 i = 0} = 2 := by simp [pushRow]
  have b : #{i | pushRow E 0 i = 0 ∧ (0:Cube 2) i = 0} = 2 := by simp [pushRow]
  have h := @MaskTree.leaf (Cube 2) _ (fun x => #{i | pushRow E x i = 0}) (fun _ => 2)
    (fun x => #{i | pushRow E x i = 0 ∧ x i = 0})
    (fun x => #{A | passes E 0 0 α x A}) 0
  simp only [mass,a,b] at h
  exact h

theorem impossible_mixed {A : Type} (b u v : ℚ) (aux : A → ℚ)
    (minimized : Bool → Bool → ℚ)
    (attains : ∀ i j, IsLeast (Set.range (fun a => b+(if i then u else 0)+
      (if j then v else 0)+aux a)) (minimized i j)) :
    minimized false false + minimized true true = minimized true false + minimized false true := by
  obtain ⟨a,ha⟩ := (attains false false).1
  have h (i j) : minimized i j = b+(if i then u else 0)+(if j then v else 0)+aux a := by
    obtain ⟨y,hy⟩ := (attains i j).1
    have t := (attains false false).2 (Set.mem_range_self y)
    have z := (attains i j).2 (Set.mem_range_self a)
    simp only [Bool.false_eq_true,↓reduceIte] at *
    linarith
  rw [h,h,h,h]
  simp
  ring

theorem minimum_order {A : Type} (b u v : ℚ) (aux : A → ℚ) :
    (¬ ∀ i j : Bool, IsLeast (Set.range (fun a => b+(if i then u else 0)+
      (if j then v else 0)+aux a)) (if i && j then (1:ℚ) else 0)) ∧
    (∀ i j k : Bit, IsLeast (Set.range (penalty i j k)) (value (i*j*k))) := by
  constructor
  · intro h
    have e := impossible_mixed b u v aux (fun i j => if i && j then 1 else 0) h
    norm_num at e
  intro i j k
  refine ⟨⟨i*j,(clause_gap i j k 0).2.1⟩,?_⟩
  rintro _ ⟨a,rfl⟩
  exact (clause_gap i j k a).1

theorem sat_minimum {I : Type} [Fintype I] [Nonempty I] (V : I → ℕ) :
    IsLeast (Set.range fun x => linearScore (fun i => (V i:ℚ)-1) x / Fintype.card I)
      (-(#{i | V i = 0}:ℚ) / Fintype.card I) := by
  rw [← sat_score]
  refine ⟨⟨minimizer (fun i => (V i:ℚ)-1),by simp only [optimum]⟩,?_⟩
  rintro _ ⟨x,rfl⟩
  exact div_le_div_of_nonneg_right (sign_floor _ _) (by positivity)

theorem pp_branches {I : Type} [Fintype I] (w : I → ℕ) (cap k : ℕ)
    (width : ∀ i, w i ≤ cap) (target : k ≤ Fintype.card I*cap) :
    k < ∑ i, w i ↔ 2*(Fintype.card I*cap) <
      2*(#{z : I × Fin cap | z.2.val < w z.1}+(Fintype.card I*cap-k)) := by
  rw [count_pairs w cap width]
  exact majority_padding _ _ _ target

end
end RhoFloor.Track110
