module

public import RhoFloor.Frontier.Track89Radius
public import Mathlib.Algebra.MvPolynomial.Degrees

@[expose] public section
namespace RhoFloor.Track89
open MvPolynomial Matrix Finset
open scoped Matrix
noncomputable section
variable {σ : Type} {d : ℕ}

abbrev Polynomial (σ : Type) := MvPolynomial σ Bit

/-- The multiplication budget is imposed on the operand. -/
inductive PC (F : Polynomial σ → Prop) (d : ℕ) : Polynomial σ → Prop
  | zero : PC F d 0
  | initial {p} : F p → p.totalDegree ≤ d → PC F d p
  | boolean (x : σ) : 2 ≤ d → PC F d (X x ^ 2 + X x)
  | add {p q} : PC F d p → PC F d q → PC F d (p+q)
  | times {p} (x : σ) : PC F d p → p.totalDegree < d → PC F d (p * X x)

variable {F : Polynomial σ → Prop} {p : Polynomial σ}

theorem pc_sum {I : Type} (s : Finset I) (f : I → Polynomial σ)
    (h : ∀ i ∈ s, PC F d (f i)) : PC F d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero
  | @insert a t ha ih =>
    rw [sum_insert ha]
    exact .add (h a (mem_insert_self ..)) (ih fun i hi => h i (mem_insert_of_mem hi))

private theorem pc_power (hp : PC F d p) (x : σ) (e : ℕ)
    (h : p.totalDegree + e ≤ d) : PC F d (p*X x^e) := by
  induction e with
  | zero => simpa using hp
  | succ e ih =>
    rw [pow_succ,← mul_assoc]
    apply PC.times x (ih (by omega))
    have ht := totalDegree_mul p (X x^e)
    rw [totalDegree_X_pow] at ht
    omega

private theorem pc_term (hp : PC F d p) (s : σ →₀ ℕ) (a : Bit)
    (h : p.totalDegree + s.sum (fun _ n => n) ≤ d) : PC F d (p*monomial s a) := by
  induction s using Finsupp.induction₂ with
  | zero =>
    rcases (by decide : ∀ x : Bit, x = 0 ∨ x = 1) a with rfl|rfl
    · simp only [map_zero,mul_zero]; exact .zero
    simpa using hp
  | add_single x e s _ _ ih =>
    rw [Finsupp.sum_add_index' (by simp) (by simp),Finsupp.sum_single_index (by simp)] at h
    rw [monomial_add_single,← mul_assoc]
    apply pc_power (ih (by omega))
    have ht := totalDegree_mul p (monomial s a)
    have he := totalDegree_monomial_le s a
    change (monomial s a).totalDegree ≤ s.sum (fun _ n => n) at he
    omega

theorem pc_multiply (hp : PC F d p) (q : Polynomial σ)
    (h : p.totalDegree + q.totalDegree ≤ d) : PC F d (p*q) := by
  rw [as_sum q,Finset.mul_sum]
  apply pc_sum
  intro i hi
  exact pc_term hp i _ (le_trans (Nat.add_le_add_left (le_totalDegree hi) _) h)

theorem binary_cancel (x : Polynomial σ) : x+x = 0 := by
  have e : (1:Polynomial σ) + 1 = 0 := by
    simpa using congrArg (C : Bit →+* Polynomial σ) (by decide : (1:Bit)+1=0)
  simpa only [add_mul,one_mul,zero_mul] using congrArg (fun t => t*x) e

theorem pc_clear {q : Polynomial σ} (hp : PC F d (p+q)) (hq : PC F d q) : PC F d p := by
  simpa only [add_assoc,binary_cancel,add_zero] using hp.add hq

variable {m n r : ℕ}
abbrev Slots (m n r : ℕ) := (Fin m × Fin r) ⊕ (Fin r × Fin n)

def leftVars (m n r : ℕ) : Matrix (Fin m) (Fin r) (Polynomial (Slots m n r)) :=
  of fun i k => X (.inl (i,k))

def rightVars (m n r : ℕ) : Matrix (Fin r) (Fin n) (Polynomial (Slots m n r)) :=
  of fun k j => X (.inr (k,j))

def uvSystem (r : ℕ) (Y : Matrix (Fin m) (Fin n) Bit) (p : Polynomial (Slots m n r)) :=
  ∃ i j, p = (leftVars m n r * rightVars m n r) i j + C (Y i j)

theorem missing_column (Y : Matrix (Fin m) (Fin n) Bit) {s : ℕ} (hs : s < Y.rank)
    (I : Fin s → Fin m) :
    ∃ (b : Fin n → Bit) (j : Fin m), (Y *ᵥ b) j = 1 ∧ ∀ i, (Y *ᵥ b) (I i) = 0 := by
  classical
  let W := LinearMap.range Y.mulVecLin
  let f (x : W) (i : Fin s) := x.val (I i)
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [Module.card_eq_pow_finrank (K := Bit) (V := W),Fintype.card_fun,Fintype.card_fin]
    exact pow_lt_pow_right₀ (by simpa only [Bit,ZMod.card] using (by decide : 1 < (2:ℕ))) hs)
  have hn : (x-y : W).val ≠ 0 := fun e => hne (sub_eq_zero.mp (Subtype.ext e))
  obtain ⟨b,hb⟩ := (x-y : W).property
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  refine ⟨b,j,?_,fun i => ?_⟩
  · rw [← Matrix.mulVecLin_apply,hb]
    exact (by decide : ∀ z : Bit, z ≠ 0 → z = 1) _ hj
  rw [← Matrix.mulVecLin_apply,hb]
  exact sub_eq_zero.mpr (congrFun he i)
