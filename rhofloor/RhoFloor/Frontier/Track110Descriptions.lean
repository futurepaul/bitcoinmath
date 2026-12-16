module
public import RhoFloor.Frontier.Track110Base

@[expose] public section
namespace RhoFloor.Track110
open Finset Module Track105
open scoped Classical
noncomputable section

def positiveCNF {n : ℕ} (F : Finset (Finset (Fin n))) (x : Fin n → Bool) : Prop :=
  ∀ C ∈ F, ∃ i ∈ C, x i = true

theorem triple_test {n : ℕ} (F : Finset (Finset (Fin n))) (width : ∀ C ∈ F, C.card = 3)
    (C : Finset (Fin n)) (h : C.card = 3) :
    positiveCNF F (fun i => decide (i ∉ C)) ↔ C ∉ F := by
  constructor
  · intro valid mem
    obtain ⟨i,hi,e⟩ := valid C mem
    exact of_decide_eq_true e hi
  intro absent D mem
  by_contra! fail
  have sub : D ⊆ C := by simpa [Finset.subset_iff] using fail
  exact absent ((eq_of_subset_of_card_le sub (by rw [width D mem,h])) ▸ mem)

theorem description_bits (n s : ℕ) :
    2*(∑ i ∈ range s, (n+i+1))+n+s+1 = s^2+2*s*n+2*s+n+1 := by
  induction s with
  | zero => simp
  | succ s ih => rw [sum_range_succ]; nlinarith

theorem description_count (n s extra : ℕ) {D : Type} [Fintype D]
    (size : Fintype.card D ≤ 2^(s^2+2*s*n+2*s+n+1+extra))
    (eval : D → (Fin n → Bool) → Prop)
    (cover : ∀ F, (∀ C ∈ F, Finset.card C = 3) → ∃ d, eval d = positiveCNF F) :
    n.choose 3 ≤ s^2+2*s*n+2*s+n+1+extra := by
  let triples := powersetCard 3 (univ : Finset (Fin n))
  have ok (F : triples.powerset) : ∀ C ∈ F.val, C.card = 3 :=
    fun C hc => (mem_powersetCard.mp (mem_powerset.mp F.property hc)).2
  choose desc hd using fun F : triples.powerset => cover _ (ok F)
  have inj : Function.Injective desc := by
    intro F G eq
    have e := (hd F).symm.trans ((congrArg eval eq).trans (hd G))
    apply Subtype.ext
    ext C
    by_cases h : C.card = 3
    · apply not_iff_not.mp
      rw [← triple_test _ (ok F) _ h,← triple_test _ (ok G) _ h,e]
    exact iff_of_false (fun a => h (ok F _ a)) (fun b => h (ok G _ b))
  have h := (Fintype.card_le_of_injective desc inj).trans size
  rw [Fintype.card_coe,card_powerset,card_powersetCard,card_univ,Fintype.card_fin] at h
  exact (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp h

/-- Finite lower bound, with an explicit linear error term. -/
theorem cubic_obstruction (n s : ℕ) (hn : 2 ≤ n)
    (h : n.choose 3 ≤ s^2+2*s*n+2*s+n+1) :
    (n:ℝ) * Real.sqrt n / Real.sqrt 6 - n - 1 ≤ s := by
  have e := Nat.descFactorial_eq_factorial_mul_choose n 3
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,
    Nat.factorial_succ,Nat.factorial_zero] at e
  have eq := congrArg Nat.cast (α := ℕ) (β := ℝ) e
  simp only [Nat.cast_mul,Nat.cast_sub hn,Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one,
    Nat.cast_ofNat] at eq
  norm_num at eq
  have le : (n.choose 3:ℝ) ≤ (s:ℝ)^2+2*s*n+2*s+n+1 := by exact_mod_cast h
  have h' : (n:ℝ)^3 ≤ 6*((s:ℝ)+n+1)^2 := by
    nlinarith [sq_nonneg (n:ℝ),Nat.cast_nonneg (α := ℝ) n]
  rw [sub_le_iff_le_add,sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by norm_num)]
  linarith

end
end RhoFloor.Track110
