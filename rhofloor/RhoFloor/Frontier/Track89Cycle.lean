module

public import RhoFloor.Frontier.Track89Rectangle

@[expose] public section
namespace RhoFloor.Track89

open Finset
noncomputable section

variable {W V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def cycleSign (i : ℕ) : ℝ := if i = 0 then -1 else 1

def cycleTarget [DecidableEq W] (v spare : ℕ → W) (i : ℕ) (a : W) : ℝ :=
  if a = spare i then -1 else if a = v (i+1) then cycleSign i else 1

theorem cycle_avoid [DecidableEq W] (G : SpinGram W V) (mux : Bool) {l : ℕ}
    (hl : 0 < l) (v spare x y z : ℕ → W) (close : v l = v 0)
    (sep : ∀ i < l, v i ≠ v (i+1) ∧ v i ≠ spare i ∧ v (i+1) ≠ spare i)
    (h : ∀ i < l, ∀ a, a = v i ∨ a = v (i+1) ∨ a = spare i →
      matchedRows G mux a (x i) (y i) (z i) (cycleTarget v spare i a)) : False := by
  apply matched_cycle G v cycleSign close
  · rw [prod_eq_single_of_mem 0 (mem_range.mpr hl)]
    · simp [cycleSign]
    exact fun i _ hi => by simp [cycleSign,hi]
  intro i hi
  obtain ⟨h₁,h₂,h₃⟩ := sep i hi
  have L := h i hi (v i) (by simp)
  have R := h i hi (v (i+1)) (by simp)
  have S := h i hi (spare i) (by simp)
  simp only [cycleTarget,ite_eq_right h₁,ite_eq_right h₂,ite_eq_right h₃,
    ↓reduceIte] at L R S
  simpa using matched_link G mux (by norm_num) (by norm_num)
    (by simp [cycleSign]) L S L R

theorem reduced_xor (a b : V) (t u q : ℝ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (ht : t^2 = 1) (hu : u^2 = 1)
    (h : q = t * inner ℝ a b) (g : q = u) : a = (t*u) • b := by
  have eq : inner ℝ a b = t*u := by rw [← g,h,← mul_assoc,← pow_two,ht,one_mul]
  have hz : ‖a - (t*u) • b‖^2 = 0 := by
    rw [norm_sub_sq_real,norm_smul,real_inner_smul_right,eq,ha,hb,Real.norm_eq_abs]
    rw [mul_one,sq_abs,← pow_two (t*u),mul_pow,ht,hu]
    norm_num
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))

theorem xor_identity {ι : Type} [Fintype ι] [DecidableEq ι]
    (a b c o : ι) (t : ℝ) (hab : a ≠ b) (hco : c ≠ o) :
    (1 : Matrix ι ι ℝ).PosSemidef ∧ (1 : Matrix ι ι ℝ) a b = t*(1 : Matrix ι ι ℝ) c o := by
  exact ⟨Matrix.PosSemidef.one,by simp [hab,hco]⟩


def spinBool (b : Bool) : ℝ := if b then -1 else 1

def matchedValue (mux a x y z : Bool) : ℝ :=
  if mux then spinBool (if a then y else x) * spinBool z
  else spinBool y * spinBool z * spinBool (a && x)

def pointGram (f : W → Bool) : SpinGram W ℝ where
  pair a b := spinBool ((a.map f).getD false) * spinBool ((b.map f).getD false)
  sym := by intro a b; exact mul_comm _ _
  cancel := by
    intro a b c
    simp only [RCLike.inner_apply,starRingEnd_apply,star_trivial]
    cases (a.map f).getD false <;> cases (b.map f).getD false <;> cases (c.map f).getD false <;> norm_num [spinBool]
  unit := by
    intro a b
    cases (a.map f).getD false <;> cases (b.map f).getD false <;> norm_num [spinBool]

theorem point_rows (f : W → Bool) (mux : Bool) (a x y z : W) :
    matchedRows (pointGram f) mux a x y z (matchedValue mux (f a) (f x) (f y) (f z)) := by
  cases mux
  · simp [matchedRows,matchedValue,andRows,singleSpin,twoSpin,pointGram]
    cases f a <;> cases f x <;> cases f y <;> cases f z <;> norm_num [spinBool]
  simp [matchedRows,matchedValue,muxRows,singleSpin,twoSpin,pointGram]
  cases f a <;> cases f x <;> cases f y <;> cases f z <;> norm_num [spinBool]

theorem cycle_missed [DecidableEq W] (mux : Bool) {l : ℕ} (hl : 0 < l)
    (v spare x y z : ℕ → W) (close : v l = v 0)
    (sep : ∀ i < l, v i ≠ v (i+1) ∧ v i ≠ spare i ∧ v (i+1) ≠ spare i)
    (f : W → Bool) : ∃ i < l, ∃ a, (a = v i ∨ a = v (i+1) ∨ a = spare i) ∧
      matchedValue mux (f a) (f (x i)) (f (y i)) (f (z i)) ≠ cycleTarget v spare i a := by
  by_contra! h
  apply cycle_avoid (pointGram f) mux hl v spare x y z close sep
  intro i hi a ha
  rw [← h i hi a ha]
  exact point_rows _ _ _ _ _ _
