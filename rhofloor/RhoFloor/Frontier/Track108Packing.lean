module
public import RhoFloor.Frontier.Track108Base

@[expose] public section
namespace RhoFloor.Track108
open Finset Module Track105
open scoped Classical
noncomputable section

variable {X : Type}

/-- A maximal packing and its covering bound for an arbitrary symmetric ball relation. -/
theorem greedy_pack (A : Finset X) (ball : X → Finset X) (B : ℕ)
    (refl : ∀ x, x ∈ ball x) (symm : ∀ x y, x ∈ ball y → y ∈ ball x)
    (volume : ∀ x, (ball x).card ≤ B) :
    ∃ P ⊆ A, (∀ x ∈ P, ∀ y ∈ P, x ≠ y → x ∉ ball y) ∧ A.card ≤ P.card*B := by
  let separated := fun P : Finset X => ∀ x ∈ P, ∀ y ∈ P, x ≠ y → x ∉ ball y
  let family := A.powerset.filter separated
  obtain ⟨P,hP,opt⟩ := exists_max_image family card ⟨∅,by simp [family,separated]⟩
  obtain ⟨sub,sep⟩ := mem_filter.mp hP
  have inside := mem_powerset.mp sub
  have cover : A ⊆ P.biUnion ball := by
    intro x hx
    by_contra miss
    have far (y : X) (hy : y ∈ P) : x ∉ ball y := fun h => miss (mem_biUnion.mpr ⟨y,hy,h⟩)
    have fresh : x ∉ P := fun h => far x h (refl x)
    have h : insert x P ∈ family := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx inside),?_⟩
      intro u hu v hv ne
      rcases mem_insert.mp hu with rfl|hu' <;> rcases mem_insert.mp hv with rfl|hv'
      · exact (ne rfl).elim
      · exact far v hv'
      · exact fun h => far u hu' (symm _ _ h)
      exact sep u hu' v hv' ne
    have bad := opt _ h
    rw [card_insert_of_notMem fresh] at bad
    omega
  refine ⟨P,inside,sep,(card_le_card cover).trans (card_biUnion_le.trans ?_)⟩
  simpa using sum_le_card_nsmul P (fun x => (ball x).card) B (fun x _ => volume x)

theorem four_cauchy {k : ℕ} (p : Fin k → ℝ) :
    (∑ i, 2*p i*(1-p i))^2 ≤ 2*k*(∑ i, 2*(p i)^2*(1-p i)^2) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin k => (1:ℝ))
    (fun i => 2*p i*(1-p i))
  have e (x : ℝ) : (2*x*(1-x))^2 = 2*(2*x^2*(1-x)^2) := by ring
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,e,← mul_sum] at h
  simpa only [mul_left_comm,mul_comm,mul_assoc] using h

theorem four_offsets {k : ℕ} (p : Fin k → ℝ) (draw : Finset X)
    (good : X → Prop) (score : X → ℝ) (target : ℝ)
    (count : 0 < draw.card) (width : 0 < k)
    (expect : (draw.card:ℝ)*(∑ i, 2*(p i)^2*(1-p i)^2) = ∑ x ∈ draw, score x)
    (bad : ∑ x ∈ draw with ¬ good x, score x ≤ (draw.card:ℝ)*target)
    (packed : 4*k*target < (∑ i, 2*p i*(1-p i))^2) (pos : 0 ≤ target) :
    ∃ x ∈ draw, good x ∧ target < score x := by
  by_contra! fail
  have h := sum_le_card_nsmul (draw.filter good) score target
    (fun x hx => fail x (mem_filter.mp hx).1 (mem_filter.mp hx).2)
  rw [nsmul_eq_mul] at h
  have total := add_le_add (h.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_filter_le _ _)) pos)) bad
  rw [sum_filter_add_sum_filter_not,← expect] at total
  have less := packed.trans_le (four_cauchy p)
  have gap : 2*target < ∑ i, 2*(p i)^2*(1-p i)^2 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2*(k:ℝ))
    linarith
  linarith [mul_lt_mul_of_pos_left gap (by positivity : (0:ℝ) < draw.card)]

def signWalk : ℕ → ZMod 3 → ℕ :=
  Nat.rec (motive := fun _ => ZMod 3 → ℕ) (fun r => if r = 0 then 1 else 0)
    (fun _ prev r => prev (r-1)+prev (r+1))

theorem fair_step (n : ℕ) (r : ZMod 3) :
    signWalk (n+1) r = signWalk n (r-1)+signWalk n (r+1) := rfl

theorem three_eighths (n : ℕ) (h : 3 ≤ n) (r : ZMod 3) : 8*signWalk n r ≤ 3*2^n := by
  induction n, h using Nat.le_induction generalizing r with
  | base => revert r; decide +kernel
  | succ n _ ih =>
    rw [fair_step,pow_succ]
    have a := ih (r-1)
    have b := ih (r+1)
    omega

theorem simultaneous_trits (n a b : ℕ) (pos : 0 < n) (first : 8*a ≤ 3*n)
    (second : 8*b ≤ 3*n) : a+b < n := by omega

theorem recover_trit : ∀ u v shift : ZMod 3, shift ≠ 0 →
    (u = 0 ↔ v = 0) → (u+shift = 0 ↔ v+shift = 0) → u = v := by decide +kernel

end
end RhoFloor.Track108
