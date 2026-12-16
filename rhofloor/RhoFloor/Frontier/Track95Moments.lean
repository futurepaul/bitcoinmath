module

public import RhoFloor.Frontier.Track88Transfer

@[expose] public section
noncomputable section
namespace RhoFloor.Track95
open RhoFloor.Track74 RhoFloor.Track88
open Finset hiding val
open scoped BigOperators

open scoped Classical
variable {m k : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]

def oddPairs := Nat.rec (motive := fun _ => ℕ) 1 (fun j z => (2*j+1)*z)

private theorem pairs_succ (j : ℕ) : oddPairs (j+1) = (2*j+1)*oddPairs j := rfl

def evenWords (m k : ℕ) :=
  univ.filter fun p : Fin k → Fin m => ∀ x : Cube m, ∑ i, x (p i) = 0

private theorem pair_deletion (p : Fin (k+2) → Fin m) (h : p ∈ evenWords m (k+2)) :
    ∃ (a : Fin m) (i : Fin (k+1)) (r : Fin k → Fin m), r ∈ evenWords m k ∧
      p = Fin.cons a ((Fin.cons a r) ∘ Equiv.swap 0 i) := by
  let a := p 0
  let t : Fin (k+1) → Fin m := fun j => p j.succ
  have e (x : Cube m) : x a + ∑ j, x (t j) = 0 := by
    have z := (mem_filter.mp h).2 x
    rw [Fin.sum_univ_succ] at z
    exact z
  have rep : ∃ i, t i = a := by
    by_contra! hn
    have g := e (Pi.single a 1)
    simp [hn] at g
  obtain ⟨i,hi⟩ := rep
  let w := t ∘ Equiv.swap 0 i
  have w0 : w 0 = a := by simp [w,hi]
  refine ⟨a,i,Fin.tail w,mem_filter.mpr ⟨mem_univ _,fun x => ?_⟩,?_⟩
  · have g : x a + ∑ j, x (w j) = 0 := by
      rw [show (∑ j, x (w j)) = ∑ j, x (t j) from
        Equiv.sum_comp (Equiv.swap 0 i) (fun j => x (t j))]
      exact e x
    rw [Fin.sum_univ_succ,w0,← add_assoc,twice,zero_add] at g
    exact g
  have hw : Fin.cons (α := fun _ : Fin (k+1) => Fin m) a (Fin.tail w) = w :=
    by rw [← w0,Fin.cons_self_tail]
  rw [hw,show w ∘ Equiv.swap 0 i = t by funext j; simp [w]]
  exact (Fin.cons_self_tail p).symm

theorem pairing_count (m j : ℕ) : (evenWords m (2*j)).card ≤ oddPairs j*m^j := by
  induction j with
  | zero =>
    apply le_trans (card_le_univ _)
    simp [oddPairs]
  | succ j ih =>
    let f : Fin m × Fin (2*j+1) × (Fin (2*j) → Fin m) → Fin (2*j+2) → Fin m :=
      fun z => Fin.cons z.1 ((Fin.cons z.1 z.2.2) ∘ Equiv.swap 0 z.2.1)
    rw [mul_add,mul_one]
    have surj : evenWords m (2*j+2) ⊆
        (univ ×ˢ (univ ×ˢ evenWords m (2*j))).image f := by
      intro p hp
      obtain ⟨a,i,r,hr,eq⟩ := pair_deletion p hp
      exact mem_image.mpr ⟨(a,i,r),by simp [hr],eq.symm⟩
    refine (card_le_card surj).trans (card_image_le.trans ?_)
    rw [card_product,card_product,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin,
      pairs_succ,pow_succ]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)).trans_eq (by ring)

theorem mask_moment (X : Ω → Cube m) {ε : ℝ} (pos : 0 ≤ ε) (h : Biased X ε) (j : ℕ) :
    (𝔼 w, (∑ i, sign (X w i))^(2*j)) ≤ oddPairs j*(m:ℝ)^j+ε*m^(2*j) := by
  let g := fun (p : Fin (2*j) → Fin m) (x : Cube m) => ∑ i, x (p i)
  have term (p : Fin (2*j) → Fin m) :
      (𝔼 w, ∏ i, sign (X w (p i))) ≤
        (if p ∈ evenWords m (2*j) then 1 else 0)+ε := by
    have e (w) : ∏ i, sign (X w (p i)) = sign (g p (X w)) := by
      unfold g
      generalize (univ : Finset (Fin (2*j))) = s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,ih,sign_add]
    simp_rw [e]
    split
    next hp =>
      have z : g p = 0 := funext ((mem_filter.mp hp).2)
      simpa [z] using pos
    next hp =>
      rw [zero_add]
      exact (le_abs_self _).trans (h (g p) (fun x y => by simp [g,sum_add_distrib])
        (fun e => hp (mem_filter.mpr ⟨mem_univ _,fun x => congrFun e x⟩)))
  simp_rw [Fintype.sum_pow,expect_sum_comm]
  refine (sum_le_sum fun p _ => term p).trans ?_
  rw [sum_add_distrib,sum_boole,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,mul_comm _ ε]
  apply add_le_add _ le_rfl
  simpa using (show ((evenWords m (2*j)).card : ℝ) ≤ ((oddPairs j*m^j : ℕ) : ℝ) by
    exact_mod_cast pairing_count m j)

def maskWeight (x : Cube m) := ∑ i, val (x i)

theorem heavy_tail (X : Ω → Cube m) {ε δ : ℝ} (hp : 0 ≤ ε) (h : Biased X ε)
    (hl : 0 < δ) (hm : 0 < m) (j : ℕ) :
    (𝔼 w, if (1/2+δ)*m < maskWeight (X w) then (1:ℝ) else 0) ≤
      (oddPairs j*(m:ℝ)^j+ε*m^(2*j))/(2*δ*m)^(2*j) := by
  rw [le_div_iff₀ (by positivity),expect_mul]
  refine le_trans (expect_le_expect ?_) (mask_moment X hp h j)
  intro w _
  have e : (∑ i, sign (X w i)) = m-2*maskWeight (X w) := by
    have eq (a : F) : sign a = 1-2*val a := by rcases bit a with rfl|rfl <;> norm_num [val]
    simp [eq,sum_sub_distrib,← mul_sum,maskWeight]
  split
  next ht =>
    rw [one_mul,e,← Even.neg_pow (even_two_mul j) ((m:ℝ)-2*maskWeight (X w))]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [zero_mul]
  exact Even.pow_nonneg (even_two_mul _) _

theorem powering_tail (m k j : ℕ) (hm : 0 < m) (hk : 0 < k) :
    ∃ X : Cube (2*k) → Cube m, Biased X (m/(2:ℝ)^k) ∧
    (𝔼 w, if (0.52:ℝ)*m < maskWeight (X w) then (1:ℝ) else 0) ≤
      (oddPairs j*(m:ℝ)^j+(m/2^k)*m^(2*j))/(0.04*m)^(2*j) := by
  obtain ⟨X,h⟩ := small_bias m k hk
  refine ⟨X,h,?_⟩
  convert heavy_tail X (by positivity) h (by norm_num : (0:ℝ) < 0.02) hm j using 1 <;> norm_num

end RhoFloor.Track95
