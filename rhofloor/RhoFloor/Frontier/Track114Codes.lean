module
public import RhoFloor.Frontier.Track114Splice

@[expose] public section
namespace RhoFloor.Track114
open Finset Module Track105
open scoped Classical
noncomputable section

open scoped symmDiff
abbrev Word (n : ℕ) := Finset (Fin n)
def ball (n d : ℕ) := (range (d+1)).biUnion fun j => powersetCard j (univ : Finset (Fin n))

theorem ball_size (n d : ℕ) : (ball n d).card = ∑ j ∈ range (d+1), n.choose j := by
  unfold ball
  rw [card_biUnion]
  · simp
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro t a b
  exact ne ((mem_powersetCard.mp a).2.symm.trans (mem_powersetCard.mp b).2)

def separated {n : ℕ} (d : ℕ) (C : Finset (Word n)) :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d < (x ∆ y).card

theorem packing (n d : ℕ) :
    ∃ C : Finset (Word n), separated d C ∧ 2^n ≤ C.card*(ball n d).card := by
  let valid := univ.filter (separated (n := n) d)
  obtain ⟨C,mem,maximal⟩ := exists_max_image valid card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [separated]⟩⟩
  have sep := (mem_filter.mp mem).2
  have close (x : Word n) : ∃ y ∈ C, (y ∆ x).card ≤ d := by
    by_contra! far
    have fresh : x ∉ C := by
      intro h
      simpa using far x h
    have inc : insert x C ∈ valid := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro y hy z hz ne
      rcases mem_insert.mp hy with rfl|a <;> rcases mem_insert.mp hz with rfl|b
      · contradiction
      · rw [symmDiff_comm]; exact far z b
      · exact far y a
      exact sep y a z b ne
    have := maximal _ inc
    rw [card_insert_of_notMem fresh] at this
    omega
  refine ⟨C,sep,?_⟩
  have cover : (univ : Finset (Word n)) ⊆
      (C ×ˢ ball n d).image (fun p => p.1 ∆ p.2) := by
    intro x _
    obtain ⟨y,hy,e⟩ := close x
    exact mem_image.mpr ⟨(y,y ∆ x),mem_product.mpr ⟨hy,mem_biUnion.mpr
      ⟨_,mem_range.mpr (Nat.lt_succ_of_le e),mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩⟩,
      symmDiff_symmDiff_cancel_left _ _⟩
  simpa [Word] using (card_le_card cover).trans card_image_le

theorem quarter_ball (n : ℕ) : (ball n (n/4)).card^4 * 3^(3*n) ≤ 4^(4*n) := by
  have h : (ball n (n/4)).card*3^(n-n/4) ≤ 4^n := by
    rw [ball_size,sum_mul,show (4:ℕ) = 1+3 by decide,add_pow]
    apply le_trans _ (sum_le_sum_of_subset (range_mono (by omega : n/4+1 ≤ n+1)))
    apply sum_le_sum
    intro j hj
    rw [one_pow,one_mul,Nat.cast_id,mul_comm (3^_)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by have := mem_range.mp hj; omega))
  have a := Nat.pow_le_pow_left h 4
  rw [mul_pow,← pow_mul,← pow_mul,mul_comm n 4] at a
  exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))) a

def entropyQuarter := 2-3/4*Real.logb 2 3

theorem gilbert_varshamov (r : ℕ) :
    ∃ C : Finset (Word (2^r)), separated (2^r/4) C ∧
      (1-entropyQuarter)*2^r ≤ Real.logb 2 C.card := by
  let n : ℕ := 2^r
  obtain ⟨C,sep,h⟩ := packing n (n/4)
  refine ⟨C,sep,?_⟩
  have pos : 0 < C.card*(ball n (n/4)).card := lt_of_lt_of_le (by positivity) h
  have a := Nat.pos_of_mul_pos_left pos
  have b := Nat.pos_of_mul_pos_right pos
  have e := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity)
    (show (2:ℝ)^n ≤ C.card*(ball n (n/4)).card by exact_mod_cast h)
  have w := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity)
    (show ((ball n (n/4)).card:ℝ)^4*3^(3*n) ≤ 4^(4*n) by exact_mod_cast quarter_ball n)
  have four : Real.logb 2 4 = 2 := by
    rw [show (4:ℝ) = 2^(2:ℕ) by norm_num,Real.logb_pow,Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [Real.logb_mul (by positivity) (by positivity),Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at e
  rw [Real.logb_mul (by positivity) (by positivity),Real.logb_pow,Real.logb_pow,Real.logb_pow,four] at w
  unfold n at e w
  push_cast at e w
  unfold entropyQuarter
  linarith

def rmEval {n : ℕ} (c : Word n → Bit) (x : Word n) := ∑ s ∈ x.powerset, c s

theorem unique_squarefree (n : ℕ) : Function.Injective (rmEval (n := n)) := by
  intro c d h
  funext x
  induction x using Finset.strongInductionOn with
  | _ x ih =>
    have e := congrFun h x
    unfold rmEval at e
    rw [← add_sum_erase _ _ (mem_powerset_self x),← add_sum_erase _ d (mem_powerset_self x)] at e
    have eq : ∑ s ∈ x.powerset.erase x, c s = ∑ s ∈ x.powerset.erase x, d s := by
      apply sum_congr rfl
      intro s hs
      obtain ⟨ne,sub⟩ := mem_erase.mp hs
      exact ih s (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp sub,ne⟩)
    rw [eq] at e
    exact add_right_cancel e

theorem reed_muller_dimension (n d : ℕ) :
    let encode := fun c : ball n d → Bit =>
      rmEval (fun s => if h : s ∈ ball n d then c ⟨s,h⟩ else 0)
    Function.Injective encode ∧ Fintype.card (ball n d → Bit) =
      2^(∑ j ∈ range (d+1), n.choose j) := by
  intro encode
  refine ⟨?_,by simp [Bit,ZMod.card,ball_size]⟩
  intro a b e
  have h := unique_squarefree n e
  funext s
  simpa [s.property] using congrFun h s.val

end
end RhoFloor.Track114
