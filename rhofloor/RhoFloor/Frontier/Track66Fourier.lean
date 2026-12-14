module

public import RhoFloor.Frontier.Track66RigidityAndGoldreich5RimWalls
@[expose] public section
namespace RhoFloor.Track66
open Matrix Finset
open scoped Matrix
noncomputable section

open Track57 Track60

variable {N m t : ℕ}

/-- Counts the actual square-free features used by the moment bound. -/
theorem subset_count (N : ℕ) (J : Finset ℕ) :
    Fintype.card {S : Finset (Fin N) // S.card ∈ J} = ∑ j ∈ J, N.choose j := by
  let F : Finset (Finset (Fin N)) := univ.filter fun S => S.card ∈ J
  have he (j) (hj : j ∈ J) : F.filter (fun S => S.card = j) = univ.powersetCard j := by
    ext S
    simp [F, and_iff_right_of_imp]
    exact fun h => h.symm ▸ hj
  have ht := sum_fiberwise_of_maps_to (s := F) (t := J) (g := Finset.card)
    (fun _ h => (mem_filter.mp h).2) (fun _ => (1:ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at ht
  rw [Fintype.card_subtype]
  change F.card = _
  rw [← ht]
  exact sum_congr rfl fun j hj => by rw [he j hj, card_powersetCard, card_univ, Fintype.card_fin]

theorem welch_parameters (N m t : ℕ) :
    Fintype.card (Ball N m) = ∑ j ∈ range (m+1), N.choose j ∧
    Fintype.card (ParitySets N t) = ∑ j ∈ range (t+1) with j%2 = t%2, N.choose j := by
  constructor
  · simpa only [Ball, mem_range, Nat.lt_succ_iff] using subset_count N (range (m+1))
  simpa only [ParitySets, mem_filter, mem_range, Nat.lt_succ_iff] using
    subset_count N ((range (t+1)).filter (fun j => j%2 = t%2))

def checkWord (T : Batch N m) (u : Dial N) : Dial m := fun i => T i ⬝ᵥ u

theorem walsh_delta (x y : Dial m) :
    (if x = y then (1:ℝ) else 0) =
      (∑ a : Dial m, sign (a ⬝ᵥ x) * sign (a ⬝ᵥ y)) / 2^m := by
  by_cases h : x = y
  · subst y
    rw [ite_eq_left rfl]
    simp only [← sq, sign_sq, sum_const, card_univ, nsmul_eq_mul, mul_one]
    simp [Dial,Word,Bit,ZMod.card]
  rw [ite_eq_right h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have hn : sign (x i) * sign (y i) = -1 := by
    rcases bit_cases (x i) with hx|hx <;> rcases bit_cases (y i) with hy|hy <;>
      simp [hx,hy,sign] at hi ⊢
  let e := Equiv.addRight (Pi.single i 1 : Dial m)
  let f (a : Dial m) := sign (a ⬝ᵥ x) * sign (a ⬝ᵥ y)
  have hf (a) : f (e a) = -f a := by
    rw [show e a = a + (Pi.single i 1 : Dial m) from rfl]
    simp only [f, add_dotProduct, single_one_dotProduct, sign_add]
    rw [mul_mul_mul_comm, hn, mul_neg_one]
  have he := Equiv.sum_comp e f
  simp only [hf,sum_neg_distrib] at he
  change 0 = (∑ a, f a) / 2^m
  rw [show ∑ a, f a = 0 by linarith only [he], zero_div]

/-- Unnormalized Walsh transform of the Hamming ball at the character Tα. -/
def ballWalsh (w : ℕ) (T : Batch N m) (a : Dial m) : ℝ :=
  ∑ e : Ball N w, sign (a ⬝ᵥ checkWord T (bits e.val))

theorem column_syndrome (T : Batch N m) (v : Dial N) (w : ℕ) :
    (∑ e : Ball N w, if checkWord T (bits e.val) = checkWord T v then (1:ℝ) else 0) =
      (∑ a : Dial m, sign (a ⬝ᵥ checkWord T v) * ballWalsh w T a) / 2^m := by
  simp_rw [walsh_delta]
  rw [← Finset.sum_div, sum_comm]
  simp only [ballWalsh, Finset.mul_sum, mul_comm]

def columnErrors (e : Fin N → Ball N t) : Square N := of fun i j => bits (e j).val i

theorem ballIndicator_column_fourier (A : Square N) (T : Batch N m) (w : ℕ) :
    syndromeCount A (columnErrors (t := w)) T =
      ∏ j, (∑ a : Dial m, sign (a ⬝ᵥ checkWord T (A.col j)) * ballWalsh w T a) / 2^m := by
  simp_rw [← column_syndrome]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro e _
  have he : act (columnErrors e)ᵀ T = act Aᵀ T ↔
      ∀ j, checkWord T (bits (e j).val) = checkWord T (A.col j) := by
    simp only [funext_iff, act, checkWord, mulVec, columnErrors, transpose_apply, of_apply,
      dotProduct_comm (T _), Matrix.col]
    exact forall_comm
  simp only [he]
  split
  · next h => simp [h]
  next h =>
    push Not at h
    obtain ⟨j,hj⟩ := h
    exact (prod_eq_zero (mem_univ j) (ite_eq_right hj)).symm
