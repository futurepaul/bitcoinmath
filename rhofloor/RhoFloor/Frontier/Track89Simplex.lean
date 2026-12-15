module

public import RhoFloor.Frontier.Track89Gram
public import RhoFloor.Frontier.Track89Dual3
public import RhoFloor.Frontier.Track89Dual4

@[expose] public section
namespace RhoFloor.Track89
open Matrix Finset
noncomputable section
-- COORDINATES

def simplex (i k : ℕ) : ℤ :=
  (([[32,0,0,0,0,0,0,0,0,0,0],
  [24,2,0,48,0,0,0,0,0,0,0],
  [24,-1,1,-24,24,0,0,0,0,0,0],
  [24,-1,-1,-24,-24,0,0,0,0,0,0],
  [24,-2,0,48,0,0,0,0,0,0,0],
  [24,1,-1,-24,24,0,0,0,0,0,0],
  [24,1,1,-24,-24,0,0,0,0,0,0],
  [24,2,0,-48,0,0,0,0,0,0,0],
  [24,-1,1,24,-24,0,0,0,0,0,0],
  [24,-1,-1,24,24,0,0,0,0,0,0],
  [24,-2,0,-48,0,0,0,0,0,0,0],
  [24,1,-1,24,-24,0,0,0,0,0,0],
  [24,1,1,24,24,0,0,0,0,0,0],
  [16,4,0,0,0,0,0,0,0,0,0],
  [19,0,0,57,-19,1,0,0,0,0,0],
  [19,0,0,57,19,0,1,0,0,0,0],
  [19,0,0,-57,19,0,0,1,0,0,0],
  [16,-2,2,0,0,0,0,0,0,0,0],
  [19,0,0,0,38,0,0,0,1,0,0],
  [19,0,0,-57,-19,0,0,0,0,1,0],
  [19,0,0,0,-38,0,0,0,0,0,1],
  [16,-2,-2,0,0,0,0,0,0,0,0]] : List (List ℤ))[i]?.getD [])[k]?.getD 0

def simplexLeft (i k : ℕ) : ℤ :=
  (([[6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,48,0,0,-48,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,48,96,0,-48,-96,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [-3,2,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [-9,2,4,0,2,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [-114,-76,76,0,-76,76,0,0,0,0,0,0,0,0,192,0,0,0,0,0,0,0],
  [228,-152,-76,0,-152,-76,0,0,0,0,0,0,0,0,0,192,0,0,0,0,0,0],
  [-114,76,-76,0,76,-76,0,0,0,0,0,0,0,0,0,0,192,0,0,0,0,0],
  [228,-76,-152,0,-76,-152,0,0,0,0,0,0,0,0,0,0,0,0,192,0,0,0],
  [-456,152,76,0,152,76,0,0,0,0,0,0,0,0,0,0,0,0,0,192,0,0],
  [-456,76,152,0,76,152,0,0,0,0,0,0,0,0,0,0,0,0,0,0,192,0]] : List (List ℤ))[i]?.getD [])[k]?.getD 0

def simplexWeight (k : ℕ) : ℤ :=
  ([18,288,864,1,3,114,114,114,114,114,114] : List ℤ)[k]?.getD 0

def maskHead (x : ℕ) := if x = 0 then 0 else x.log2 + 1

def rawThree (x : ℕ) := zDot 11 simplex simplexWeight (maskHead x) (maskHead (x ^^^ tag (maskHead x)))

def momentsThree (x : ℕ) : ℝ := (rawThree x : ℝ) / 18432

theorem simplex_pair (a b : ℕ) (ha : a ≤ 21) (hb : b ≤ 21) :
    momentsThree (tag a ||| tag b) =
    ∑ k : Fin 11, (simplexWeight k / (18432:ℝ)) * simplex a k * simplex b k := by
  have hh : ∀ i j : Fin 22, rawThree (tag i ||| tag j) = zDot 11 simplex simplexWeight i j := by
    decide +kernel
  unfold momentsThree
  rw [hh ⟨a,by omega⟩ ⟨b,by omega⟩]
  exact zDot_real _ _ _ _ _ _

theorem simplex_feasible : wireRows 3 2 momentsThree ∧ wirePSD 3 momentsThree := by
  have he : ∀ i j : Fin 3, ∀ g : Fin 6, integerEv rawThree (gateRow 3 i j g 0) = 0 := by
    decide +kernel
  have hp : ∀ k : Fin 11, 0 < simplexWeight k := by decide +kernel
  refine ⟨⟨?_,?_⟩, gram_positive _ (fun i k => (simplex i k : ℝ))
    (fun k : Fin 11 => (simplexWeight k:ℝ)/18432) ?_ simplex_pair⟩
  · unfold momentsThree
    rw [show rawThree 0 = 18432 by decide +kernel]
    norm_num
  · intro i j g t hi hj hg ht
    obtain rfl : t = 0 := by omega
    unfold momentsThree
    rw [scale_ev,he ⟨i,hi⟩ ⟨j,hj⟩ ⟨g,hg⟩]
    norm_num
  exact fun k => div_nonneg (by exact_mod_cast (hp k).le) (by norm_num)

theorem simplex_rank :
    (of (fun i j : Fin 22 => momentsThree (tag i ||| tag j))).rank = 11 := by
  let G : Matrix (Fin 22) (Fin 11) ℝ := of fun i k => simplex i k
  let L : Matrix (Fin 11) (Fin 22) ℝ := of fun i k => (simplexLeft i k:ℝ)/192
  let w (k : Fin 11) := (simplexWeight k:ℝ)/18432
  have hl : L * G = 1 := by
    have he : ∀ i j : Fin 11, ((List.range 22).map fun k => simplexLeft i k * simplex k j).sum =
        if i = j then 192 else 0 := by decide +kernel
    ext i j
    have h := he i j
    rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range,Finset.sum_range] at h
    have hh := congrArg (fun z : ℤ => (z:ℝ)) h
    simp only [Int.cast_sum,Int.cast_mul] at hh
    rw [Matrix.mul_apply,Matrix.one_apply]
    simp only [L,G,of_apply,div_mul_eq_mul_div]
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    rw [hh]
    split <;> norm_num
  have h : of (fun i j : Fin 22 => momentsThree (tag i ||| tag j)) = G * diagonal w * Gᵀ := by
    ext i j
    rw [of_apply,simplex_pair i j (by omega) (by omega),Matrix.mul_apply]
    apply sum_congr rfl
    intro k _
    rw [mul_diagonal,transpose_apply]
    unfold G w
    simp only [of_apply]
    ring
  rw [h]
  apply gram_rank _ _ L hl
  have hp : ∀ k : Fin 11, 0 < simplexWeight k := by decide +kernel
  exact fun k => (div_pos (by exact_mod_cast hp k) (by norm_num : (0:ℝ) < 18432)).ne'

def passesTwo (n : ℕ) := ∃ E, wireRows n 2 E ∧ wirePSD n E

theorem no_rank_only : passesTwo 3 ∧ ¬passesTwo 4 :=
  ⟨⟨_,simplex_feasible⟩,fun ⟨_,h,hp⟩ => refute_4 h hp⟩
