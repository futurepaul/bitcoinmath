module
public import RhoFloor.Frontier.Track116Diagonal

@[expose] public section
noncomputable section
namespace RhoFloor.Track116
open Finset Track112
open scoped Classical

variable {n k : ℕ}
abbrev Slice (n k : ℕ) := Row k × Row (n+2)

-- k here counts the common columns. Two further columns are also fixed.
def HitsAll (S : Finset (Slice n k)) :=
  ∀ p i j, i ≠ j → ∀ a b : Bool, ∃ r, (p,r) ∈ S ∧ r i = a ∧ r j = b

theorem coordinate_hitting (S : Finset (Slice n k)) (hit : HitsAll S) :
    2^k * Nat.clog 2 (n+2) ≤ #S := by
  let part := fun p => S.filter fun z => z.1 = p
  have enough (p : Row k) : Nat.clog 2 (n+2) ≤ #(part p) := by
    let col := fun i (z : part p) => z.val.2 i
    have inj : Function.Injective col := by
      intro i j e
      by_contra ne
      obtain ⟨r,m,a,b⟩ := hit p i j ne true false
      have eq : r i = r j := congrFun e ⟨(p,r),mem_filter.mpr ⟨m,rfl⟩⟩
      simp [a,b] at eq
    exact Nat.clog_le_of_le_pow (by simpa using Fintype.card_le_of_injective col inj)
  have h := sum_le_sum (s := univ) (fun p _ => enough p)
  have total : (∑ p, #(part p)) = #S := by
    simpa [part] using sum_card_fiberwise_eq_card_filter S univ Prod.fst
  simpa [total,Row] using h

theorem fresh_coordinate (S : Finset (Slice n k)) (threshold : #S < 2^k*Nat.clog 2 (n+2))
    (old : Slice n k → Bool) (target : Row (n+2) → Bool) :
    ∃ p i j, i ≠ j ∧ ∃ a b : Bool, ∃ table : Slice n k → Bool,
      (∀ z ∈ S, table z = old z) ∧ ∀ r, r i = a → r j = b → table (p,r) = target r := by
  have miss : ¬HitsAll S := fun h => threshold.not_ge (coordinate_hitting S h)
  unfold HitsAll at miss
  push Not at miss
  obtain ⟨p,i,j,ne,a,b,m⟩ := miss
  refine ⟨p,i,j,ne,a,b,fun z => if z.1 = p ∧ z.2 i = a ∧ z.2 j = b then target z.2 else old z,
    ?_,fun r h e => by simp [h,e]⟩
  rintro ⟨q,r⟩ h
  apply ite_eq_right
  rintro ⟨e,u,v⟩
  change q = p at e
  subst q
  exact m r h u v

theorem commitment_margin (C P T B k n : ℕ)
    (compute : 4*C ≤ B) (prefixHits : 4*P ≤ B) (storage : 4*T ≤ B)
    (room : B ≤ 2^k*Nat.clog 2 (n+2)) (pos : 0 < B) :
    C+P+T < 2^k*Nat.clog 2 (n+2) := by omega

theorem erased_sum (time : ℕ → ℕ) (n j c : ℕ) (bound : ∀ i ≤ n, time i * j ≤ c*2^i) :
    (∑ i ∈ range (n+1), time i)*j ≤ c*(2^(n+1)-1) := by
  rw [sum_mul]
  have h := sum_le_sum (s := range (n+1)) fun i hi => bound i (by simpa using hi)
  rw [← mul_sum] at h
  have geom (m : ℕ) : (∑ i ∈ range m, 2^i)+1 = 2^m := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,pow_succ]; omega
  exact h.trans (Nat.mul_le_mul_left _ (by have := geom (n+1); omega))

def storagePrice (c n : ℝ) := ⌈(2+c)*n - Real.logb 2 n - Real.logb 2 (Real.logb 2 n)
    + 2*Real.logb 2 (Real.logb 2 (Real.logb 2 n))⌉₊

theorem price_one (n : ℕ) (u v w : ℝ) (u₀ : u = Real.logb 2 n) (v₀ : v = Real.logb 2 u)
    (w₀ : w = Real.logb 2 v) (save : 2*w+1 ≤ u+v)
    (gap : u+v-2*w < (penalty (Nat.clog 2 n) (Nat.clog 2 (Nat.clog 2 n+2)) : ℝ))
    (pos : 0 < n) :
    storagePrice 1 n < 3*n ∧ 3*n < storagePrice 1 n +
      penalty (Nat.clog 2 n) (Nat.clog 2 (Nat.clog 2 n+2)) := by
  unfold storagePrice
  rw [← u₀,← v₀,← w₀]
  constructor
  · apply lt_of_le_of_lt (b := 3*n-1) _ (by omega)
    apply Nat.ceil_le.mpr
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
  have h := Nat.le_ceil ((2+(1:ℝ))*n-u-v+2*w)
  apply Nat.cast_lt (α := ℝ) |>.mp
  push_cast
  linarith

theorem tower_columns (u : ℕ) :
    Nat.clog 2 (2^(2^u)+2) = 2^u+1 := by
  have pos : 0 < 2^u := by positivity
  have big : 2 ≤ 2^(2^u) := Nat.one_lt_two_pow (by omega)
  apply le_antisymm
  · apply Nat.clog_le_of_le_pow; rw [pow_succ]; omega
  by_contra! bad
  have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp
    (show Nat.clog 2 (2^(2^u)+2) ≤ 2^u by omega)
  omega

-- Cancel the leading exponential before taking the ratio. For dyadic u
-- the two-log correction is integral.
def normalized (u : ℕ) : ℚ :=
  (u:ℚ)^2 * (Nat.clog 2 (2^(2^u)+2) : ℚ) / (4*2^u)

theorem tower_ratio (u : ℕ) :
    normalized u = (u:ℚ)^2/4*(1+((2:ℚ)^u)⁻¹) := by
  unfold normalized
  rw [tower_columns]
  push_cast
  field_simp

theorem tower_eight : normalized 8 = 257/16 ∧ 16 < normalized 8 := by
  rw [tower_ratio]; norm_num

theorem clock_room (C u : ℕ) (high : 4*C < u) :
    (C:ℚ)*u < normalized u := by
  rw [tower_ratio]
  have h : 4*(C:ℚ) < u := by exact_mod_cast high
  nlinarith [mul_lt_mul_of_pos_right h (by linarith : (0:ℚ) < u),
    show 0 ≤ (u:ℚ)^2*((2:ℚ)^u)⁻¹ by positivity]

end RhoFloor.Track116
