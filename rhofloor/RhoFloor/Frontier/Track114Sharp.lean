module
public import RhoFloor.Frontier.Track114Potential

@[expose] public section
namespace RhoFloor.Track114
open Finset Module Track105
open scoped Classical
noncomputable section

/-- i late checkpoints, j inactive among those i. -/
def typeSum (q : ℕ) (bill : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (q+1), ∑ j ∈ range (i+1), (q.choose i:ℝ)*i.choose j*bill (q+i) j

theorem tilt_sum (q : ℕ) (t : ℝ) (root : forkMean t = 1) :
    typeSum q (fun f u => (B t/2)^f * Z t^u) = 1 := by
  let b := B t/2
  let z := Z t
  have eq : b^2*(z+1)+b = 1 := by unfold b z; unfold forkMean at root; linarith
  calc
    _ = (b^2*(z+1)+b)^q := by
      unfold typeSum
      rw [add_pow]
      refine sum_congr rfl fun i hi => ?_
      rw [mul_pow,add_pow,mul_sum,sum_mul,sum_mul]
      apply sum_congr rfl
      intro j _
      have h : i ≤ q := Nat.le_of_lt_succ (mem_range.mp hi)
      dsimp only
      rw [one_pow,← pow_mul,show q+i = 2*i+(q-i) by omega,pow_add]
      unfold b z
      ring
    _ = 1 := by rw [eq,one_pow]

def massAt (q i j : ℕ) (t : ℝ) :=
  (q.choose i:ℝ)*i.choose j*((B t/2)^(q+i)*Z t^j)

theorem heavy_type (q : ℕ) (t : ℝ) (root : forkMean t = 1) :
    ∃ i ≤ q, ∃ j ≤ i, 1 ≤ ((q:ℝ)+1)^2*massAt q i j t := by
  by_contra! bad
  have h : (∑ i ∈ range (q+1), ∑ j ∈ range (i+1), ((q:ℝ)+1)^2*massAt q i j t) <
      ∑ _i ∈ range (q+1), ((q:ℝ)+1) := by
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega))
    intro i hi
    have le := Nat.le_of_lt_succ (mem_range.mp hi)
    calc
      _ < ∑ _j ∈ range (i+1), (1:ℝ) := by
        apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega))
        exact fun j hj => bad i le j (Nat.le_of_lt_succ (mem_range.mp hj))
      _ ≤ _ := by simpa using (show (i:ℝ) ≤ q by exact_mod_cast le)
  simp only [← mul_sum] at h
  have eq : (∑ i ∈ range (q+1), ∑ j ∈ range (i+1), massAt q i j t) = 1 := tilt_sum q t root
  rw [eq,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at h
  nlinarith

theorem padded_balance (q i j : ℕ) :
    ∃ s : ℕ, 3*q ≤ s ∧
      high s (↑(q+i:ℕ)) j - 1 ≤ low s (↑(q+i:ℕ)) j ∧ low s (↑(q+i:ℕ)) j ≤ high s (↑(q+i:ℕ)) j := by
  let v := ((2+nu)*(q+i:ℝ)+(eps+delta)*j)/eps
  have he := Nat.le_ceil v
  have hv : 0 ≤ v := by unfold v nu eps delta; positivity
  have hl := Nat.ceil_lt_add_one hv
  have e : v*eps = (2+nu)*(q+i:ℝ)+(eps+delta)*j := div_mul_cancel₀ _ (by norm_num [eps])
  unfold eps nu delta at e
  have nn := Nat.cast_nonneg (α := ℝ) i
  have np := Nat.cast_nonneg (α := ℝ) q
  have nm := Nat.cast_nonneg (α := ℝ) j
  refine ⟨⌈v⌉₊,?_,?_,?_⟩
  · exact_mod_cast (show 3*(q:ℝ) ≤ (⌈v⌉₊:ℝ) by linarith)
  all_goals rw [Nat.cast_add]; unfold low high delta rawBill eps nu; linarith

/-- Choose padding after a heavy tilted type is selected. This avoids a
Stirling estimate and gives an explicit polynomial loss. -/
theorem sharp_sequence (t : ℝ) (root : forkMean t = 1) (ht : 0 ≤ t) (_ht' : t ≤ 1) (q : ℕ) :
    ∃ s : ℕ, 3*q ≤ s ∧ (2:ℝ)^(gamma t*s) ≤ 2*((q:ℝ)+1)^2*typeSum q (billAt s) := by
  obtain ⟨i,hi,j,hj,mass⟩ := heavy_type q t root
  obtain ⟨s,hs,h,k⟩ := padded_balance q i j
  refine ⟨s,hs,?_⟩
  have bound : (2:ℝ)^(gamma t*s)*massAt q i j t ≤
      2*((q.choose i:ℝ)*i.choose j*billAt s (q+i) j) := by
    have a : (2:ℝ)^((1-t)*high s (↑(q+i:ℕ)) j+t*low s (↑(q+i:ℕ)) j) ≤
        2*billAt s (q+i) j := by
      unfold billAt
      rw [min_eq_right k,show 2*(2:ℝ)^low s (↑(q+i:ℕ)) j = 2^(1+low s (↑(q+i:ℕ)) j) by
        rw [Real.rpow_add (by norm_num),Real.rpow_one]]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith [mul_le_mul_of_nonneg_left k ht]
    rw [change_law] at a
    unfold massAt
    convert mul_le_mul_of_nonneg_left a (show 0 ≤ (q.choose i:ℝ)*i.choose j by positivity)
      using 1 <;> ring
  have term : (q.choose i:ℝ)*i.choose j*billAt s (q+i) j ≤ typeSum q (billAt s) := by
    unfold typeSum
    apply le_trans _ (single_le_sum (fun a _ => by unfold billAt; positivity)
      (mem_range.mpr (Nat.lt_succ_of_le hi)))
    apply single_le_sum (fun j _ => by unfold billAt; positivity) (mem_range.mpr (Nat.lt_succ_of_le hj))
  calc
    _ ≤ (2:ℝ)^(gamma t*s)*(((q:ℝ)+1)^2*massAt q i j t) :=
      le_mul_of_one_le_right (by positivity) mass
    _ = ((q:ℝ)+1)^2*(2^(gamma t*s)*massAt q i j t) := by ring
    _ ≤ ((q:ℝ)+1)^2*(2*typeSum q (billAt s)) :=
      mul_le_mul_of_nonneg_left (bound.trans (by gcongr)) (by positivity)
    _ = _ := by ring

end
end RhoFloor.Track114
