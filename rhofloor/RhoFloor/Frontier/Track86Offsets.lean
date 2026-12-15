module

public import RhoFloor.Frontier.Track81Decode
public import RhoFloor.Frontier.Track86Gates

@[expose] public section
namespace RhoFloor.Track86
open Matrix Finset Track73
open scoped Matrix
noncomputable section

open Track73.Atlas Track81

def zeroCore := core.filter fun r => r.tier == 0

def seven : List ℕ := [0x0693,0x0697,0x069f,0x1698,0x169a,0x169e,0x1be4]

def PairOffset (t : ℕ) :=
  ∃ i j : Fin 4, i ≠ j ∧ ∃ q : Poly (Fin 4), ∀ x : Four,
    1 + sign (x i)*sign (x j) ≤ sign (table t x) * evalQ q x

/-- Append these points to the origin to obtain separating measures. -/
def extra : ℕ → List ℕ
  | 0x1681 => [0,1,2,4,7,8,8,9,10,12,15]
  | 0x1683 => [3,4,7,8,8,9,10,12,12,13,14]
  | 0x1687 => [3,4,7,8,8,9,10,12,12,13,14]
  | 0x1697 => [3,5,6,7,7,8,8,9,10,12,15]
  | 0x1699 => [1,2,3,8,9,10,11]
  | 0x169b => [2,5,7,8,8,9,10,10,11,12,14]
  | 0x18e7 => [3,4,7,8,11,12,15]
  | 0x19e1 => [3,4,4,5,6,9,10,11,11,12,15]
  | 0x19e3 => [3,4,4,5,6,9,10,11,11,12,15]
  | 0x19e6 => [1,2,3,8,9,10,11]
  | 0x1ee1 => [2,4,6,8,10,12,14]
  | _ => []

def separates (t : ℕ) :=
  (extra t).all (fun x => x < 16) &&
  quadratic.all fun c => moment (0::extra t) (t ^^^ c) == 0

private theorem zero_sum (t : ℕ) (h : separates t = true) (q : Poly (Fin 4)) :
    ((0::extra t).map fun n => sign (table t (input n)) * evalQ q (input n)).sum = 0 := by
  simp only [separates,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have e (n : ℕ) (hn : n ∈ 0::extra t) : encode (input n) = n := by
    have he : points.all (fun m => encode (input m) == m) = true := by decide +kernel
    apply eq_of_beq (List.all_eq_true.mp he n (List.mem_range.mpr _))
    rcases List.mem_cons.mp hn with rfl|k
    · decide
    exact h.1 n k
  induction q with
  | nil => simp [evalQ,value]
  | cons a q ih =>
    let p := t ^^^ pairCol a.2.1 a.2.2
    have step (n : ℕ) (hn : n ∈ 0::extra t) :
        sign (table t (input n)) * evalQ (a::q) (input n) =
        (signed p n 1 : ℤ) * (a.1:ℚ) + sign (table t (input n)) * evalQ q (input n) := by
      have he (i : Slot) : sign (bit (input n) i) = liftSign (input n) i := by cases i <;> rfl
      have hx := (pair_column a.2.1 a.2.2).2 (input n)
      rw [table,e n hn] at hx
      simp only [evalQ,value,List.map_cons,List.sum_cons,signed_cast,p,Nat.testBit_xor,hx,
        signed_xor,he,table,e n hn,Int.cast_one]
      ring
    rw [List.map_congr_left step,List.sum_map_add,ih,add_zero,List.sum_map_mul_right]
    have eq := Int.cast_list_sum (R := ℚ) ((0::extra t).map fun n => signed p n 1)
    simp only [List.map_map,Function.comp_def] at eq
    rw [← eq]
    rw [show ((0::extra t).map fun n => signed p n 1).sum = 0 from h.2 _
      (pair_column a.2.1 a.2.2).1,Int.cast_zero,zero_mul]

theorem no_offset (t : ℕ) (h : separates t = true) : ¬ PairOffset t := by
  rintro ⟨i,j,_,q,hq⟩
  have h0 := hq (input 0)
  have hi (k : Fin 4) : sign (input 0 k) = 1 := by simp [input,sign]
  rw [hi,hi] at h0
  have ht : 0 ≤ ((extra t).map fun n => sign (table t (input n))*evalQ q (input n)).sum := by
    apply List.sum_nonneg
    intro a ha
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp ha
    apply le_trans _ (hq _)
    cases input n i <;> cases input n j <;> norm_num [sign]
  have hz := zero_sum t h q
  rw [List.map_cons,List.sum_cons] at hz
  linarith only [h0,ht,hz]

theorem exact_seven :
    (zeroCore.filter (fun r => seven.contains r.t)).map Record.t = seven ∧
    ∀ r ∈ zeroCore, PairOffset r.t ↔ r.t ∈ seven := by
  have test : zeroCore.all (fun r => if seven.contains r.t then
      decide (r.den = 1 ∧ (r.a = [(0x0ff0,-1)] ∨ r.a = [(0x3c3c,-1)]))
      else separates r.t) = true := by decide +kernel
  refine ⟨by decide +kernel,fun r hr => ?_⟩
  have hx := List.all_eq_true.mp test r hr
  by_cases h : r.t ∈ seven
  · simp [h] at hx
    have hp := List.all_eq_true.mp certificates.2.2.2 r (List.mem_filter.mp hr).1
    obtain ⟨hm,_,_⟩ := decode_offset r hp
    refine iff_of_true ?_ h
    obtain ⟨hd,ha|ha⟩ := hx
    · refine ⟨2,3,by decide,decode r.den r.q,fun x => ?_⟩
      specialize hm x
      rw [ha,hd] at hm
      change 1 ≤ sign (table r.t x) * evalQ (decode 1 r.q) x +
        (((-1:ℤ):ℚ) / (↑(1:ℕ):ℚ) * sign (x 2) * sign (x 3) + 0) at hm
      rw [hd]; push_cast at hm; linarith only [hm]
    refine ⟨1,2,by decide,decode r.den r.q,fun x => ?_⟩
    specialize hm x
    rw [ha,hd] at hm
    change 1 ≤ sign (table r.t x) * evalQ (decode 1 r.q) x +
      (((-1:ℤ):ℚ) / (↑(1:ℕ):ℚ) * sign (x 1) * sign (x 2) + 0) at hm
    rw [hd]; push_cast at hm; linarith only [hm]
  exact iff_of_false (no_offset _ (by simpa [h] using hx)) h
