module

public import RhoFloor.Frontier.Track88Transfer

@[expose] public section
noncomputable section
namespace RhoFloor.Track95
open RhoFloor.Track74 RhoFloor.Track88
open Finset hiding val
open scoped BigOperators

variable {n : ℕ}

/-- Heap indices start at 2. If n is odd, the last input travels unchanged. -/
def rawBit (x : Cube n) (i : ℕ) :=
  if h : 2 ≤ i ∧ i ≤ n+1 then x ⟨i-2,by omega⟩ else 0

def node (x : Cube n) (i : ℕ) := if i ≤ 2*(n/2)+1 then rawBit x i else 0

def unheap (y : Cube n) : Cube n := fun i =>
  y i + node y (2*(i.val+2))*node y (2*(i.val+2)+1)

theorem raw_index (x : Cube n) (i : Fin n) : rawBit x (i.val+2) = x i := by
  simp [rawBit,i.isLt]

theorem heap_equation (y : Cube n) (i : ℕ) (hi : 2 ≤ i) :
    rawBit (unheap y) i = rawBit y i + node y (2*i)*node y (2*i+1) := by
  by_cases h : i ≤ n+1
  · simp [rawBit,hi,h,unheap,Nat.sub_add_cancel hi]
  simp [rawBit,h,node,show ¬2*i ≤ 2*(n/2)+1 by omega]

theorem heap_injective : Function.Injective (unheap (n := n)) := by
  intro x y h
  by_contra he
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  let s := (univ : Finset (Fin n)).filter fun j => x j ≠ y j
  obtain ⟨j,hj,hmax⟩ := exists_max_image s Fin.val ⟨i,by simp [s,hi]⟩
  have eq (k : ℕ) (hk : j.val+2 < k) : node x k = node y k := by
    unfold node rawBit
    split
    · split
      next h' =>
        by_contra hn
        have := hmax ⟨k-2,by omega⟩ (mem_filter.mpr ⟨mem_univ _,hn⟩)
        simp only at this; omega
      rfl
    rfl
  have e := congrFun h j
  rw [unheap,unheap,eq _ (by omega),eq (2*(j.val+2)+1) (by omega)] at e
  exact (mem_filter.mp hj).2 (add_right_cancel e)

def heap (n : ℕ) := (Equiv.ofBijective unheap
  (heap_injective (n := n)).bijective_of_finite).symm

theorem heap_inverse (y : Cube n) : heap n (unheap y) = y := (heap n).apply_symm_apply y

def rootBit (x : Cube n) := node (heap n x) 2 * node (heap n x) 3

theorem heap_quarter (hn : 2 ≤ n) :
    (𝔼 x : Cube n, val (rootBit x)) = 1/4 := by
  obtain _|_|n := n
  · omega
  · omega
  rw [← Fintype.expect_equiv (heap (n+2)).symm
    (fun y => val (node y 2 * node y 3)) (fun x => val (rootBit x))
    (fun y => by simp [rootBit])]
  have h (a b : F) (z : Cube n) :
      val (node (push a (push b z)) 2 * node (push a (push b z)) 3) = val (a*b) := by
    have h2 : 2 ≤ 2*((n+2)/2)+1 := by omega
    have h3 : 3 ≤ 2*((n+2)/2)+1 := by omega
    rw [node,node,ite_eq_left h2,ite_eq_left h3]
    change val (rawBit _ ((0 : Fin (n+2)).val+2)*rawBit _ ((1 : Fin (n+2)).val+2)) = _
    rw [raw_index _ (0 : Fin (n+2)),raw_index _ (1 : Fin (n+2))]
    simp [push]
  rw [expect_eq_sum_div_card,cube_sum,cube_sum,cube_sum]
  simp only [h,sum_const,card_univ,cube_size,nsmul_eq_mul]
  simp only [val]
  norm_num [pow_add]; field_simp

def below (i j : ℕ) := ∃ d : ℕ, j/2^d = i

theorem self_below (i : ℕ) : below i i := ⟨0,by simp⟩

theorem below_trans {i j k : ℕ} (h : below i j) (g : below j k) : below i k := by
  obtain ⟨d,rfl⟩ := h
  obtain ⟨e,rfl⟩ := g
  exact ⟨e+d,by rw [pow_add,Nat.div_div_eq_div_mul]⟩

theorem below_le {i j : ℕ} (h : below i j) : i ≤ j := by
  obtain ⟨d,rfl⟩ := h
  exact Nat.div_le_self ..

theorem below_child (i j : ℕ) (h : below i j) (ne : j ≠ i) :
    below (2*i) j ∨ below (2*i+1) j := by
  obtain ⟨_|d,hd⟩ := h
  · simp [ne] at hd
  rw [pow_succ,← Nat.div_div_eq_div_mul] at hd
  by_cases e : j/2^d = 2*i
  · exact .inl ⟨d,e⟩
  exact .inr ⟨d,by omega⟩

theorem left_below (i : ℕ) : below i (2*i) := ⟨1,by simp⟩
theorem right_below (i : ℕ) : below i (2*i+1) := ⟨1,by norm_num; omega⟩

theorem disjoint_child {i j : ℕ} (hi : 0 < i) (h : below (2*i) j)
    (g : below (2*i+1) j) : False := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨e,he⟩ := g
  rcases lt_trichotomy d e with h|h|h
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h.le
    rw [hk,pow_add,← Nat.div_div_eq_div_mul,hd] at he
    have := Nat.div_le_self (2*i) (2^k); omega
  · subst e; omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
  rw [hk,show e+1+k = e+(1+k) by omega,pow_add,← Nat.div_div_eq_div_mul,he,
    pow_add,← Nat.div_div_eq_div_mul] at hd
  have := Nat.div_le_self ((2*i+1)/2) (2^k)
  norm_num at hd; omega

theorem below_root {j : ℕ} (hj : 0 < j) : below 1 j := by
  refine ⟨Nat.log 2 j,?_⟩
  have lo := Nat.pow_log_le_self 2 hj.ne'
  have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) j
  rw [pow_succ] at hi
  exact Nat.div_eq_of_lt_le (by simpa using lo) (by simpa [mul_comm] using hi)

end RhoFloor.Track95
