module
public import RhoFloor.Frontier.Track116Static
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section
noncomputable section
namespace RhoFloor.Track118
open Finset Track112 Track116
open scoped Classical

theorem discovery_pins {I V : Type} [Fintype V] [DecidableEq V] (root : V)
    (pins first : Finset I) (dst : I → V) (sub : first ⊆ pins)
    (unique : Set.InjOn dst first) (allNew : first.image dst = univ.erase root)
    (binary : #pins = 2*Fintype.card V) :
    #first + 1 = Fintype.card V ∧ #(pins \ first) = Fintype.card V+1 := by
  have := discovery root pins first dst sub unique allNew
  have := card_sdiff_add_card_eq_card sub
  omega

-- Index zero is exactly the direct outputs.
def descriptions (s d : ℕ) :=
  ∑ j ∈ range (s+1), 16^j * (2*j).choose (j-1) * (j+d+2)^(j+1)

theorem dfs_bound (s d a : ℕ) (names : s+d+2 ≤ 2^(a+1)) (short : a+1 ≤ 2*s) :
    descriptions s d ≤ 2^(s*a+10*s) := by
  have each (j) (hj : j ∈ range (s+1)) :
      16^j * (2*j).choose (j-1) * (j+d+2)^(j+1) ≤ 2^(6*s+(a+1)*(s+1)) := by
    have le := Nat.le_of_lt_succ (mem_range.mp hj)
    have x : (j+d+2)^(j+1) ≤ (2^(a+1))^(s+1) := by
      apply (Nat.pow_le_pow_left (show j+d+2 ≤ 2^(a+1) by omega) _).trans
      exact Nat.pow_le_pow_right (by positivity) (by omega)
    apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 16) le)
      ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 le)))) x).trans
    rw [show 16 = (2:ℕ)^4 by decide,← pow_mul,← pow_add,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold descriptions
  apply (sum_le_sum each).trans
  rw [sum_const,card_range,smul_eq_mul]
  apply (Nat.mul_le_mul_right _ (show s+1 ≤ 2^s from Nat.lt_two_pow_self)).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

def field (N s : ℕ) := Nat.clog 2 (s+N+2)
def bits (s a : ℕ) := (2*s+1)*a+4*s
def width (N s : ℕ) := Nat.clog 2 (2*bits s (field N s))

theorem static_width (N s : ℕ) (large : 16 ≤ N) (ns : N ≤ s) :
    let a := field N s
    let d := width N s
    a ≤ d ∧ d ≤ s ∧ 4*s*a ≤ 2^d ∧ s+d+2 ≤ 2^(a+1) := by
  intro a d
  have exp (j : ℕ) (h : 16 ≤ j) : 8*j^2 ≤ 2^j := by
    induction j,h using Nat.le_induction with
    | base => decide
    | succ j h ih => rw [pow_succ 2]; nlinarith
  have limit := exp s (by omega)
  have sa : a ≤ s := Nat.clog_le_of_le_pow (by nlinarith)
  have ds : d ≤ s := Nat.clog_le_of_le_pow (by
    change 2*bits s a ≤ _
    unfold bits
    nlinarith)
  have enc : s+N+2 ≤ 2^a := Nat.le_pow_clog (by decide) _
  have rows : 2*bits s a ≤ 2^d := Nat.le_pow_clog (by decide) _
  unfold bits at rows
  exact ⟨Nat.clog_le_of_le_pow (by nlinarith),ds,by nlinarith,by rw [pow_succ]; omega⟩

-- R is an arbitrary precision parameter for the quarter-table estimate.
theorem quarter_image (R N s : ℕ) (large : 2^(10*R+16) ≤ N) (ns : N ≤ s) :
    let d := width N s
    let b := s*field N s+10*s
    descriptions s d ≤ 2^b ∧ b ≤ s*d+10*s ∧
      4*R*b ≤ (R+1)*2^d ∧ b < 2^d := by
  intro d b
  have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show 16 ≤ 10*R+16 by omega)
  have big : 16 ≤ N := by omega
  obtain ⟨ad,ds,rows,names⟩ := static_width N s big ns
  have hi : 10*R+16 ≤ field N s := (Nat.le_log_of_pow_le (by decide)
    (le_trans large (by omega : N ≤ s+N+2))).trans (Nat.log_le_clog _ _)
  have e := Nat.mul_le_mul_left s hi
  unfold b d
  refine ⟨dfs_bound _ _ _ names (by omega),by gcongr,?_,?_⟩
  · nlinarith [Nat.mul_le_mul_left R rows]
  nlinarith

def powerPrice (N : ℕ) := Nat.find (show ∃ s : ℕ, N^11 ≤ s^10 from
  ⟨N^11,Nat.le_self_pow (by decide) _⟩)

theorem power_rounding (N : ℕ) :
    N ≤ powerPrice N ∧ N^11 ≤ powerPrice N ^ 10 ∧ ∀ t < powerPrice N, t^10 < N^11 := by
  unfold powerPrice
  have ex : ∃ s : ℕ, N^11 ≤ s^10 := ⟨N^11,Nat.le_self_pow (by decide) _⟩
  refine ⟨?_,Nat.find_spec ex,fun t ht => lt_of_not_ge (Nat.find_min ex ht)⟩
  by_cases z : N = 0
  · simp [z]
  exact (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp
    ((Nat.pow_le_pow_right (by omega) (by decide : 10 ≤ 11)).trans (Nat.find_spec ex))

def BothPrices (N s : ℕ) := s = 5*N ∨ s = powerPrice N

theorem static_kill (N s : ℕ) (large : 2^16 ≤ N) (price : BothPrices N s)
    (image bare : Finset (Row (2^width N s))) (included : bare ⊆ image)
    (encoded : #image ≤ descriptions s (width N s)) :
    ∃ x, x ∉ image ∧ x ∉ bare := by
  have ns : N ≤ s := by
    rcases price with rfl|rfl
    · omega
    exact (power_rounding N).1
  obtain ⟨bound,_,_,gap⟩ := quarter_image 0 N s large ns
  have lt := encoded.trans_lt (bound.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) gap))
  by_contra! all
  have cover : (univ : Finset (Row (2^width N s))) ⊆ image := fun x _ =>
    Classical.byContradiction fun h => h (included (all x h))
  have c := card_le_card cover
  simp only [card_univ,Row,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at c
  exact lt.not_ge c

theorem coordinate_obstruction {M : ℕ} (image : Finset (Row M)) (b : ℕ)
    (bound : #image ≤ 2^b) (ask : Row M → Row (b+1)) :
    ∃ y, ∀ x ∈ image, ask x ≠ y := by
  by_contra! h
  have onto : (univ : Finset (Row (b+1))) ⊆ image.image ask := by
    intro y _
    obtain ⟨x,hx,e⟩ := h y
    exact mem_image.mpr ⟨x,hx,e⟩
  have c := (card_le_card onto).trans (card_image_le.trans bound)
  simp only [card_univ,Row,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at c
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self b)).not_ge c

end RhoFloor.Track118
