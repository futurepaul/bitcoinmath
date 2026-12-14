module

public import RhoFloor.Frontier.Track68Resolvent

/-! Two unconditional determinant bounds via a common bidiagonal core. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track68
open Matrix

variable {n m : ℕ}

def readBit (x : Input n) (i : ℕ) : Bit := if h : i < n then x ⟨i,h⟩ else 0

def pref (f : Input n → Bit) (x y : Input n) (k : ℕ) :=
  (f x + f y) * ∏ j ∈ Finset.range k, (1 + readBit x j + readBit y j)

def cheat (f : Input n → Bit) : Kernel n := fun k x y => pref f x y k.val

theorem cheat_member (f : Input n → Bit) : cheat f ∈ MKW f := by
  intro x y
  by_cases e : x = y
  · subst y
    simp [CharTwo.add_self_eq_zero]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp e
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun i => x i ≠ y i) Fin.val ⟨k, by simp [hk]⟩
  have hne := (Finset.mem_filter.mp hi).2
  have hone : ∏ j ∈ Finset.range i.val, (1 + readBit x j + readBit y j) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hlt := hj'.trans i.isLt
    have eq : x ⟨j,hlt⟩ = y ⟨j,hlt⟩ :=
      by_contra fun he => hj'.not_ge (hmin ⟨j,hlt⟩ (by simp [he]))
    simp [readBit, hlt, eq, add_assoc, CharTwo.add_self_eq_zero]
  rw [Finset.sum_eq_single i]
  · simp [cheat, pref, hone, bit_diff hne]
  · intro j _ hji
    by_cases he : x j = y j
    · simp [he, CharTwo.add_self_eq_zero]
    have hlt : i.val < j.val := lt_of_le_of_ne (hmin j (by simp [he]))
      (fun h => hji (Fin.ext h.symm))
    have hzero : ∏ l ∈ Finset.range j.val, (1 + readBit x l + readBit y l) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_range.mpr hlt)
      simp [readBit, add_assoc, bit_diff hne, CharTwo.add_self_eq_zero]
    simp [cheat, pref, hzero]
  · simp

namespace Chain

def level (i : Fin m) := m - 1 - i.val
def entry (k : Fin m) (i : Fin m) : Bit := if i = k then 1 else 0
def top (m : ℕ) (a : Bit) (i : Fin m) := if level i = 0 then a else 0
def core (m : ℕ) (w : ℕ → Bit) : Matrix (Fin m) (Fin m) Bit :=
  of fun i j => if j.val + 1 = i.val then w (level i) else 0

theorem strict (w : ℕ → Bit) : Strict (core m w) := by
  intro i j h
  simp [core, show j.val + 1 ≠ i.val by omega]

theorem solve (w H : ℕ → Bit) (step : ∀ d, H (d+1) = H d * w d) :
    (fun i : Fin m => H (level i)) ᵥ* (1 - core m w) = top m (H 0) := by
  funext j
  rw [vecMul_sub, vecMul_one, Pi.sub_apply]
  change H (level j) - ∑ i : Fin m, H (level i) * core m w i j = _
  by_cases hj : j.val + 1 < m
  · let i : Fin m := ⟨j.val + 1, hj⟩
    have hl : level j = level i + 1 := by unfold level; dsimp [i]; omega
    rw [Finset.sum_eq_single i]
    · simp [top, hl, step, core, i]
    · intro l _ hli
      simp [core, show j.val + 1 ≠ l.val from fun h => hli (Fin.ext h.symm)]
    · simp
  · have hl : level j = 0 := by unfold level; omega
    rw [Finset.sum_eq_zero]
    · simp [hl, top]
    · intro i _
      simp [core, show j.val + 1 ≠ i.val by omega]

theorem readout (w H : ℕ → Bit) (step : ∀ d, H (d+1) = H d * w d) (k : Fin m) (b : Bit) :
    (border 0 (top m (H 0)) (fun i => b * entry k i) (1 - core m w)).det =
      H (level k) * b := by
  rw [schur_backward _ _ _ _ (strict w).det (solve w H step)]
  simp [dotProduct, entry]

theorem level_rev (i : Fin m) : level i.rev = i.val := by
  simp [level, Fin.val_rev]
  omega

end Chain

open Chain

def eqBit (x y : Input n) (j : ℕ) := 1 + readBit x j + readBit y j

theorem pref_step (f : Input n → Bit) (x y : Input n) (d : ℕ) :
    pref f x y (d+1) = pref f x y d * eqBit x y d := by
  simp [pref, Finset.prod_range_succ, mul_assoc, eqBit]

def general (f : Input n → Bit) (k : Fin n) (x y : Input n) :=
  border 0 (top n (f x + f y)) (entry k.rev) (1 - core n (eqBit x y))

theorem general_det (f : Input n → Bit) (k : Fin n) (x y : Input n) :
    (general f k x y).det = cheat f k x y := by
  simpa [general, cheat, level_rev, show pref f x y 0 = f x + f y by simp [pref]]
    using readout _ _ (pref_step f x y) k.rev 1

theorem general_sep (f : Input n → Bit) (k : Fin n) (x y : Input n) :
    general f k x y = general f k x 0 + (general f k 0 y - general f k 0 0) := by
  ext (i | i) (j | j) <;> simp [general, border, top, core, eqBit] <;>
    split_ifs <;> ring

/-- A shared diagonal scaling of both the shift and the input selectors. -/
def selector (k : Fin n) : Fin (2*n-1) :=
  (⟨2*k.val, by omega⟩ : Fin (2*n-1)).rev

def diagPort (i : Fin (2*n-1)) : Port n (2*n-1) Bit :=
  ⟨0, fun k => entry (selector k) i, fun j => if j.val + 1 = i.val then 1 else 0⟩

def chainNet (n : ℕ) : Net n (2*n-1) Bit :=
  ⟨diagPort, diagPort, ⟨0, 0, top _ 1⟩⟩

theorem chain_legal : (chainNet n).Legal := by
  intro i j hij
  simp [chainNet, diagPort, show j.val + 1 ≠ i.val by omega]

def scaleA (f : Input n → Bit) (x : Input n) (d : ℕ) :=
  if d = 0 then f x else if d % 2 = 0 then 1 else 1 + readBit x (d / 2)
def scaleB (f : Input n → Bit) (y : Input n) (d : ℕ) :=
  if d = 0 then f y else if d % 2 = 0 then 0 else readBit y (d / 2)
def weight (f : Input n → Bit) (x y : Input n) (d : ℕ) :=
  scaleA f x d + scaleB f y d
def state (f : Input n → Bit) (x y : Input n) : ℕ → Bit
  | 0 => 1
  | d+1 => pref f x y ((d+1)/2)

theorem state_step (f : Input n → Bit) (x y : Input n) (d : ℕ) :
    state f x y (d+1) = state f x y d * weight f x y d := by
  cases d with
  | zero => simp [state, weight, scaleA, scaleB, pref]
  | succ j =>
    by_cases he : (j+1) % 2 = 0
    · simp [state, weight, scaleA, scaleB, he, show (j+1+1)/2 = (j+1)/2 by omega]
    · simp [state, weight, scaleA, scaleB, he, show (j+1+1)/2 = (j+1)/2 + 1 by omega,
        pref_step, eqBit]

theorem diagonal_det (f : Input n → Bit) (k : Fin n) (x y : Input n) :
    ((chainNet n).mat (scaleA f x ∘ level) (scaleB f y ∘ level) k).det = cheat f k x y := by
  let w := weight f x y
  let s := selector k
  have hc : (chainNet n).K (scaleA f x ∘ level) (scaleB f y ∘ level) = core _ w := by
    ext i j
    simp [Net.K, chainNet, diagPort, core, w, weight]
    split_ifs <;> simp
  have hv : (chainNet n).v (scaleA f x ∘ level) (scaleB f y ∘ level) k =
      (fun i => w (level s) * entry s i) := by
    funext i
    by_cases h : i = s
    · subst i
      simp [Net.v, chainNet, diagPort, w, weight, s, entry]
    · simp [Net.v, chainNet, diagPort, entry, show i ≠ selector k from h, h]
  rw [Net.mat, hc, hv]
  refine (readout w _ (state_step f x y) s (w (level s))).trans ?_
  change state f x y (level s) * weight f x y (level s) = _
  rw [← state_step, state, show level s = 2*k.val from level_rev _]
  rw [show (2 * k.val + 1) / 2 = k.val by omega]
  rfl

theorem wall (f : Input n → Bit) (hn : 0 < n) :
    cheat f ∈ MKW f ∧ (chainNet n).Legal ∧
    Fintype.card (Unit ⊕ Fin (2*n-1)) = 2*n ∧ Fintype.card (Unit ⊕ Fin n) = n+1 ∧
    ∀ k x y, ((chainNet n).mat (scaleA f x ∘ level) (scaleB f y ∘ level) k).det =
      cheat f k x y ∧ (general f k x y).det = cheat f k x y := by
  exact ⟨cheat_member f, chain_legal, by simp; omega, Net.size,
    fun k x y => ⟨diagonal_det f k x y, general_det f k x y⟩⟩

end RhoFloor.Track68
