module

public import RhoFloor.Frontier.Track89Matched
public import RhoFloor.Frontier.Track89Gram
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section
namespace RhoFloor.Track89
open Matrix Finset
noncomputable section

def targetSign (i k : ℕ) : ℤ := if i = k+1 then -1 else 1

def special (mux : Bool) (k t : ℕ) : ℤ :=
  let x := 2^(3+3*k)
  let y := 2*x
  let z := 4*x
  if mux ∧ t = x+y then -1
  else if !mux ∧ t = x then -1
  else (((List.range 3).map fun i =>
    if t = 2^i+y+z then (if mux then -1 else 1)*targetSign i k
    else if mux ∧ t = 2^i+x+z then targetSign i k
    else (((List.range i).map fun j =>
      if !mux ∧ t = 2^i+2^j+x then -2*targetSign i k*targetSign j k else 0).sum)).sum)

def tripleMoment (mux : Bool) (t : ℕ) : ℤ :=
  if t = 0 ∨ (!mux ∧ t = 72) then 1 else special mux 0 t + special mux 1 t

def quadraticRows (mux : Bool) (a x y z : ℕ) (t : ℤ) : List Terms :=
  if mux then [
    [(x,1),(z,-t),(a^^^x,1),(a^^^z,-t)],
    [(y,1),(z,-t),(a^^^y,-1),(a^^^z,t)],
    [(x^^^z,1),(y^^^z,1),(0,-t),(x^^^y,-t)]]
  else [
    [(y,1),(z,-t),(a^^^y,1),(a^^^z,-t)],
    [(y,1),(z,-t),(x^^^y,1),(x^^^z,-t)],
    [(y^^^z,2),(0,-t),(a,-t),(x,-t),(a^^^x,t)]]

def rectRows (mux : Bool) (i : Fin 3) (k : Fin 2) :=
  let x := 2^(3+3*k.val)
  quadraticRows mux (2^i.val) x (2*x) (4*x) (targetSign i k)

def rectGram (mux : Bool) : Matrix (Fin 10) (Fin 10) ℝ :=
  of fun i j => tripleMoment mux (tag i ^^^ tag j)

def direction (mux : Bool) (i : Fin 10) : ℕ × ℤ :=
  if i.val < 4 then (i.val,1) else
    let k := (i.val-4)/3
    let j := (i.val-4)%3
    if j = 2 then (5+2*k,1)
    else if mux then (4+2*k,if j = 0 then 1 else -1)
    else if j = 0 then (0,-1) else (4+2*k,1)

theorem rectangle_gram (mux : Bool) :
    (rectGram mux).PosSemidef ∧ (rectGram mux).rank = 8 := by
  let d := direction mux
  let G : Matrix (Fin 10) (Fin 8) ℝ :=
    of fun i j => if (d i).1 = j.val then (d i).2 else 0
  let idx (j : Fin 8) : Fin 10 :=
    if h : j.val < 4 then ⟨j.val,by omega⟩
    else if j.val = 4 then (if mux then 4 else 5) else if j.val = 5 then 6
    else if j.val = 6 then (if mux then 7 else 8) else 9
  have hd : ∀ i : Fin 10, (d i).1 < 8 := by unfold d; cases mux <;> decide +kernel
  have hi : ∀ j, d (idx j) = (j.val,1) := by unfold d idx; cases mux <;> decide +kernel
  have he : ∀ i j : Fin 10, tripleMoment mux (tag i ^^^ tag j) =
      if (d i).1 = (d j).1 then (d i).2*(d j).2 else 0 := by
    unfold d
    cases mux <;> decide +kernel
  have eq : rectGram mux = G * Gᵀ := by
    ext i j
    rw [Matrix.mul_apply,sum_eq_single (⟨(d i).1,hd i⟩ : Fin 8)]
    · simp [rectGram,G,he,eq_comm]
    · intro k _ hk
      have h : (d i).1 ≠ k.val := fun e => hk (Fin.ext e.symm)
      simp [G,h]
    simp
  have hsub : G.submatrix idx id = 1 := by
    ext i j
    simp [G,hi,Matrix.one_apply,Fin.ext_iff]
  rw [eq,rank_self_mul_transpose]
  have hl := rank_submatrix_le G idx id
  rw [hsub,rank_one,Fintype.card_fin] at hl
  exact ⟨by simpa only [conjTranspose_eq_transpose_of_trivial] using
    posSemidef_self_mul_conjTranspose G, le_antisymm G.rank_le_width hl⟩

theorem rectangle_lifts (mux : Bool) (i : Fin 3) (k : Fin 2) (l : Fin 10) :
    ∀ p ∈ rectRows mux i k, integerEv (fun t => tripleMoment mux (t ^^^ tag l)) p = 0 := by
  have h : ∀ b : Bool, ∀ u : Fin 3, ∀ v : Fin 2, ∀ w : Fin 10,
      (rectRows b u v).all (fun p => integerEv (fun t => tripleMoment b (t ^^^ tag w)) p == 0) := by
    decide +kernel
  exact fun p hp => eq_of_beq (List.all_eq_true.mp (h mux i k l) p hp)

theorem rectangle_obstruction {W V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (G : SpinGram W V) (mux : Bool) (a : Fin 3 → W) (x y z : Fin 2 → W)
    (h : ∀ i k, matchedRows G mux (a i) (x k) (y k) (z k) (targetSign i.val k.val)) : False := by
  have h0 : singleSpin G (a 0) = -singleSpin G (a 1) := by
    have e := matched_link G (s := 1) (t := 1) (u := -1) mux (by norm_num)
      (by norm_num) (by norm_num) (by simpa [targetSign] using h 0 0)
      (by simpa [targetSign] using h 1 0) (by simpa [targetSign] using h 0 0)
      (by simpa [targetSign] using h 1 0)
    simpa using e
  have h1 : singleSpin G (a 0) = singleSpin G (a 1) := by
    have e := matched_link G (s := 1) (t := 1) (u := 1) mux (by norm_num)
      (by norm_num) (by norm_num) (by simpa [targetSign] using h 0 1)
      (by simpa [targetSign] using h 2 1) (by simpa [targetSign] using h 0 1)
      (by simpa [targetSign] using h 1 1)
    simpa using e
  have hv := G.unit none (some (a 1))
  rw [h1] at h0
  have hz : singleSpin G (a 1) = 0 := by
    have eq : (2:ℝ) • singleSpin G (a 1) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp h0
    exact (smul_eq_zero.mp eq).resolve_left (by norm_num)
  change ‖singleSpin G (a 1)‖ = 1 at hv
  simp [hz] at hv
