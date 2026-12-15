module

public import RhoFloor.Frontier.Track81Bernstein

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section

open Finset

def eleven (t r : ℕ) := quadratic.flatMap fun c =>
  let p := controls (negateInputs t r ^^^ c)
  [p,p.flip]

def passes (t : ℕ) := points.all fun r => subdivide 4 12 (eleven t r)

def notParity (t : ℕ) := t != 0x3cc3 && t != 0x6996

def batch (rs : List Row) := rs.all fun r => !notParity r.rep || passes r.rep

private theorem group0 : batch block0 = true := by decide +kernel
private theorem group1 : batch block1 = true := by decide +kernel
private theorem group2 : batch block2 = true := by decide +kernel
private theorem group3 : batch block3 = true := by decide +kernel
private theorem group4 : batch block4 = true := by decide +kernel
private theorem group5 : batch block5 = true := by decide +kernel
private theorem group6 : batch block6 = true := by decide +kernel
private theorem group7 : batch block7 = true := by decide +kernel
private theorem group8 : batch block8 = true := by decide +kernel
private theorem group9 : batch block9 = true := by decide +kernel
private theorem group10 : batch block10 = true := by decide +kernel
private theorem group11 : batch block11 = true := by decide +kernel

theorem all_eleven :
    tally rows (fun r => notParity r.rep) = (220,65526) ∧ batch rows = true := by
  refine ⟨by decide +kernel,?_⟩
  have app (a b : List Row) : batch (a++b) = (batch a && batch b) := List.all_append
  have nil : batch [] = true := rfl
  simp only [rows,List.flatten_cons,List.flatten_nil,app,nil,group0,group1,group2,group3,
    group4,group5,group6,group7,group8,group9,group10,group11,Bool.and_self]

theorem moment_floor (u : Row) (hu : u ∈ rows) (hp : notParity u.rep = true)
    (r : ℕ) (hr : r < 16) {t : ℚ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∃ c ∈ quadratic, 1/294 ≤ |(controls (negateInputs u.rep r ^^^ c)).atPoint t / 12| := by
  have hu' := List.all_eq_true.mp all_eleven.2 u hu
  simp only [hp,Bool.not_true,Bool.false_or] at hu'
  have h := List.all_eq_true.mp hu' r (List.mem_range.mpr hr)
  obtain ⟨p,hw,he⟩ := subdivision_sound _ _ _ h h0 h1
  obtain ⟨c,hc,hw⟩ := List.mem_flatMap.mp hw
  refine ⟨c,hc,?_⟩
  push_cast at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl
  · apply le_trans _ (le_abs_self _); linarith
  rw [(Polygon.casteljau _ t).2.2] at he
  apply le_trans _ (neg_le_abs _); linarith
