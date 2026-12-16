module

public import RhoFloor.Frontier.Track96Pads
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Transvection.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
namespace RhoFloor.Track96

open Finset Submodule Module
noncomputable section
abbrev Row (n : ℕ) := Fin n → Bit
abbrev Frame (n : ℕ) := ℕ × (Row n ≃ₗ[Bit] Row n)

variable {m n d : ℕ}

def pivots (r : ℕ) (y : Row n) := univ.filter fun i => r ≤ i.val ∧ y i = 1

def rotate (y : Row n) (i j : Fin n) (hi : y i = 1) : Row n ≃ₗ[Bit] Row n :=
  let f : Dual Bit (Row n) := LinearMap.proj i
  let E := LinearEquiv.transvection (show f ((Pi.single i 1 : Row n)-y) = 0 by
    change ((Pi.single i 1 : Row n) - y) i = 0
    simp [hi])
  E.trans (LinearEquiv.funCongrLeft Bit Bit (Equiv.swap i j))

theorem rotate_row (y : Row n) (i j : Fin n) (hi : y i = 1) :
    rotate y i j hi y = Pi.single j 1 := by
  have eq : y+y i • ((Pi.single i 1 : Row n)-y) = Pi.single i 1 := by rw [hi,one_smul]; abel
  ext k
  change (y+y i • ((Pi.single i 1 : Row n)-y) : Row n) (Equiv.swap i j k) = _
  rw [eq]; simp [Pi.single_apply,Equiv.swap_apply_eq_iff]

theorem rotate_fixed (y x : Row n) (i j : Fin n) (hi : y i = 1) (hx : x i = 0) (hj : x j = 0) :
    rotate y i j hi x = x := by
  ext k
  change (x+x i • ((Pi.single i 1 : Row n)-y) : Row n) (Equiv.swap i j k) = x k
  rw [hx,zero_smul,add_zero]
  by_cases hi' : k = i
  · simp [hi',hx,hj]
  by_cases hj' : k = j
  · simp [hj',hx,hj]
  rw [Equiv.swap_apply_of_ne_of_ne hi' hj']

def advance (s : Frame n) (y : Row n) : Frame n :=
  if h : (pivots s.1 y).Nonempty then
    let i := (pivots s.1 y).min' h
    let hi := (mem_filter.mp ((pivots s.1 y).min'_mem h)).2
    (s.1+1,s.2.trans (rotate y i ⟨s.1,lt_of_le_of_lt hi.1 i.isLt⟩ hi.2))
  else s

def chart : (m : ℕ) → Frame n → (Fin m → Row n) → Fin m → Row n :=
  Nat.rec (motive := fun m => Frame n → (Fin m → Row n) → Fin m → Row n)
    (fun _ x => x) fun _ next s x =>
      Fin.cons (s.2 (x 0)) (next (advance s (s.2 (x 0))) (fun i => x i.succ))

theorem chart_succ (s : Frame n) (x : Fin (m+1) → Row n) :
    chart (m+1) s x =
      Fin.cons (s.2 (x 0)) (chart m (advance s (s.2 (x 0))) (fun i => x i.succ)) := rfl

def standard (n : ℕ) : Frame n := (0,LinearEquiv.refl _ _)

theorem chart_perm (s : Frame n) : Function.Bijective (chart m s) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  induction m generalizing s with
  | zero => exact Function.injective_id
  | succ m ih =>
    intro x y h
    have h₀ := congrFun h 0
    simp only [chart_succ,Fin.cons_zero] at h₀
    have ht : (fun i : Fin m => x i.succ) = fun i => y i.succ := by
      apply ih (advance s (s.2 (y 0)))
      funext i
      simpa only [chart_succ,Fin.cons_succ,h₀] using congrFun h i.succ
    funext i
    exact Fin.cases (s.2.injective h₀) (congrFun ht) i

def narrow (r : ℕ) (x : Row n) := ∀ i, r ≤ i.val → x i = 0
def active (d : ℕ) (x : Row n) := if (pivots d x).Nonempty then 1 else (0 : ℕ)
def weight (d : ℕ) (x : Fin m → Row n) := ∑ i, active d (x i)

theorem no_tail {r : ℕ} {y : Row n} (h : ¬(pivots r y).Nonempty) : narrow r y := by
  intro i hi
  have h₀ : ∀ z : Bit, z ≠ 1 → z = 0 := by decide
  exact h₀ _ (fun e => h ⟨i,mem_filter.mpr ⟨mem_univ _,hi,e⟩⟩)

theorem chart_bound (s : Frame n) (P W : Submodule Bit (Row n)) (hP : P ≤ W)
    (hw : finrank Bit W ≤ d) (hr : s.1 ≤ finrank Bit P)
    (hs : ∀ z ∈ P, narrow s.1 (s.2 z)) (x : Fin m → Row n) (hx : ∀ i, x i ∈ W) :
    weight d (chart m s x)+s.1 ≤ d := by
  induction m generalizing s P with
  | zero => simpa [weight] using hr.trans ((finrank_mono hP).trans hw)
  | succ m ih =>
    let y := s.2 (x 0)
    have hxt (i : Fin m) := hx i.succ
    rw [weight,Fin.sum_univ_succ]
    simp only [chart_succ,Fin.cons_zero,Fin.cons_succ]
    by_cases h : (pivots s.1 y).Nonempty
    · let i := (pivots s.1 y).min' h
      have hi : s.1 ≤ i.val ∧ y i = 1 := (mem_filter.mp ((pivots s.1 y).min'_mem h)).2
      let j : Fin n := ⟨s.1,lt_of_le_of_lt hi.1 i.isLt⟩
      let t := advance s y
      have et : t = (s.1+1,s.2.trans (rotate y i j hi.2)) := by unfold t; simp only [advance, h, ↓reduceDIte]; rfl
      have ne : x 0 ∉ P := fun k => zero_ne_one ((hs _ k i hi.1).symm.trans hi.2)
      let Q := P ⊔ span Bit {x 0}
      have hq : Q ≤ W := sup_le hP ((span_singleton_le_iff_mem _ _).mpr (hx 0))
      have hq' : t.1 ≤ finrank Bit Q := by
        unfold Q
        rw [finrank_sup_span_singleton (p := P) (v := x 0) ne,et]
        exact Nat.succ_le_succ hr
      have ht : ∀ z ∈ Q, narrow t.1 (t.2 z) := by
        intro z hz k hk
        obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp hz
        obtain ⟨c,rfl⟩ := mem_span_singleton.mp hb
        rw [et] at hk ⊢
        change s.1+1 ≤ k.val at hk
        change rotate y i j hi.2 (s.2 (a+c • x 0)) k = 0
        rw [map_add,map_smul,map_add,map_smul,rotate_fixed _ _ _ _ _ (hs a ha i hi.1)
          (hs a ha j le_rfl),show s.2 (x 0) = y from rfl,rotate_row]
        have nk : k ≠ j := by intro e; rw [e] at hk; exact Nat.not_succ_le_self _ hk
        simp [nk,hs a ha k (by omega)]
      have he := ih t Q hq hq' ht (fun i => x i.succ) hxt
      have he' : t.1 = s.1+1 := congrArg Prod.fst et
      have he'' : active d y ≤ 1 := by unfold active; split <;> decide
      change active d y + weight d (chart m t (fun i => x i.succ)) + s.1 ≤ d
      omega
    have hd := hr.trans ((finrank_mono hP).trans hw)
    have he : active d y = 0 := by
      unfold active
      split
      · rename_i hn
        obtain ⟨i,hi⟩ := hn
        exact False.elim (h ⟨i,mem_filter.mpr ⟨mem_univ _,hd.trans (mem_filter.mp hi).2.1,
          (mem_filter.mp hi).2.2⟩⟩)
      rfl
    have eq : advance s y = s := by simp [advance,h]
    change active d y + weight d (chart m (advance s y) (fun i => x i.succ)) + s.1 ≤ d
    rw [he,eq,zero_add]
    exact ih s P hP hr hs (fun i => x i.succ) hxt

theorem low_rank_chart (x : Fin n → Row n) (h : finrank Bit (span Bit (Set.range x)) ≤ d) :
    weight d (chart n (standard n) x) ≤ d := by
  simpa [standard] using chart_bound (standard n) ⊥ _ bot_le h (Nat.zero_le _)
    (by simp [narrow]) x (fun i => subset_span (Set.mem_range_self i))
