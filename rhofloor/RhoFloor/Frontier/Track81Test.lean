module

public import RhoFloor.Frontier.Track81Relaxation
public import RhoFloor.Frontier.Track81Tail

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section

open Finset
open scoped Classical

variable {I J C A M : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]

/-- A high value of the bipartite Gram relaxation is evidence for the image. -/
def High (a b : C → J → I) (y : Cube J) :=
  ∃ (c : C) (p q : I → Vec (Option (I ⊕ I))), UnitRows p ∧ UnitRows q ∧
    (Fintype.card J : ℚ)/800 ≤ gramScore (a c) (b c) y p q

omit [DecidableEq J] [DecidableEq I] in
theorem high_of_score (a b : C → J → I) (y : Cube J)
    (c : C) (s t : Cube I)
    (h : (Fintype.card J : ℚ)/600 ≤ bilinearScore (a c) (b c) y (sign ∘ s) (sign ∘ t)) :
    High a b y := by
  let v (x : Cube I) (i : I) (k : Option (I ⊕ I)) := if k = none then sign (x i) else 0
  have hv (x) : UnitRows (v x) := by
    intro i
    rw [sum_eq_single none]
    · simp [v,sign_square]
    · intro k _ hk; simp [v,hk]
    simp
  refine ⟨c,v s,v t,hv _,hv _,(le_trans ?_ h).trans_eq ?_⟩
  · linarith only [Nat.cast_nonneg (α := ℚ) (Fintype.card J)]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single none]
  · simp [v]
  · intro k _ hk; simp [v,hk]
  simp

variable [Fintype C]

theorem uniform_output (a b : C → J → I) (hn : 0 < Fintype.card J) :
    ((univ.filter (High a b)).card:ℚ) * (1+(1/1000000000:ℚ)^2)^Fintype.card J ≤
      Fintype.card (C × Cube I × Cube I) * (2:ℚ)^Fintype.card J := by
  let Z (x : C × Cube I × Cube I) j u :=
    sign u * (sign (x.2.1 (a x.1 j)) * sign (x.2.2 (b x.1 j)))
  rw [show (2:ℚ) = (Fintype.card Bool : ℚ) by simp] -- replace the base of the last power
  apply simultaneous_tail _ Z _ (by norm_num) (by norm_num)
  · intro x j u
    have e (w) : |sign w| = 1 := by cases w <;> norm_num [sign]
    simp only [Z,abs_mul,e]; norm_num
  · intro x j
    simp only [Z,Fintype.sum_bool,show sign true = -1 by rfl,show sign false = 1 by rfl]; simp
  intro y hy
  obtain ⟨c,p,q,hp,hq,h⟩ := hy
  have hf : ¬ SmallSigns (a c) (b c) y := by
    intro hs
    have he : (0:ℚ) < Fintype.card J := by exact_mod_cast hn
    linarith only [h,he,relaxation_bound _ _ _ hs p q hp hq]
  unfold SmallSigns at hf
  push Not at hf
  obtain ⟨s,t,hs⟩ := hf
  exact ⟨(c,s,t),le_trans (by linarith) hs.le⟩

variable [Fintype A] [Fintype M] [DecidableEq M]

def Miss (a b : C → A → I) (G : Cube M → A → Bool) (w : J → A) :=
  ∃ x, ¬ High (fun c => a c ∘ w) (fun c => b c ∘ w) (G x ∘ w)

def MeanGap (a b : C → A → I) (G : Cube M → A → Bool) :=
  ∀ x, ∃ (c : C) (s t : Cube I), (Fintype.card A:ℚ)/294 ≤
    bilinearScore (a c) (b c) (G x) (sign ∘ s) (sign ∘ t)

omit [Fintype C] [DecidableEq I] in
theorem random_wiring (a b : C → A → I) (G : Cube M → A → Bool) (h : MeanGap a b G) :
    (((univ : Finset (J → A)).filter (Miss a b G)).card:ℚ) *
      (1+(1/10000:ℚ)^2)^Fintype.card J ≤
      Fintype.card (Cube M) * (Fintype.card A:ℚ)^Fintype.card J := by
  choose c s t hst using h
  let Z (x : Cube M) (_ : J) e := 1/294 -
    sign (G x e) * (sign (s x (a (c x) e)) * sign (t x (b (c x) e)))
  apply simultaneous_tail _ Z _ (by norm_num) (by norm_num)
  · intro x j e
    have ab (w) : |sign w| = 1 := by cases w <;> norm_num [sign]
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul,ab]; norm_num
  · intro x j
    unfold Z; rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    specialize hst x
    simp only [bilinearScore,Function.comp_apply] at hst
    linarith only [hst]
  intro w hw
  obtain ⟨x,hx⟩ := hw
  have hh := lt_of_not_ge (mt (high_of_score _ _ _ (c x) (s x) (t x)) hx)
  refine ⟨x,?_⟩
  unfold Z; rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  simp only [bilinearScore,Function.comp_apply] at hh
  linarith only [hh,Nat.cast_nonneg (α := ℚ) (Fintype.card J)]
