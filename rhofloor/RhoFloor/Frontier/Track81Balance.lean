module

public import RhoFloor.Frontier.Track81Signing
public import RhoFloor.Frontier.Track81Decode

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section

open Finset
variable {J I X : Type}

def liftQ {α : Type} (w : α → I) (q : Poly α) : Poly I :=
  q.map fun z => (z.1,z.2.1.map w,z.2.2.map w)

theorem lift_eval {α : Type} (w : α → I) (q : Poly α) (x : Cube I) :
    evalQ (liftQ w q) x = evalQ q (x ∘ w) ∧ cost (liftQ w q) = cost q := by
  have e (i : Option α) : liftSign x (i.map w) = liftSign (x ∘ w) i := by cases i <;> rfl
  simp [evalQ,value,liftQ,cost,Function.comp_def,e]

theorem scale_cost (c : ℚ) (p : Poly I) : cost (scaleQ c p) = |c| * cost p := by
  simp only [cost,scaleQ,List.map_map,Function.comp_def,abs_mul,List.sum_map_mul_left]

theorem add_poly (p q : Poly I) :
    cost (p++q) = cost p + cost q ∧ ∀ x, evalQ (p++q) x = evalQ p x + evalQ q x := by
  simp [cost,evalQ,value]

variable [Fintype J] [Fintype I]

/-- Opposite offsets cancel on a diagonal hit. Unequal outputs are excluded by
the target itself. There are two gates for each member of J. -/
theorem opposite_avoid (f g : X → Cube J) (u : X → Cube I)
    (p q : J → Poly I) (a : X → J → ℚ) {L : ℕ} (hl : 1 ≤ L)
    (hc : ∀ j, cost (p j) ≤ L ∧ cost (q j) ≤ L)
    (hp : ∀ x j, 1 ≤ sign (f x j) * evalQ (p j) (u x) + a x j)
    (hq : ∀ x j, 1 ≤ sign (g x j) * evalQ (q j) (u x) - a x j)
    (hn : 108 * L^2 * (Fintype.card I + 1) ≤ 2 * Fintype.card J) :
    Avoid (fun x => (f x,g x)) := by
  classical
  let Y := {x // f x = g x}
  let r j := scaleQ (1/2) (p j ++ q j)
  choose B E hb hv using fun j => realize id (r j)
  have ha : Avoid (fun y : Y => f y.val) := by
    refine matrix_avoid B E _ (fun y => liftSign (u y.val)) hb hl ?_ ?_ ?_ ?_
    · intro y; simp [dotProduct,← sq,lift_square]
    · intro y j
      rw [(hv j _ (lift_square _)).2]
      change 1 ≤ sign (f y.val j) * evalQ (scaleQ _ _) (u y.val)
      rw [scale_eval,(add_poly ..).2]
      have h := hq y.val j
      rw [← y.property] at h
      linarith only [h,hp y.val j]
    · intro y j
      rw [(hv j _ (lift_square _)).1,show r j = scaleQ _ _ from rfl,scale_cost,(add_poly ..).1]
      norm_num
      linarith only [(hc j).1,(hc j).2]
    rw [Fintype.card_option]
    linarith
  obtain ⟨y,hy⟩ := ha
  refine ⟨(y,y),fun x hx => ?_⟩
  obtain ⟨ha,hb'⟩ := Prod.mk.inj hx
  exact hy ⟨x,ha.trans hb'.symm⟩ ha

theorem signing_budget (q : J → Poly I) {L Λ : ℚ} (hl : 1 ≤ L) (hΛ : 0 < Λ)
    (hc : ∀ j, cost (q j) ≤ L)
    (hn : (864*L*Λ)^2 * (Fintype.card I + 1 : ℚ) ≤ Fintype.card J) :
    ∃ s : Cube J, ∀ x : Cube I, Λ * ∑ j, sign (s j)*evalQ (q j) x < Fintype.card J := by
  classical
  let N := (Fintype.card J : ℚ)
  have hp : 0 < L := by linarith
  have hN : 0 < N := lt_of_lt_of_le (by positivity) hn
  let a := N / (864*L*Λ)
  have ha : 0 < a := by unfold a; positivity
  have e : ((univ : Finset J).card:ℚ) * Fintype.card (Option I) ≤ a^2 := by
    rw [card_univ,Fintype.card_option,Nat.cast_add,Nat.cast_one]
    change N * _ ≤ (N / _)^2
    rw [div_pow,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hn hN.le,show N = (Fintype.card J : ℚ) from rfl]
  obtain ⟨s,hs⟩ := full_sign q hl hc _ a ha e
  refine ⟨s,fun x => ?_⟩
  apply (mul_le_mul_of_nonneg_left (hs _ (lift_square x)) hΛ.le).trans_lt
  change _ < N
  unfold a; field_simp; linarith

/-- In particular w can be an LP solution normalized to total weight |J|. -/
theorem weighted_avoid (G : X → Cube J) (u : X → Cube I)
    (q : J → Poly I) (w : J → ℚ) (a : X → J → ℚ) {L : ℚ} (hl : 1 ≤ L)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = Fintype.card J)
    (hc : ∀ j, w j * cost (q j) ≤ L)
    (hm : ∀ x j, 1 ≤ sign (G x j) * evalQ (q j) (u x) + a x j)
    (hz : ∀ x, ∑ j, w j * a x j = 0)
    (hn : (864*L*1)^2 * (Fintype.card I + 1 : ℚ) ≤ Fintype.card J) : Avoid G := by
  obtain ⟨s,h⟩ := signing_budget (fun j => scaleQ (w j) (q j)) hl (by norm_num : (0:ℚ)<1)
    (fun j => by rw [scale_cost,abs_of_nonneg (hw j)]; exact hc _) hn
  refine ⟨s,fun x hx => ?_⟩
  have hb := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (hm x j) (hw j)
  simp only [mul_one,mul_add,hs,sum_add_distrib,hz,add_zero,hx] at hb
  apply (not_lt.mpr hb)
  simpa only [scale_eval,one_mul,mul_left_comm (sign _)] using h (u x)
