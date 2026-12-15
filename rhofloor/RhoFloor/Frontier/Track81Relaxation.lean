module

public import RhoFloor.Frontier.Track81Gram
public import RhoFloor.Frontier.Track81Graph

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section

open Finset
variable {I J V : Type} [Fintype J] [Fintype I] [DecidableEq I]

def bilinearScore (a b : J → I) (y : Cube J) (x z : Vec I) :=
  ∑ j, sign (y j) * (x (a j)*z (b j))

private theorem round_first (a b : J → I) (y : Cube J) (x z : Vec I)
    (h : ∀ i, |x i| ≤ 128) :
    ∃ s : Cube I, bilinearScore a b y x z ≤ 128 * bilinearScore a b y (sign ∘ s) z := by
  let c i := pile a i (fun j => sign (y j) * z (b j))
  have eq (v) : bilinearScore a b y v z = ∑ i, v i * c i := by
    unfold c pile
    simp only [Finset.mul_sum,mul_ite,mul_zero]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    simp only [sum_ite_eq,mem_univ,ite_true]; ring
  refine ⟨fun i => decide (c i < 0),?_⟩
  rw [eq,eq,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hi : c i < 0
  · simp only [hi,decide_true,Function.comp_apply,sign,ite_true]
    linarith only [mul_le_mul_of_nonpos_right (abs_le.mp (h i)).1 hi.le]
  simp only [hi,decide_false,Function.comp_apply,sign,Bool.false_eq_true,ite_false]
  linarith only [mul_le_mul_of_nonneg_right (abs_le.mp (h i)).2 (le_of_not_gt hi)]

def SmallSigns (a b : J → I) (y : Cube J) :=
  ∀ s t : Cube I, bilinearScore a b y (sign ∘ s) (sign ∘ t) ≤ (Fintype.card J:ℚ)/100000000

theorem round_box (a b : J → I) (y : Cube J) (h : SmallSigns a b y) (x z : Vec I) :
    bilinearScore a b y (clip ∘ x) (clip ∘ z) ≤
      16384 * ((Fintype.card J:ℚ)/100000000) := by
  obtain ⟨s,hs⟩ := round_first a b y (clip ∘ x) (clip ∘ z) (fun _ => clip_bound _)
  obtain ⟨t,ht⟩ := round_first b a y (clip ∘ z) (sign ∘ s) (fun _ => clip_bound _)
  have sw (v w) : bilinearScore b a y v w = bilinearScore a b y w v :=
    sum_congr rfl (fun j _ => by rw [mul_comm (v _)])
  rw [sw,sw] at ht
  linarith only [hs,ht,h s t]

variable [Fintype V] [DecidableEq V]

def gramScore (a b : J → I) (y : Cube J) (p q : I → Vec V) :=
  ∑ j, sign (y j) * ∑ v, p (a j) v * q (b j) v

def UnitRows (p : I → Vec V) := ∀ i, ∑ v, (p i v)^2 ≤ 1

private theorem clipped_pair (u : Bool) (p q : Vec V)
    (hp : ∑ v, p v ^ 2 ≤ 1) (hq : ∑ v, q v ^ 2 ≤ 1) :
    16384 * (sign u * ∑ v, p v*q v) ≤
    16384 * (uniformLaw (Cube V)).e (fun s =>
      sign u * (clip (rad univ p s) * clip (rad univ q s))) + 6 := by
  let d := uniformLaw (Cube V)
  have bound (x y : ℚ) : 16384 * (sign u * (x*y)) ≤
      16384 * (sign u * (clip x * clip y)) + (x^4+y^4) := by
    have h := abs_le.mp (show |16384 * (x*y - clip x * clip y)| ≤ x^4+y^4 by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℚ) < 16384)]; exact clip_error x y)
    cases u <;> norm_num [sign] <;> linarith only [h.1,h.2]
  have h := d.mono (fun s => bound (rad univ p s) (rad univ q s))
  rw [d.mul,d.mul,rad_pair,d.add,d.mul,d.add] at h
  have fourth (v : Vec V) (hv : ∑ i, v i^2 ≤ 1) :
      d.e (fun s => rad univ v s ^ 4) ≤ 3 :=
    (rad_fourth v).trans (by
      have hs := pow_le_pow_left₀ (show 0 ≤ ∑ i, v i^2 by positivity) hv 2
      linarith only [hs])
  exact h.trans (add_le_add le_rfl (by linarith only [fourth p hp,fourth q hq]))

theorem relaxation_bound (a b : J → I) (y : Cube J) (h : SmallSigns a b y)
    (p q : I → Vec V) (hp : UnitRows p) (hq : UnitRows q) :
    gramScore a b y p q ≤ (Fintype.card J:ℚ)/1000 := by
  let d := uniformLaw (Cube V)
  have he := sum_le_sum (s := univ)
    (fun j _ => clipped_pair (y j) _ _ (hp (a j)) (hq (b j)))
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul] at he
  let f j (s : Cube V) := sign (y j) * (clip (rad univ (p (a j)) s) * clip (rad univ (q (b j)) s))
  have hb : d.e (fun s => ∑ j, f j s) ≤ d.e (fun _ => 16384*((Fintype.card J:ℚ)/100000000)) :=
    d.mono (fun s => round_box a b y h (fun i => rad univ (p i) s) (fun i => rad univ (q i) s))
  rw [d.const,d.sum] at hb
  unfold gramScore
  unfold f d at hb
  linarith only [he,hb,Nat.cast_nonneg (α := ℚ) (Fintype.card J)]
