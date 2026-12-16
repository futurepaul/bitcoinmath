module

public import RhoFloor.Frontier.Track95Moments
public import RhoFloor.Frontier.Track95Cover

@[expose] public section
noncomputable section
namespace RhoFloor.Track95
open RhoFloor.Track74 RhoFloor.Track88
open Finset hiding val
open scoped BigOperators

variable {n m : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]

theorem parity_bias (X : Ω → Cube m) {ε : ℝ} (h : Biased X ε) (hp : 0 ≤ ε)
    (z : Cube m) :
    |(𝔼 w, sign (dot z (X w))) - if z = 0 then 1 else 0| ≤ ε := by
  split
  next hz => simp [hz,dot,hp]
  next hz =>
    rw [sub_zero]
    apply h (dot z) (dot_add z)
    intro he
    apply hz
    funext i
    have hh := congrFun he (Pi.single i 1)
    simpa [dot,Pi.single_apply,mul_ite] using hh

theorem additive_embedding (X : Ω → Cube m) {ε η : ℝ} (h : Biased X ε) (hp : 0 ≤ ε)
    (he : 0 ≤ η) (viol : Cube n → Cube m) (est : Ω → ℝ)
    (acc : ∀ w, maskWeight (X w) ≤ 0.52*m →
      |est w - 𝔼 x, sign (dot (viol x) (X w))| ≤ η) :
    |(𝔼 w, if 0.52*m < maskWeight (X w) then 0 else est w) -
       𝔼 x, if viol x = 0 then (1:ℝ) else 0| ≤
    η + (𝔼 w, if 0.52*m < maskWeight (X w) then (1:ℝ) else 0) + ε := by
  let q := fun w => 𝔼 x, sign (dot (viol x) (X w))
  refine (abs_sub_le _ (𝔼 w, q w) _).trans (add_le_add ?_ ?_)
  · rw [← expect_sub_distrib,← expect_const (s := (univ : Finset Ω)) univ_nonempty η,
      ← expect_add_distrib]
    refine (abs_expect_le ..).trans (expect_le_expect fun w _ => ?_)
    split
    next hw =>
      rw [zero_sub,abs_neg]
      have b : |q w| ≤ 1 :=
        (abs_expect_le ..).trans (expect_le univ_nonempty fun x _ => by unfold sign; split <;> norm_num)
      linarith
    next hw => simpa using acc w (le_of_not_gt hw)
  unfold q
  rw [expect_comm,← expect_sub_distrib]
  exact (abs_expect_le ..).trans (expect_le univ_nonempty fun x _ => parity_bias X h hp (viol x))

theorem compiler_bill (N m t : ℕ) (hd : 100*m ≤ 426*N) (ht : 100*t ≤ 52*m)
    (E : Fin t → Finset (Fin N)) (width : ∀ j, (E j).card = 3) :
    ∃ H : Finset (Fin N), ∃ head : Fin t → Fin N,
      (∀ j, head j ∈ E j ∧ head j ∈ H) ∧ t+H.card ≤ 3*N ∧
      ∀ (x : Cube N) (c q : Cube t),
        (∑ j, (x (head j)+c j)*q j) =
          (∑ i ∈ H, x i * ∑ j with head j = i, q j) + ∑ j, c j*q j := by
  obtain ⟨H,hh,hg⟩ := hitting_set (3/8) (by norm_num) (by norm_num) E width
  choose a ha using hh
  refine ⟨H,a,fun j => (ha j).symm,retained_cost hd ht ?_,grouped_parity a H (fun j => (ha j).1)⟩
  have h1 : (512:ℝ)*H.card ≤ 320*N+27*t := by linarith
  have h2 : (512:ℚ)*H.card ≤ 320*N+27*t := by exact_mod_cast h1
  linarith

end RhoFloor.Track95
