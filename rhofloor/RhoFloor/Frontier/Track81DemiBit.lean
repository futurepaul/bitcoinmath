module

public import RhoFloor.Frontier.Track81Variants

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section

open Finset
open scoped Classical

variable {M J : Type} [Fintype M] [DecidableEq M] [Fintype J] [DecidableEq J]

def generated (n : ℕ) (w : J → Fin 4 → M) (x : Cube M) : Cube J := gate n x ∘ w

def accepts (n : ℕ) (π : Option (Equiv.Perm (Fin 4))) (w : J → Fin 4 → M) (y : Cube J) :=
  match π with
  | none => y ∈ univ.image (generated n w)
  | some p => High (fun c => leftWire c ∘ reorder p ∘ w) (fun c => rightWire c ∘ reorder p ∘ w) y

def misses (n : ℕ) (π : Option (Equiv.Perm (Fin 4))) (w : J → Fin 4 → M) :=
  ∃ x, ¬ accepts n π w (generated n w x)

private theorem parity_estimate (n : ℕ) (w : J → Fin 4 → M) :
    ((univ.filter (accepts n none w)).card:ℚ) * (1+(1/1000000000:ℚ)^2)^Fintype.card J ≤
    11 * ((2:ℚ)^(Fintype.card M+1) * 2^(Fintype.card M+1)) * 2^Fintype.card J := by
  have he : univ.filter (accepts n none w) = univ.image (generated n w) := by
    ext y; simp [accepts]
  rw [he]
  have hcard : ((univ.image (generated n w)).card : ℚ) ≤ 2 ^ Fintype.card M := by
    exact_mod_cast image_bound (generated n w)
  apply mul_le_mul (hcard.trans ?_) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    (by positivity) (by positivity)
  rw [pow_succ]
  have e : (1:ℚ) ≤ 2 ^ Fintype.card M := one_le_pow₀ (by norm_num)
  nlinarith only [e,sq_nonneg ((2:ℚ)^Fintype.card M-1)]

theorem all_demibits [Nonempty M] (n : ℕ) (hn : n < 65536) (hJ : 0 < Fintype.card J) :
    ∃ π, (π = none → ParityClass (table n)) ∧
      (((univ : Finset (J → Fin 4 → M)).filter (misses n π)).card:ℚ) *
        (1+(1/10000:ℚ)^2)^Fintype.card J ≤
        Fintype.card (Cube M) * (Fintype.card (Fin 4 → M):ℚ)^Fintype.card J ∧
      ∀ w : J → Fin 4 → M,
        ((univ.filter (accepts n π w)).card:ℚ) * (1+(1/1000000000:ℚ)^2)^Fintype.card J ≤
        11 * ((2:ℚ)^(Fintype.card M+1) * 2^(Fintype.card M+1)) * 2^Fintype.card J := by
  rcases every_function (M := M) n hn with h|⟨π,hπ⟩
  · refine ⟨none,fun _ => h,?_,fun w => ?_⟩
    · have he (w : J → Fin 4 → M) : ¬ misses n none w := by
        rintro ⟨x,hx⟩
        exact hx (mem_image.mpr ⟨x,mem_univ _,rfl⟩)
      simp only [filter_false_of_mem (fun w _ => he w),card_empty,Nat.cast_zero,zero_mul]
      positivity
    exact parity_estimate n w
  refine ⟨some π,by simp,?_,fun w => ?_⟩
  · have e : misses (M := M) (J := J) n (some π) = Miss (fun c => leftWire c ∘ reorder π) (fun c => rightWire c ∘ reorder π) (gate n) := by rfl
    rw [e]
    exact random_wiring (J := J) (fun c => leftWire c ∘ reorder π) (fun c => rightWire c ∘ reorder π) (gate n) hπ
  have e : accepts n (some π) w = High (fun c => leftWire c ∘ (reorder π ∘ w)) (fun c => rightWire c ∘ (reorder π ∘ w)) := by rfl
  rw [e]
  exact false_positive (reorder π ∘ w) hJ
