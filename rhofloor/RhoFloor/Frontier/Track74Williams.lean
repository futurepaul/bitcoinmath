module

public import RhoFloor.Frontier.Track74Bounds
public import RhoFloor.Frontier.Track74Viola
public import RhoFloor.Frontier.Track74Helper

@[expose] public section

noncomputable section
namespace RhoFloor.Track74
open Finset

open scoped BigOperators
open Classical
variable {n d M : ℕ}

theorem Layer.routed {f : Table n} (hf : Layer (Cube n) d f)
    {a : Cube n → Cube n} (ha : Aff a) : Layer (Cube n) d (fun x => f (a x)) := by
  induction hf with
  | base h => exact .base (h.comp ha)
  | lift _ ih => exact .lift ih
  | xor _ _ i j => exact .xor i j
  | gate _ _ i j => exact .gate i j

/-- Arbitrary Boolean combination of three affinely routed copies. -/
theorem three_queries (C : Fin 3 → Top n d M) (a : Fin 3 → Cube n → Cube n)
    (ha : ∀ i, Aff (a i)) (B : Cube 3 → F) :
    ∃ D : Top n d (3*M), ∀ x, D.eval x = B (fun i => (C i).eval (a i x)) := by
  let e : Fin 3 × Fin M ≃ Fin (3*M) := Fintype.equivFinOfCardEq (by simp)
  let P := fun i : Fin (3*M) => fun x => (C (e.symm i).1).inner (e.symm i).2 (a (e.symm i).1 x)
  let G := fun y : Cube (3*M) => B fun i => (C i).outer fun j => y (e (i,j))
  refine ⟨⟨G,P,fun _ => Layer.routed ((C _).valid _) (ha _)⟩,?_⟩
  intro x
  simp [Top.eval,composite,G,P]

/-- Each normal form supplies its signed bias, computed without a truth table sum. -/
def dicksonMean (C : Top n 1 M) : ℝ :=
  let r := walsh_dickson C.outer C.inner C.valid
  let m := Classical.choose r
  let c := Classical.choose (Classical.choose_spec r)
  ((2:ℝ)^n - ∑ a, hat (sign ∘ C.outer) a * (2^n * c a / 2^(m a))) / 2 / 2^n

theorem dicksonMean_eq (C : Top n 1 M) : dicksonMean C = acceptance id C.eval := by
  have he := (Classical.choose_spec (Classical.choose_spec
    (walsh_dickson C.outer C.inner C.valid))).2.2
  unfold dicksonMean
  dsimp only
  rw [← he, exact_sat, acceptance, expect_eq_sum_div_card,card_univ,cube_size,
    Nat.cast_pow,Nat.cast_ofNat]
  change ((2:ℝ)^n - bias univ C.eval)/2/2^n = (1 - bias univ C.eval / 2^n)/2
  field_simp

/-- The source and fast time classes are sets of decision languages. The
succinct verifier interface records the address length and witness budget. -/
structure Verifier (d : ℕ) (W : ℕ → ℕ) where
  address : ℕ → ℕ
  bits : ℕ → ℕ
  check : ∀ n, Cube n → Cube (bits n) → Top (address n) d (3 * W (address n))

variable {W : ℕ → ℕ}

abbrev Estimate (d : ℕ) (W : ℕ → ℕ) := ∀ n, Top n d (3 * W n) → ℝ

def Accurate (A : Estimate d W) :=
  ∀ n C, |A n C - acceptance id C.eval| < 1/4

def Verifier.simulate (V : Verifier d W) (A : Estimate d W) : Language :=
  fun n x => if ∃ w, 3/4 < A _ (V.check n x w) then 1 else 0

def Complete (V : Verifier d W) (L : Language) :=
  ∀ n x, L n x = 1 → ∃ w, acceptance id (V.check n x w).eval = 1

def Sound (V : Verifier d W) (L : Language) :=
  ∀ n x, L n x = 0 → ∀ w, acceptance id (V.check n x w).eval ≤ 1/2

theorem simulate_eq {V : Verifier d W} {L : Language} {A : Estimate d W}
    (yes : Complete V L) (no : Sound V L) (ha : Accurate A) :
    V.simulate A = L := by
  funext n x
  unfold Verifier.simulate
  rcases bit (L n x) with hx|hx
  · have he : ¬∃ w, 3/4 < A _ (V.check n x w) := by
      rintro ⟨w,hw⟩
      linarith [no n x hx w,(abs_lt.mp (ha _ (V.check n x w))).2]
    rw [ite_eq_right he,hx]
  · obtain ⟨w,hw⟩ := yes n x hx
    rw [ite_eq_left ⟨w,by linarith [(abs_lt.mp (ha _ (V.check n x w))).1]⟩,hx]

/-- Containment supplies easy witnesses for yes instances. Soundness,
fast-class membership of the simulated language (any implementation-specific
runtime argument stays outside this module) and hierarchy separation are separate inputs. -/
theorem williams_transfer {source target fast : Set Language} {L : Language}
    {V : Verifier d W} {A : Estimate d W} (hierarchy : L ∉ fast)
    (easy : source ⊆ target → Complete V L) (no : Sound V L)
    (clock : V.simulate A ∈ fast) (ha : Accurate A) : ¬ source ⊆ target := by
  intro h
  rw [simulate_eq (easy h) no ha] at clock
  exact hierarchy clock

def exactTest : Estimate 1 widthOne := fun _ => dicksonMean

theorem exact_accurate : Accurate exactTest := by
  intro n C; simp [exactTest,dicksonMean_eq]

theorem enp_bridge (ENP fast : Set Language) (L : Language) (V : Verifier 1 widthOne)
    (hierarchy : L ∉ fast) (easy : ENP ⊆ Unlimited 1 widthOne → Complete V L)
    (no : Sound V L) (clock : V.simulate exactTest ∈ fast) :
    ¬ ENP ⊆ Unlimited 1 widthOne :=
  williams_transfer hierarchy easy no clock exact_accurate

structure Source (n d M : ℕ) where
  bits : ℕ
  draw : Cube bits → Cube n
  δ : ℝ
  nonneg : 0 ≤ δ
  small : δ ≤ 1
  biased : Biased draw δ
  precision : Real.sqrt (2^M) * (4 * rootError δ (2^d-1)) / 2 < 1/4

abbrev Sources (d : ℕ) := ∀ n, Source n d (3 * widthDeep d n)

def sampleTest (X : Sources d) : Estimate d (widthDeep d) :=
  fun n C => acceptance (copies (X n).draw (2^d)) C.eval

theorem sample_accurate (X : Sources d) : Accurate (sampleTest X) := by
  intro n C
  exact (viola_capp (X n).biased (X n).nonneg (X n).small C.outer C.inner C.valid).trans_lt
    (X n).precision

theorem nexp_bridge (NEXP fast : Set Language) (L : Language) (V : Verifier d (widthDeep d))
    (X : Sources d) (hierarchy : L ∉ fast)
    (easy : NEXP ⊆ PolynomialMC d (widthDeep d) → Complete V L) (no : Sound V L)
    (clock : V.simulate (sampleTest X) ∈ fast) :
    ¬ NEXP ⊆ PolynomialMC d (widthDeep d) :=
  williams_transfer hierarchy easy no clock (sample_accurate X)

end RhoFloor.Track74
