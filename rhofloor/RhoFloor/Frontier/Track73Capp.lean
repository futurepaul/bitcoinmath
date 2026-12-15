module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace RhoFloor.Track73
open Finset
noncomputable section

variable {k : ℕ}
abbrev Addr (k : ℕ) := Fin k → Bool
abbrev BlackBox (k : ℕ) := Addr k → Bool

def acceptance (f : BlackBox k) : ℝ :=
  ((univ.filter (fun x => f x)).card : ℝ) / 2^k

/-- Branches can depend on the entire transcript. -/
inductive Tree (k : ℕ) where
  | stop (r : ℝ)
  | ask (x : Addr k) (next : Bool → Tree k)

def Tree.out : Tree k → BlackBox k → ℝ
  | .stop r, _ => r
  | .ask x g, f => (g (f x)).out f

def Tree.seen : Tree k → BlackBox k → Finset (Addr k)
  | .stop _, _ => ∅
  | .ask x g, f => insert x ((g (f x)).seen f)

theorem Tree.agree (T : Tree k) (f g : BlackBox k)
    (h : ∀ x ∈ T.seen f, f x = g x) : T.out f = T.out g := by
  induction T with
  | stop => rfl
  | ask x t ih =>
    rw [out,out,← h x (by simp [seen])]
    exact ih _ fun y hy => h y (mem_insert_of_mem hy)

/-- Every path must expose this many distinct addresses, including paths with repeats. -/
theorem capp (T : Tree k) {ε : ℝ} (_hε : 0 < ε) (_he : ε < 1/2)
    (h : ∀ g, |T.out g - acceptance g| ≤ ε) (f : BlackBox k) :
    ⌈(1-2*ε)*2^k⌉₊ ≤ (T.seen f).card := by
  let S := T.seen f
  let g (b : Bool) (x : Addr k) := if x ∈ S then f x else b
  have he (b) := T.agree f (g b) (fun x hx => by simp [g,S,hx])
  have lo := (abs_le.mp (h (g false))).2
  have hi := (abs_le.mp (h (g true))).1
  rw [← he,acceptance] at lo hi
  let A := S.filter (fun x => f x)
  have hf : univ.filter (fun x => g false x) = A := by
    ext x; by_cases hx : x ∈ S <;> simp [A,g,hx]
  have ht : univ.filter (fun x => g true x) = A ∪ Sᶜ := by
    ext x; by_cases hx : x ∈ S <;> simp [A,g,hx]
  have hd : Disjoint A Sᶜ := disjoint_left.mpr fun x hx hx' =>
    mem_compl.mp hx' (mem_filter.mp hx).1
  have hS : S.card ≤ Fintype.card (Addr k) := card_le_univ _
  rw [hf] at lo
  rw [ht,card_union_of_disjoint hd,card_compl,Nat.cast_add,Nat.cast_sub hS] at hi
  simp only [Addr,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,
    Nat.cast_ofNat] at hi
  have hp : (0 : ℝ) < 2^k := by positivity
  have low : T.out f - ε ≤ A.card / (2:ℝ)^k := by linarith
  have high : ((A.card : ℝ) + (2^k - S.card)) / 2^k ≤ T.out f + ε := by linarith
  rw [Nat.ceil_le]
  change _ ≤ (S.card : ℝ)
  linarith only [(le_div_iff₀ hp).mp low,(div_le_iff₀ hp).mp high]

/-- Square-free coefficients indexed by supports. At the indicator of S, evaluation
sums precisely the coefficients indexed by subsets of S. -/
abbrev Coeff (k : ℕ) := Finset (Fin k) → ℚ

def cubeEval (k : ℕ) : Coeff k →ₗ[ℚ] Coeff k where
  toFun c S := ∑ T ∈ S.powerset, c T
  map_add' a b := by ext; simp [sum_add_distrib]
  map_smul' r a := by ext; simp [mul_sum]

theorem unique_extension (k : ℕ) : Function.Bijective (cubeEval k) := by
  have hinj : Function.Injective (cubeEval k) := by
    rw [injective_iff_map_eq_zero]
    intro c h
    funext S
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      have hs : ∑ T ∈ S.powerset, c T = 0 := congrFun h S
      rw [sum_eq_single S] at hs
      · exact hs
      · intro T ht hn
        exact ih T (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp ht,hn⟩)
      simp
  exact ⟨hinj,LinearMap.surjective_of_injective hinj⟩

def hasDegree (c : Coeff k) (d : ℕ) := ∀ s, c s ≠ 0 → s.card ≤ d

def allOnes (k : ℕ) : Coeff k := fun s => if s = univ then 1 else 0

theorem mle_degree (k : ℕ) :
    (∀ f : Coeff k, ∃ c, cubeEval k c = f ∧ hasDegree c k) ∧
    ∀ c, cubeEval k c = allOnes k → ∀ d, hasDegree c d → k ≤ d := by
  constructor
  · intro f
    obtain ⟨c,hc⟩ := (unique_extension k).2 f
    exact ⟨c,hc,fun s _ => by simpa using card_le_univ s⟩
  intro c hc d hd
  have ha : cubeEval k (allOnes k) = allOnes k := by
    funext s
    simp [cubeEval,allOnes]
  have eq := (unique_extension k).1 (hc.trans ha.symm)
  subst c
  simpa using hd univ (by simp [allOnes])
