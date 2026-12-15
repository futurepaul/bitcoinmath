module

public import RhoFloor.Frontier.Track89Dual

@[expose] public section
namespace RhoFloor.Track89
noncomputable section

/-- Singletons and their (1,1) entry determine the whole two-bit table. -/
def pairLaw (a b c : ℝ) := 0 ≤ c ∧ 0 ≤ a-c ∧ 0 ≤ b-c ∧ 0 ≤ 1-a-b+c

inductive Port (n : ℕ)
  | input (side factor : Bool) (i : Fin n)
  | mask (i j : Fin n)
  deriving DecidableEq

variable {n : ℕ}

def singleMean : Port n → ℝ
  | .input .. => 1/2
  | .mask i j => if i = j then 1/2 else 0

def couple (a b : Port n) : ℝ :=
  match a,b with
  | .input s p i, .input t q j =>
    if i = j then (if p = q then 1/2 else 0)
    else if s ≠ t ∧ p = q then 0 else 1/4
  | .input _ p i, .mask j k | .mask j k, .input _ p i =>
    if j ≠ k then 0 else if i = j then (if p then 0 else 1/2) else 1/4
  | .mask i j, .mask k l =>
    if i ≠ j ∨ k ≠ l then 0 else if i = k then 1/2 else 1/4

theorem sa_pair (a b : Port n) :
    couple a b = couple b a ∧ couple a a = singleMean a ∧
    pairLaw (singleMean a) (singleMean b) (couple a b) := by
  cases a <;> cases b <;> simp only [couple,singleMean,pairLaw] <;>
    split_ifs <;> norm_num <;> grind

theorem sa_two_rows (i j : Fin n) (p : Bool) :
    let a := Port.input false p i
    let b := Port.input true p j
    let c := Port.mask i j
    let z := if p ∧ i = j then 1-singleMean c else singleMean c
    couple a b = z ∧
    (if p ∧ i = j then singleMean a - couple a c else couple a c) = z ∧
    (if p ∧ i = j then singleMean b - couple b c else couple b c) = z := by
  cases p <;> by_cases h : i = j <;> norm_num [couple,singleMean,h]

/-- Necessary conditions from nonnegative consistent triple marginals.
    D is the probability of the first event without the second. -/
structure EventData (V : Type) where
  mass : V → ℝ
  D : V → V → ℝ
  meet : V → V → ℝ
  tri : V → V → V → ℝ
  nn : ∀ a b, 0 ≤ D a b
  triangle : ∀ a b c, D a c ≤ D a b + D b c
  split : ∀ a b, D a b + meet a b = mass a
  extend : ∀ a b c, meet a c ≤ D a b + tri a b c
  bound : ∀ a b c, tri a b c ≤ meet a c
  sub : ∀ a b, meet a b ≤ mass b
  mono : ∀ a b c, meet a c ≤ D a b + meet b c

variable {V : Type} (E : EventData V)

/-- Events A,B represent zero literals, P the other diagonal product being one.
    The last two identities are the lifted off-diagonal product rows. -/
theorem sa_implication (A B P Z M : V) (h₁ : E.D A P = 0)
    (h₂ : E.tri A P Z = E.meet A M) (h₃ : E.meet A M = 0)
    (h₄ : E.D A B = E.meet A Z) : E.D A B = 0 := by
  linarith only [E.nn A B,E.extend A P Z,h₁,h₂,h₃,h₄]

theorem sa_chain (U Z : Fin n → V) (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k)
    (hki : k ≠ i) (h₁ : ∀ a b, a ≠ b → E.D (U a) (Z b) = 0)
    (h₂ : ∀ a b, a ≠ b → E.D (Z a) (U b) = 0)
    (hd : E.meet (U i) (Z i) = 0) : E.mass (U i) = 0 := by
  linarith only [E.triangle (U i) (Z j) (Z i),E.triangle (Z j) (U k) (Z i),
    E.nn (U i) (Z i),h₁ _ _ hij,h₂ _ _ hjk,h₁ _ _ hki,hd,E.split (U i) (Z i)]

/-- Zero literals of U,Z and W,V respectively, with transposed and swapped lifts. -/
theorem sa_three (hn : 3 ≤ n) (U Z W V' : Fin n → V)
    (h : ∀ (A B : Fin n → V), (A = U ∧ B = Z) ∨ (A = Z ∧ B = U) ∨
        (A = W ∧ B = V') ∨ (A = V' ∧ B = W) →
      (∀ i, E.meet (A i) (B i) = 0) ∧
      ∀ i j, i ≠ j → ∃ P z m, E.D (A i) P = 0 ∧ E.tri (A i) P z = E.meet (A i) m ∧
        E.meet (A i) m = 0 ∧ E.D (A i) (B j) = E.meet (A i) z)
    (hd : ∀ i, 1 ≤ E.mass (U i)+E.mass (Z i)+E.mass (W i)+E.mass (V' i)) : False := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let k : Fin n := ⟨2,by omega⟩
  have ij : i ≠ j := by simp [i,j]
  have jk : j ≠ k := by simp [j,k]
  have ki : k ≠ i := by simp [k,i]
  have step (A B : Fin n → V) (hAB : (A = U ∧ B = Z) ∨ (A = Z ∧ B = U) ∨
        (A = W ∧ B = V') ∨ (A = V' ∧ B = W)) (x y) (hne : x ≠ y) : E.D (A x) (B y) = 0 := by
    obtain ⟨P,z,m,h₁,h₂,h₃,h₄⟩ := (h A B hAB).2 x y hne
    exact sa_implication E _ _ P z m h₁ h₂ h₃ h₄
  have h1 := step U Z (by simp)
  have h2 := step Z U (by simp)
  have h3 := step W V' (by simp)
  have h4 := step V' W (by simp)
  linarith only [hd i,sa_chain E U Z i j k ij jk ki h1 h2 ((h U Z (by simp)).1 i),
    sa_chain E Z U i j k ij jk ki h2 h1 ((h Z U (by simp)).1 i),
    sa_chain E W V' i j k ij jk ki h3 h4 ((h W V' (by simp)).1 i),
    sa_chain E V' W i j k ij jk ki h4 h3 ((h V' W (by simp)).1 i)]
