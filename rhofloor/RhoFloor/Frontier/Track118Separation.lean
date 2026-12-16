module
public import RhoFloor.Frontier.Track118Search
public import RhoFloor.Frontier.Track116Diagonal

@[expose] public section
noncomputable section
namespace RhoFloor.Track118
open Finset Track112 Track116
open scoped Classical

abbrev Language := ∀ T : ℕ, Row T → Prop
abbrev Algorithm := ∀ T : ℕ, Row T → Bool
abbrev TableFamily := ∀ n : ℕ, Signal n
abbrev MixedClass := Oracle → ℕ → {n : ℕ} → Signal n → Prop

def Correct (sat : Language) (P : Algorithm) (T : ℕ) :=
  ∀ x, P T x = true ↔ sat T x

def Dense (sat : Language) (P : Algorithm) :=
  ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ t in Filter.atTop, ∃ T, t ≤ T ∧ T ≤ t^k ∧ ¬ Correct sat P T

def InP (poly : Algorithm → Prop) (sat : Language) :=
  ∃ P, poly P ∧ ∀ T, Correct sat P T

theorem scale_failure (sat : Language) (P : Algorithm) (B j : ℕ) (hb : 1 ≤ B) (hj : 1 ≤ j)
    (bad : ∀ᶠ n in Filter.atTop, ¬(Correct sat P (pad B n) ∧ Correct sat P (pad B n ^ j))) :
    Dense sat P := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 bad
  refine ⟨2*j,by omega,Filter.eventually_atTop.2 ⟨pad B (N+1),fun t ht => ?_⟩⟩
  obtain ⟨n,hn,lo,mid,hi⟩ := dense_spacing B j N t hb hj ht
  by_cases right : Correct sat P (pad B n)
  · exact ⟨_,lo.trans mid,hi,fun ok => hN n hn ⟨right,ok⟩⟩
  exact ⟨_,lo,mid.trans hi,right⟩

-- Compilation obligations at the two lengths, with the intermediate string
-- visible as actual inputs to the rejecting computation.
structure Compilation (W : MixedClass) (sat : Language) (P : Algorithm) (A : Oracle) (C : ℕ)
    (direct : Oracle → TableFamily → Prop) where
  B : ℕ
  j : ℕ
  base : 1 ≤ B
  power : 1 ≤ j
  h : ℕ → ℕ
  fits : ∀ᶠ n in Filter.atTop, h n+1 ≤ B*n*Nat.clog 2 (n+2) ∧ n+2 ≤ B*n
  read : ∀ n, Signal n → Row (h n+1)
  eval : ∀ n, Row (h n) → Row (h n+1)
  encodes : ∀ᶠ n in Filter.atTop, ∀ f : Signal n, W A (C*n) f → ∃ x, eval n x = read n f
  inner : ∀ n, Row (h n+1) → Row (pad B n)
  outer : ∀ n, ℕ → Row (h n+1) → Row (pad B n ^ j)
  semantics : ∀ᶠ n in Filter.atTop,
    (∀ y, sat _ (inner n y) ↔ ∃ x, eval n x = y) ∧
    ∀ k ≤ h n+1, ∀ x, sat _ (outer n k x) ↔
      ∃ y, agrees k x y ∧ P _ (inner n y) = false
  emit : TableFamily
  clock : direct A emit
  writes : ∀ᶠ n in Filter.atTop, read n (emit n) =
    searchBits (fun k x => P _ (outer n k x)) (h n+1)

def AllClocks (W : MixedClass) (direct : Oracle → TableFamily → Prop) (A : Oracle) (C : ℕ) :=
  ∀ f, direct A f → ∀ᶠ n in Filter.atTop, W A (C*n) (f n)

theorem two_lengths (W : MixedClass) (sat : Language) (P : Algorithm) (A : Oracle) (C : ℕ)
    (direct : Oracle → TableFamily → Prop) (c : Compilation W sat P A C direct)
    (containment : AllClocks W direct A C) : Dense sat P := by
  apply scale_failure sat P c.B c.j c.base c.power
  filter_upwards [containment c.emit c.clock,c.encodes,c.semantics,c.writes] with n cheap enc sem writes
  rintro ⟨h₁,h₂⟩
  have miss := nested_search (c.eval n) (fun y => P _ (c.inner n y))
    (fun k x => P _ (c.outer n k x)) (fun y => (h₁ _).trans (sem.1 y))
    (fun k hk x => (h₂ _).trans (sem.2 k hk x))
  rw [← writes] at miss
  exact miss (enc _ cheap)

theorem containment_separates (W : MixedClass) (sat : Language) (poly : Algorithm → Prop)
    (NP : Language → Prop) (member : NP sat) (direct : Oracle → TableFamily → Prop)
    (compile : ∀ P, poly P → ∀ A C, Nonempty (Compilation W sat P A C direct))
    (collapse : ∃ A C, AllClocks W direct A C) :
    (∀ P, poly P → Dense sat P) ∧ ¬ InP poly sat ∧ InP poly ≠ NP := by
  obtain ⟨A,C,h⟩ := collapse
  have bad (P) (p : poly P) := two_lengths W sat P A C direct (compile P p A C).some h
  have sep : ¬ InP poly sat := by
    rintro ⟨P,p,ok⟩
    obtain ⟨_,_,late⟩ := bad P p
    obtain ⟨_,_,_,_,wrong⟩ := late.exists
    exact wrong (ok _)
  exact ⟨bad,sep,fun eq => sep (eq.symm ▸ member)⟩

end RhoFloor.Track118
