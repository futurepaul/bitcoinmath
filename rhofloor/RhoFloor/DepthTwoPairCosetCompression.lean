module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.Tactic.LinearCombination

/-!
# Size-free pair collapse and cubic coset compression

Model. A *product program* has `s` multiplication sites. Each operand is an additive form of
the input, plus a linear combination of sites of strictly lower level, plus a constant offset.
Over `𝔽₂` this is the free-XOR product model of Track 119 and Seam 34A, where `s` counts
products. Multiplicative depth `≤ K` means every level is `< K`. A *translated pair* runs one
wiring twice, with arbitrary (different) offsets on every operand, input translations, a
common mask on the sites and side-specific input readouts and constants. Nothing below
bounds `s`.

Results (all kernel-checked here).

1. `DegLe`: finite-difference degree, closed under sums, shifts and products
   (`degLe_mul`), with a pair product rule (`degLe_pair_mul`).
2. `Program.trace_degLe`, `Program.pair_degLe`, `Program.pair_readout_degLe`: a site of level
   `l` has degree `≤ 2^(l+1)`; the two runs of a translated pair agree there up to degree
   `2^(l+1) - 1`; the pair difference of the readout has degree `≤ 2^K - 1`. Traces exist
   (`Program.exists_trace`).
3. `exists_isotropic`, `restrict_degLe_two`: a degree-`≤ 3` function on `𝔽₂ⁿ` has
   `k = ⌊√(2n)⌋` independent directions on which its cubic form vanishes, and it is quadratic on
   every coset of their span.
4. `coset_sum`, `depth_two_pair_compression`: for multiplicative depth `≤ 2` and **any** `s`,
   the exact pair statistic is a sum of `2^(n - ⌊√(2n)⌋)` quadratic coset sums. Each coset sum
   can be evaluated in polynomial time by Gaussian elimination; that algorithm and its running
   time are not formalized here. The resulting exponent `n - ⌊√(2n)⌋` does not depend
   on `s`. Seam 34A's depth-two pair bound `2s/3` beats `n` only for `s < 3n/2`, and every
   constant-rate local bound `γ·s` fails once `s ≥ n/γ`.
5. `prod_card_le_of_degLe`, `and_not_computed`: the same degree bound is an unconditional
   lower bound. No depth-`K` program with `2^K < n` computes `AND_n`, whatever its size.
   Hence the Williams transfer `E^NP ⊄ C` is already trivial for this class `C`. The
   compression does not reach unrestricted circuits, `TC⁰`, or any new lower bound.
-/

@[expose] public section

namespace RhoFloor.DepthTwoPairCosetCompression

open Finset

section Calculus

variable {G R : Type*} [AddCommGroup G] [CommRing R]

/-- Forward difference in direction `u`. -/
def Deriv (u : G) (f : G → R) : G → R := fun x => f (x + u) - f x

/-- Finite-difference degree at most `d`: every `d`-fold difference is constant. -/
def DegLe : ℕ → (G → R) → Prop
  | 0, f => ∀ x y, f x = f y
  | d + 1, f => ∀ u, DegLe d (Deriv u f)

theorem degLe_zero_iff (f : G → R) : DegLe 0 f ↔ ∀ x y, f x = f y := Iff.rfl

theorem degLe_succ_iff (d : ℕ) (f : G → R) : DegLe (d + 1) f ↔ ∀ u, DegLe d (Deriv u f) :=
  Iff.rfl

theorem degLe_const (d : ℕ) (c : R) : DegLe d (fun _ : G => c) := by
  induction d generalizing c with
  | zero => intro x y; rfl
  | succ d ih =>
    intro u
    have : Deriv u (fun _ : G => c) = fun _ => (0 : R) := by
      funext x; simp [Deriv]
    rw [this]; exact ih 0

theorem deriv_add (u : G) (f g : G → R) : Deriv u (f + g) = Deriv u f + Deriv u g := by
  funext x; simp only [Deriv, Pi.add_apply]; ring

theorem deriv_neg (u : G) (f : G → R) : Deriv u (-f) = -Deriv u f := by
  funext x; simp only [Deriv, Pi.neg_apply]; ring

theorem deriv_cmul (u : G) (c : R) (f : G → R) :
    Deriv u (fun x => c * f x) = fun x => c * Deriv u f x := by
  funext x; simp only [Deriv]; ring

theorem deriv_shift (u t : G) (f : G → R) :
    Deriv u (fun x => f (x + t)) = fun x => Deriv u f (x + t) := by
  funext x; simp only [Deriv, add_right_comm]

theorem degLe_add {d : ℕ} {f g : G → R} (hf : DegLe d f) (hg : DegLe d g) :
    DegLe d (f + g) := by
  induction d generalizing f g with
  | zero => intro x y; simp only [Pi.add_apply, hf x y, hg x y]
  | succ d ih => intro u; rw [deriv_add]; exact ih (hf u) (hg u)

theorem degLe_neg {d : ℕ} {f : G → R} (hf : DegLe d f) : DegLe d (-f) := by
  induction d generalizing f with
  | zero => intro x y; simp only [Pi.neg_apply, hf x y]
  | succ d ih => intro u; rw [deriv_neg]; exact ih (hf u)

theorem degLe_sub {d : ℕ} {f g : G → R} (hf : DegLe d f) (hg : DegLe d g) :
    DegLe d (f - g) := by
  rw [sub_eq_add_neg]; exact degLe_add hf (degLe_neg hg)

theorem degLe_cmul {d : ℕ} (c : R) {f : G → R} (hf : DegLe d f) :
    DegLe d (fun x => c * f x) := by
  induction d generalizing f with
  | zero => intro x y; simp only [hf x y]
  | succ d ih => intro u; rw [deriv_cmul]; exact ih (hf u)

theorem degLe_shift {d : ℕ} (t : G) {f : G → R} (hf : DegLe d f) :
    DegLe d (fun x => f (x + t)) := by
  induction d generalizing f with
  | zero => intro x y; exact hf _ _
  | succ d ih => intro u; rw [deriv_shift]; exact ih (hf u)

theorem degLe_succ_of_degLe {d : ℕ} {f : G → R} (hf : DegLe d f) : DegLe (d + 1) f := by
  induction d generalizing f with
  | zero =>
    intro u
    have : Deriv u f = fun _ => (0 : R) := by
      funext x; simp [Deriv, hf (x + u) x]
    rw [this]; exact degLe_const 0 0
  | succ d ih => intro u; exact ih (hf u)

theorem degLe_mono {d e : ℕ} (hde : d ≤ e) {f : G → R} (hf : DegLe d f) : DegLe e f := by
  induction hde with
  | refl => exact hf
  | step _ ih => exact degLe_succ_of_degLe ih

theorem degLe_sum {d : ℕ} {ι : Type*} (s : Finset ι) {F : ι → G → R}
    (hF : ∀ i ∈ s, DegLe d (F i)) : DegLe d (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using degLe_const d (0 : R)
  | insert a s ha ih =>
    have h1 := hF a (mem_insert_self a s)
    have h2 := ih fun i hi => hF i (mem_insert_of_mem hi)
    have : (fun x => ∑ i ∈ insert a s, F i x) = F a + fun x => ∑ i ∈ s, F i x := by
      funext x; simp [sum_insert ha]
    rw [this]; exact degLe_add h1 h2

/-- An additive map has degree at most one. -/
theorem degLe_one_addHom (L : G →+ R) : DegLe 1 (fun x => L x) := by
  intro u
  have : Deriv u (fun x => L x) = fun _ => L u := by
    funext x; simp [Deriv]
  rw [this]; exact degLe_const 0 _

theorem degLe_zero_eq {f : G → R} (hf : DegLe 0 f) : f = fun _ => f 0 := by
  funext x; exact hf x 0

theorem deriv_mul (u : G) (f g : G → R) :
    Deriv u (f * g) = fun x => Deriv u f x * g (x + u) + f x * Deriv u g x := by
  funext x; simp only [Deriv, Pi.mul_apply]; ring

/-- Degree is subadditive under products. -/
theorem degLe_mul {a b : ℕ} {f g : G → R} (hf : DegLe a f) (hg : DegLe b g) :
    DegLe (a + b) (f * g) := by
  induction h : a + b using Nat.strong_induction_on generalizing a b f g with
  | _ N ih =>
    subst h
    rcases a with _ | a
    · rw [degLe_zero_eq hf]
      have : ((fun _ => f 0) * g : G → R) = fun x => f 0 * g x := rfl
      rw [this, zero_add]; exact degLe_cmul _ hg
    rcases b with _ | b
    · rw [degLe_zero_eq hg]
      have : (f * fun _ => g 0 : G → R) = fun x => g 0 * f x := by
        funext x; simp [mul_comm]
      rw [this, add_zero]; exact degLe_cmul _ hf
    rw [show a + 1 + (b + 1) = (a + b + 1) + 1 by ring]
    intro u
    rw [deriv_mul]
    have e1 : DegLe (a + (b + 1)) (fun x => Deriv u f x * g (x + u)) :=
      ih (a + (b + 1)) (by omega) (hf u) (degLe_shift u hg) rfl
    have e2 : DegLe (a + 1 + b) (fun x => f x * Deriv u g x) :=
      ih (a + 1 + b) (by omega) hf (hg u) rfl
    have e1' : DegLe (a + b + 1) (fun x => Deriv u f x * g (x + u)) := by
      rwa [show a + (b + 1) = a + b + 1 by ring] at e1
    have e2' : DegLe (a + b + 1) (fun x => f x * Deriv u g x) := by
      rwa [show a + 1 + b = a + b + 1 by ring] at e2
    exact degLe_add e1' e2'

/-- **Pair product rule.** If two operand pairs agree up to lower degree, so do their
products, with one degree to spare. -/
theorem degLe_pair_mul {a b : ℕ} {U U' V V' : G → R}
    (hU : DegLe (a + 1) U) (hV' : DegLe (b + 1) V')
    (hdU : DegLe a (U' - U)) (hdV : DegLe b (V' - V)) :
    DegLe (a + b + 1) (U' * V' - U * V) := by
  have e : U' * V' - U * V = (U' - U) * V' + U * (V' - V) := by ring
  rw [e]
  have h1 := degLe_mul hdU hV'
  have h2 := degLe_mul hU hdV
  rw [show a + (b + 1) = a + b + 1 by ring] at h1
  rw [show a + 1 + b = a + b + 1 by ring] at h2
  exact degLe_add h1 h2

/-- A translation lowers degree: `f(x+t) - f(x)` has degree one less. -/
theorem degLe_translate {d : ℕ} {f : G → R} (hf : DegLe (d + 1) f) (t : G) :
    DegLe d (fun x => f (x + t) - f x) := hf t

end Calculus

section Programs

variable {G R : Type*} [AddCommGroup G] [CommRing R] {s : ℕ}

/-- A product program with `s` multiplication sites (the free-linear-combination model;
over `ZMod 2` this is the free-XOR product model). Each operand is an additive form of the
input plus a linear combination of sites of strictly lower level. Constant offsets are
supplied separately, so a pair may change every constant. Multiplicative depth `≤ K` means
`lev i < K` for every site. No bound on `s` is assumed anywhere. -/
structure Program (G R : Type*) [AddCommGroup G] [CommRing R] (s : ℕ) where
  lev : Fin s → ℕ
  inA : Fin s → G →+ R
  gA : Fin s → Fin s → R
  inB : Fin s → G →+ R
  gB : Fin s → Fin s → R
  wfA : ∀ i j, gA i j ≠ 0 → lev j < lev i
  wfB : ∀ i j, gB i j ≠ 0 → lev j < lev i

namespace Program

variable (P : Program G R s)

/-- First operand of site `i` under offsets `a`, input `x` and site values `z`. -/
def opA (a : Fin s → R) (x : G) (z : Fin s → R) (i : Fin s) : R :=
  P.inA i x + ∑ j, P.gA i j * z j + a i

/-- Second operand of site `i`. -/
def opB (b : Fin s → R) (x : G) (z : Fin s → R) (i : Fin s) : R :=
  P.inB i x + ∑ j, P.gB i j * z j + b i

/-- One synchronous update of every site. -/
def step (a b : Fin s → R) (x : G) (z : Fin s → R) : Fin s → R :=
  fun i => P.opA a x z i * P.opB b x z i

/-- `z` is a trace of the program on input `x` with offsets `a, b`: a fixed point of `step`. -/
def IsTrace (a b : Fin s → R) (x : G) (z : Fin s → R) : Prop :=
  ∀ i, z i = P.step a b x z i

theorem opA_congr (a : Fin s → R) (x : G) {z z' : Fin s → R} (i : Fin s)
    (h : ∀ j, P.lev j < P.lev i → z j = z' j) : P.opA a x z i = P.opA a x z' i := by
  unfold opA
  congr 2
  refine sum_congr rfl fun j _ => ?_
  by_cases hg : P.gA i j = 0
  · simp [hg]
  · rw [h j (P.wfA i j hg)]

theorem opB_congr (b : Fin s → R) (x : G) {z z' : Fin s → R} (i : Fin s)
    (h : ∀ j, P.lev j < P.lev i → z j = z' j) : P.opB b x z i = P.opB b x z' i := by
  unfold opB
  congr 2
  refine sum_congr rfl fun j _ => ?_
  by_cases hg : P.gB i j = 0
  · simp [hg]
  · rw [h j (P.wfB i j hg)]

/-- Iterated synchronous updates from zero. -/
def iter (a b : Fin s → R) (x : G) : ℕ → Fin s → R
  | 0 => 0
  | t + 1 => P.step a b x (iter a b x t)

theorem iter_stable (a b : Fin s → R) (x : G) :
    ∀ t i, P.lev i < t → P.iter a b x (t + 1) i = P.iter a b x t i := by
  intro t
  induction t with
  | zero => intro i h; omega
  | succ t ih =>
    intro i hi
    show P.step a b x (P.iter a b x (t + 1)) i = P.step a b x (P.iter a b x t) i
    have hz : ∀ j, P.lev j < P.lev i → P.iter a b x (t + 1) j = P.iter a b x t j :=
      fun j hj => ih j (by omega)
    unfold step
    rw [P.opA_congr a x i hz, P.opB_congr b x i hz]

/-- Every program has a trace on every input (so nothing below is vacuous). -/
theorem exists_trace (a b : Fin s → R) (x : G) : ∃ z, P.IsTrace a b x z := by
  refine ⟨P.iter a b x (univ.sup P.lev + 1), fun i => ?_⟩
  have hi : P.lev i < univ.sup P.lev + 1 :=
    Nat.lt_succ_of_le (le_sup (f := P.lev) (mem_univ i))
  rw [← P.iter_stable a b x _ i hi]
  rfl

/-- Canonical evaluation. -/
noncomputable def eval (a b : Fin s → R) (x : G) : Fin s → R :=
  Classical.choose (P.exists_trace a b x)

theorem eval_isTrace (a b : Fin s → R) (x : G) : P.IsTrace a b x (P.eval a b x) :=
  Classical.choose_spec (P.exists_trace a b x)

theorem opA_degLe {a : Fin s → R} {t : G} {Z : G → Fin s → R} (i : Fin s)
    (hZ : ∀ j, P.lev j < P.lev i → DegLe (2 ^ (P.lev j + 1)) (fun x => Z x j)) :
    DegLe (2 ^ P.lev i) (fun x => P.opA a (x + t) (Z x) i) := by
  have h1 : DegLe (2 ^ P.lev i) (fun x => P.inA i (x + t)) :=
    degLe_mono Nat.one_le_two_pow (degLe_shift t (degLe_one_addHom (P.inA i)))
  have h2 : DegLe (2 ^ P.lev i) (fun x => ∑ j, P.gA i j * Z x j) := by
    refine degLe_sum univ fun j _ => ?_
    by_cases hg : P.gA i j = 0
    · simpa [hg] using degLe_const (G := G) (2 ^ P.lev i) (0 : R)
    · have hl := P.wfA i j hg
      exact degLe_cmul _ (degLe_mono (Nat.pow_le_pow_right (by norm_num) hl) (hZ j hl))
  exact degLe_add (degLe_add h1 h2) (degLe_const _ _)

theorem opB_degLe {b : Fin s → R} {t : G} {Z : G → Fin s → R} (i : Fin s)
    (hZ : ∀ j, P.lev j < P.lev i → DegLe (2 ^ (P.lev j + 1)) (fun x => Z x j)) :
    DegLe (2 ^ P.lev i) (fun x => P.opB b (x + t) (Z x) i) := by
  have h1 : DegLe (2 ^ P.lev i) (fun x => P.inB i (x + t)) :=
    degLe_mono Nat.one_le_two_pow (degLe_shift t (degLe_one_addHom (P.inB i)))
  have h2 : DegLe (2 ^ P.lev i) (fun x => ∑ j, P.gB i j * Z x j) := by
    refine degLe_sum univ fun j _ => ?_
    by_cases hg : P.gB i j = 0
    · simpa [hg] using degLe_const (G := G) (2 ^ P.lev i) (0 : R)
    · have hl := P.wfB i j hg
      exact degLe_cmul _ (degLe_mono (Nat.pow_le_pow_right (by norm_num) hl) (hZ j hl))
  exact degLe_add (degLe_add h1 h2) (degLe_const _ _)

/-- **Single degree bound.** A site of level `l` has degree at most `2^(l+1)`, whatever `s`. -/
theorem trace_degLe {a b : Fin s → R} {t : G} {Z : G → Fin s → R}
    (hZ : ∀ x, P.IsTrace a b (x + t) (Z x)) (i : Fin s) :
    DegLe (2 ^ (P.lev i + 1)) (fun x => Z x i) := by
  induction h : P.lev i using Nat.strong_induction_on generalizing i with
  | _ L ih =>
    have hA := P.opA_degLe (a := a) (t := t) (Z := Z) i fun j hj => ih _ (h ▸ hj) j rfl
    have hB := P.opB_degLe (b := b) (t := t) (Z := Z) i fun j hj => ih _ (h ▸ hj) j rfl
    rw [h] at hA hB
    have e : (fun x => Z x i) =
        (fun x => P.opA a (x + t) (Z x) i) * (fun x => P.opB b (x + t) (Z x) i) := by
      funext x; exact hZ x i
    rw [e, pow_succ, mul_two]
    exact degLe_mul hA hB

theorem two_pow_sub_one_le {l L : ℕ} (h : l + 1 ≤ L) : 2 ^ (l + 1) - 1 ≤ 2 ^ L - 1 :=
  Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) h) 1

/-- **Size-free pair collapse at each site.** Two runs of the same wiring, with arbitrary
(possibly different) constant offsets and arbitrary input translations, agree at a site of
level `l` up to degree `2^(l+1) - 1`. -/
theorem pair_degLe {a b a' b' : Fin s → R} {t t' : G} {Z Z' : G → Fin s → R}
    (hZ : ∀ x, P.IsTrace a b (x + t) (Z x)) (hZ' : ∀ x, P.IsTrace a' b' (x + t') (Z' x))
    (i : Fin s) : DegLe (2 ^ (P.lev i + 1) - 1) (fun x => Z' x i - Z x i) := by
  induction h : P.lev i using Nat.strong_induction_on generalizing i with
  | _ L ih =>
    have hp : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    have hA := P.opA_degLe (a := a) (t := t) (Z := Z) i fun j _ => P.trace_degLe hZ j
    have hB' := P.opB_degLe (b := b') (t := t') (Z := Z') i fun j _ => P.trace_degLe hZ' j
    rw [h] at hA hB'
    -- the operand differences have degree `2^L - 1`
    have dA : DegLe (2 ^ L - 1)
        ((fun x => P.opA a' (x + t') (Z' x) i) - fun x => P.opA a (x + t) (Z x) i) := by
      have e : ((fun x => P.opA a' (x + t') (Z' x) i) - fun x => P.opA a (x + t) (Z x) i) =
          (fun x => ∑ j, P.gA i j * (Z' x j - Z x j)) +
            fun _ => P.inA i t' - P.inA i t + (a' i - a i) := by
        funext x
        simp only [opA, Pi.sub_apply, Pi.add_apply, map_add, mul_sub, sum_sub_distrib]
        ring
      rw [e]
      refine degLe_add (degLe_sum univ fun j _ => ?_) (degLe_const _ _)
      by_cases hg : P.gA i j = 0
      · simpa [hg] using degLe_const (G := G) (2 ^ L - 1) (0 : R)
      · have hl := P.wfA i j hg
        rw [h] at hl
        exact degLe_cmul _ (degLe_mono (two_pow_sub_one_le hl) (ih _ hl j rfl))
    have dB : DegLe (2 ^ L - 1)
        ((fun x => P.opB b' (x + t') (Z' x) i) - fun x => P.opB b (x + t) (Z x) i) := by
      have e : ((fun x => P.opB b' (x + t') (Z' x) i) - fun x => P.opB b (x + t) (Z x) i) =
          (fun x => ∑ j, P.gB i j * (Z' x j - Z x j)) +
            fun _ => P.inB i t' - P.inB i t + (b' i - b i) := by
        funext x
        simp only [opB, Pi.sub_apply, Pi.add_apply, map_add, mul_sub, sum_sub_distrib]
        ring
      rw [e]
      refine degLe_add (degLe_sum univ fun j _ => ?_) (degLe_const _ _)
      by_cases hg : P.gB i j = 0
      · simpa [hg] using degLe_const (G := G) (2 ^ L - 1) (0 : R)
      · have hl := P.wfB i j hg
        rw [h] at hl
        exact degLe_cmul _ (degLe_mono (two_pow_sub_one_le hl) (ih _ hl j rfl))
    have hA1 : DegLe (2 ^ L - 1 + 1) (fun x => P.opA a (x + t) (Z x) i) := by
      rwa [Nat.sub_add_cancel hp]
    have hB1 : DegLe (2 ^ L - 1 + 1) (fun x => P.opB b' (x + t') (Z' x) i) := by
      rwa [Nat.sub_add_cancel hp]
    have key := degLe_pair_mul hA1 hB1 dA dB
    have e : (fun x => Z' x i - Z x i) =
        (fun x => P.opA a' (x + t') (Z' x) i) * (fun x => P.opB b' (x + t') (Z' x) i) -
          (fun x => P.opA a (x + t) (Z x) i) * (fun x => P.opB b (x + t) (Z x) i) := by
      funext x
      simp only [Pi.sub_apply, Pi.mul_apply]
      rw [hZ' x i, hZ x i]
      rfl
    rw [e]
    have hpow : 2 ^ L - 1 + (2 ^ L - 1) + 1 = 2 ^ (L + 1) - 1 := by
      rw [pow_succ]; omega
    rwa [hpow] at key

/-- Affine readout: a common mask `ρ` on the sites, plus a side-specific additive form of
the side's own input and a side-specific constant. -/
def readout (ρ : Fin s → R) (lam₀ : G →+ R) (c : R) (x : G) (z : Fin s → R) : R :=
  ∑ j, ρ j * z j + lam₀ x + c

/-- **Size-free pair collapse (headline, general ring).** For multiplicative depth `≤ K`
(`K ≥ 1`), every translated pair with arbitrary constant changes and a common site mask has
a difference of degree `≤ 2^K - 1`, for every number `s` of products. -/
theorem pair_readout_degLe {K : ℕ} (hK : 1 ≤ K) (hlev : ∀ i, P.lev i < K)
    {a b a' b' : Fin s → R} {t t' : G} {Z Z' : G → Fin s → R}
    (hZ : ∀ x, P.IsTrace a b (x + t) (Z x)) (hZ' : ∀ x, P.IsTrace a' b' (x + t') (Z' x))
    (ρ : Fin s → R) (lam₀ lam₁ : G →+ R) (c c' : R) :
    DegLe (2 ^ K - 1)
      (fun x => readout ρ lam₁ c' (x + t') (Z' x) - readout ρ lam₀ c (x + t) (Z x)) := by
  have hK1 : 1 ≤ 2 ^ K - 1 := by
    have : 2 ≤ 2 ^ K := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
    omega
  have e : (fun x => readout ρ lam₁ c' (x + t') (Z' x) - readout ρ lam₀ c (x + t) (Z x)) =
      ((fun x => ∑ j, ρ j * (Z' x j - Z x j)) +
        ((fun x => lam₁ (x + t')) - fun x => lam₀ (x + t))) + fun _ => c' - c := by
    funext x
    simp only [readout, Pi.add_apply, Pi.sub_apply, mul_sub, sum_sub_distrib]
    ring
  rw [e]
  refine degLe_add (degLe_add ?_ ?_) (degLe_const _ _)
  · refine degLe_sum univ fun j _ => degLe_cmul _ ?_
    exact degLe_mono (two_pow_sub_one_le (hlev j)) (P.pair_degLe hZ hZ' j)
  · exact degLe_mono hK1 (degLe_sub (degLe_shift t' (degLe_one_addHom lam₁))
      (degLe_shift t (degLe_one_addHom lam₀)))

/-- The single readout has degree `≤ 2^K`. -/
theorem readout_degLe {K : ℕ} (hlev : ∀ i, P.lev i < K) {a b : Fin s → R} {t : G}
    {Z : G → Fin s → R} (hZ : ∀ x, P.IsTrace a b (x + t) (Z x))
    (ρ : Fin s → R) (lam₀ : G →+ R) (c : R) :
    DegLe (2 ^ K) (fun x => readout ρ lam₀ c (x + t) (Z x)) := by
  refine degLe_add (degLe_add ?_ ?_) (degLe_const _ _)
  · refine degLe_sum univ fun j _ => degLe_cmul _ ?_
    exact degLe_mono (Nat.pow_le_pow_right (by norm_num) (hlev j)) (P.trace_degLe hZ j)
  · exact degLe_mono Nat.one_le_two_pow (degLe_shift t (degLe_one_addHom lam₀))

end Program

end Programs

section Symmetry

variable {G R : Type*} [AddCommGroup G] [CommRing R]

theorem deriv_comm (u v : G) (f : G → R) : Deriv u (Deriv v f) = Deriv v (Deriv u f) := by
  funext x
  simp only [Deriv, add_right_comm x u v]
  ring

theorem deriv_add_dir (u u' : G) (g : G → R) (x : G) :
    Deriv (u + u') g x = Deriv u g (x + u') + Deriv u' g x := by
  simp only [Deriv, add_assoc, add_comm u' u]
  ring

/-- Differences of a degree-one function are constant and additive in the direction. -/
theorem deriv_additive_of_degLe_one {g : G → R} (hg : DegLe 1 g) (u u' x : G) :
    Deriv (u + u') g x = Deriv u g x + Deriv u' g x := by
  rw [deriv_add_dir, hg u (x + u') x]

end Symmetry

section Cubic

/-- The Boolean cube `𝔽₂ⁿ`. -/
abbrev Cube (n : ℕ) := Fin n → ZMod 2

variable {n : ℕ}

theorem cube_add_self (u : Cube n) : u + u = 0 := by
  funext i; exact CharTwo.add_self_eq_zero (u i)

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := CharTwo.add_self_eq_zero a

/-- In characteristic two a repeated difference vanishes. -/
theorem deriv_deriv_self (u : Cube n) (h : Cube n → ZMod 2) : Deriv u (Deriv u h) = 0 := by
  funext x
  simp only [Deriv, Pi.zero_apply, add_assoc, cube_add_self, add_zero]
  linear_combination zmod2_add_self (h x - h (x + u))

/-- The cubic form of `f`: the third difference at the origin. -/
def tri (f : Cube n → ZMod 2) (u v w : Cube n) : ZMod 2 :=
  Deriv w (Deriv v (Deriv u f)) 0

theorem tri_swap12 (f : Cube n → ZMod 2) (u v w : Cube n) : tri f u v w = tri f v u w := by
  simp only [tri, deriv_comm v u]

theorem tri_swap23 (f : Cube n → ZMod 2) (u v w : Cube n) : tri f u v w = tri f u w v := by
  simp only [tri, deriv_comm w v]

theorem tri_self12 (f : Cube n → ZMod 2) (u w : Cube n) : tri f u u w = 0 := by
  simp only [tri, deriv_deriv_self]
  simp [Deriv]

theorem tri_self23 (f : Cube n → ZMod 2) (u v : Cube n) : tri f u v v = 0 := by
  simp only [tri, deriv_deriv_self, Pi.zero_apply]

theorem tri_self13 (f : Cube n → ZMod 2) (u v : Cube n) : tri f u v u = 0 := by
  rw [tri_swap23, tri_self12]

/-- For a cubic, every third difference equals the cubic form, at every point. -/
theorem deriv3_eq_tri {f : Cube n → ZMod 2} (hf : DegLe 3 f) (u v w x : Cube n) :
    Deriv w (Deriv v (Deriv u f)) x = tri f u v w :=
  hf u v w x 0

theorem tri_add3 {f : Cube n → ZMod 2} (hf : DegLe 3 f) (u v w w' : Cube n) :
    tri f u v (w + w') = tri f u v w + tri f u v w' :=
  deriv_additive_of_degLe_one (hf u v) w w' 0

theorem tri_add2 {f : Cube n → ZMod 2} (hf : DegLe 3 f) (u v v' w : Cube n) :
    tri f u (v + v') w = tri f u v w + tri f u v' w := by
  rw [tri_swap23, tri_add3 hf, tri_swap23 f u w v, tri_swap23 f u w v']

theorem tri_add1 {f : Cube n → ZMod 2} (hf : DegLe 3 f) (u u' v w : Cube n) :
    tri f (u + u') v w = tri f u v w + tri f u' v w := by
  rw [tri_swap12, tri_add2 hf, tri_swap12 f v u, tri_swap12 f v u']

/-- An additive `𝔽₂`-valued map vanishing on a family vanishes on its span. -/
theorem additive_vanish {k : ℕ} (A : Cube n → ZMod 2) (hA : ∀ x y, A (x + y) = A x + A y)
    (v : Fin k → Cube n) (hv : ∀ i, A (v i) = 0) (c : Fin k → ZMod 2) :
    A (∑ i, c i • v i) = 0 := by
  have h0 : A 0 = 0 := by
    have := hA 0 0
    rw [add_zero] at this
    linear_combination -this
  refine Finset.sum_induction _ (fun x => A x = 0) (fun x y hx hy => ?_) h0 fun i _ => ?_
  · rw [hA, hx, hy, add_zero]
  · have hc : c i = 0 ∨ c i = 1 := by
      generalize c i = a; revert a; decide
    rcases hc with hc | hc
    · rw [hc, zero_smul, h0]
    · rw [hc, one_smul, hv i]

/-- The cubic form vanishes on the span of a family on which it vanishes. -/
theorem tri_span_vanish {f : Cube n → ZMod 2} (hf : DegLe 3 f) {k : ℕ} (v : Fin k → Cube n)
    (hv : ∀ i j l, tri f (v i) (v j) (v l) = 0) (c₁ c₂ c₃ : Fin k → ZMod 2) :
    tri f (∑ i, c₁ i • v i) (∑ i, c₂ i • v i) (∑ i, c₃ i • v i) = 0 := by
  have s3 : ∀ i j, tri f (v i) (v j) (∑ l, c₃ l • v l) = 0 := fun i j =>
    additive_vanish (tri f (v i) (v j)) (tri_add3 hf _ _) v (hv i j) c₃
  have s2 : ∀ i, tri f (v i) (∑ l, c₂ l • v l) (∑ l, c₃ l • v l) = 0 := fun i =>
    additive_vanish (fun y => tri f (v i) y (∑ l, c₃ l • v l))
      (fun y y' => tri_add2 hf _ _ _ _) v (s3 i) c₂
  exact additive_vanish (fun x => tri f x (∑ l, c₂ l • v l) (∑ l, c₃ l • v l))
    (fun x x' => tri_add1 hf _ _ _ _) v s2 c₁

/-- The linear span map of a family. -/
def spanMap {k : ℕ} (v : Fin k → Cube n) (c : Fin k → ZMod 2) : Cube n := ∑ i, c i • v i

theorem spanMap_add {k : ℕ} (v : Fin k → Cube n) (c c' : Fin k → ZMod 2) :
    spanMap v (c + c') = spanMap v c + spanMap v c' := by
  simp only [spanMap, Pi.add_apply, add_smul, sum_add_distrib]

theorem deriv_restrict {k : ℕ} (v : Fin k → Cube n) (a : Cube n) (h : Cube n → ZMod 2)
    (u : Fin k → ZMod 2) :
    Deriv u (fun c => h (a + spanMap v c)) = fun c => Deriv (spanMap v u) h (a + spanMap v c) := by
  funext c
  simp only [Deriv, spanMap_add, add_assoc]

/-- **Cosets of an isotropic family are quadratic.** If the cubic form of a degree-`≤ 3`
function vanishes on a family, the function has degree `≤ 2` on every coset of its span. -/
theorem restrict_degLe_two {f : Cube n → ZMod 2} (hf : DegLe 3 f) {k : ℕ} (v : Fin k → Cube n)
    (hv : ∀ i j l, tri f (v i) (v j) (v l) = 0) (a : Cube n) :
    DegLe 2 (fun c : Fin k → ZMod 2 => f (a + spanMap v c)) := by
  intro u w x y
  have h3 : ∀ e c, Deriv e (Deriv w (Deriv u (fun c => f (a + spanMap v c)))) c = 0 := by
    intro e c
    simp only [deriv_restrict]
    rw [deriv3_eq_tri hf]
    exact tri_span_vanish hf v hv u w e
  have := h3 (x - y) y
  simp only [Deriv, add_sub_cancel] at this
  exact (sub_eq_zero.mp this)

/-- The constraint map used by the greedy step: `w ↦ (tri f (v i) (v j) w)_{i<j}`. -/
noncomputable def constraintMap {f : Cube n → ZMod 2} (hf : DegLe 3 f) {k : ℕ}
    (v : Fin k → Cube n) : Cube n →ₗ[ZMod 2] ((Σ j : Fin k, Fin j) → ZMod 2) :=
  LinearMap.pi fun p =>
    AddMonoidHom.toZModLinearMap 2
      { toFun := fun w => tri f (v ⟨p.2.1, lt_trans p.2.2 p.1.2⟩) (v p.1) w
        map_zero' := by
          have := tri_add3 hf (v ⟨p.2.1, lt_trans p.2.2 p.1.2⟩) (v p.1) 0 0
          rw [add_zero] at this
          linear_combination -this
        map_add' := fun w w' => tri_add3 hf _ _ w w' }

theorem constraintMap_apply {f : Cube n → ZMod 2} (hf : DegLe 3 f) {k : ℕ}
    (v : Fin k → Cube n) (w : Cube n) (j : Fin k) (i : Fin k) (hij : i.1 < j.1) :
    constraintMap hf v w ⟨j, ⟨i.1, hij⟩⟩ = tri f (v i) (v j) w := rfl

theorem card_pairs (k : ℕ) : Fintype.card (Σ j : Fin k, Fin j) * 2 = k * (k - 1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j => j) k, sum_range_id_mul_two]

/-- **Greedy isotropic family.** For every `k` with `k² ≤ 2n` a degree-`≤ 3` function has
`k` linearly independent directions on which its cubic form vanishes identically. -/
theorem exists_isotropic {f : Cube n → ZMod 2} (hf : DegLe 3 f) :
    ∀ k, k * k ≤ 2 * n → ∃ v : Fin k → Cube n,
      LinearIndependent (ZMod 2) v ∧ ∀ i j l, tri f (v i) (v j) (v l) = 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨Fin.elim0, linearIndependent_empty_type, fun i => i.elim0⟩
  | succ k ih =>
    intro hk
    obtain ⟨v, hli, hv⟩ := ih (by nlinarith)
    set Ψ := constraintMap hf v
    set Sp := Submodule.span (ZMod 2) (Set.range v)
    have hnot : ¬ (LinearMap.ker Ψ ≤ Sp) := by
      intro hle
      have h1 := LinearMap.finrank_range_add_finrank_ker Ψ
      have h2 : Module.finrank (ZMod 2) (LinearMap.range Ψ) ≤ Fintype.card (Σ j : Fin k, Fin j) := by
        calc Module.finrank (ZMod 2) (LinearMap.range Ψ)
            ≤ Module.finrank (ZMod 2) ((Σ j : Fin k, Fin j) → ZMod 2) := Submodule.finrank_le _
          _ = _ := Module.finrank_fintype_fun_eq_card (ZMod 2)
      have h3 : Module.finrank (ZMod 2) (LinearMap.ker Ψ) ≤ k := by
        calc Module.finrank (ZMod 2) (LinearMap.ker Ψ) ≤ Module.finrank (ZMod 2) Sp :=
              Submodule.finrank_mono hle
          _ = k := by rw [finrank_span_eq_card hli, Fintype.card_fin]
      have h4 : Module.finrank (ZMod 2) (Cube n) = n := Module.finrank_fin_fun (ZMod 2)
      have h5 := card_pairs k
      rcases k with _ | k
      · omega
      · simp only [Nat.add_sub_cancel] at h5
        nlinarith
    obtain ⟨w, hwk, hws⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
    have hker : ∀ (j : Fin k) (i : Fin k), i < j → tri f (v i) (v j) w = 0 := by
      intro j i hij
      have := congrFun (LinearMap.mem_ker.mp hwk) ⟨j, ⟨i.1, hij⟩⟩
      rw [constraintMap_apply] at this
      exact this
    have hvw : ∀ i j : Fin k, tri f (v i) (v j) w = 0 := by
      intro i j
      rcases lt_trichotomy i j with h | h | h
      · exact hker j i h
      · subst h; exact tri_self12 f _ _
      · rw [tri_swap12]; exact hker i j h
    refine ⟨Fin.snoc (α := fun _ => Cube n) v w, hli.finSnoc hws, ?_⟩
    intro i j l
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact tri_self12 f _ _
      | cast j =>
        induction l using Fin.lastCases with
        | last => simp only [Fin.snoc_last]; exact tri_self13 f _ _
        | cast l =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          rw [tri_swap12, tri_swap23]; exact hvw j l
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        induction l using Fin.lastCases with
        | last => simp only [Fin.snoc_last]; exact tri_self23 f _ _
        | cast l =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          rw [tri_swap23]; exact hvw i l
      | cast j =>
        induction l using Fin.lastCases with
        | last => simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact hvw i j
        | cast l => simp only [Fin.snoc_castSucc]; exact hv i j l

end Cubic

section Compression

variable {n : ℕ}

open Classical in
/-- **Coset decomposition.** For an independent family of `k` directions there is a complement
of dimension `n - k`, and every sum over the cube splits into `2^(n-k)` coset sums of length
`2^k`. -/
theorem coset_sum {k : ℕ} (v : Fin k → Cube n) (hv : LinearIndependent (ZMod 2) v) :
    ∃ C : Submodule (ZMod 2) (Cube n), Module.finrank (ZMod 2) C + k = n ∧
      ∀ F : Cube n → ℤ, ∑ x, F x = ∑ a : C, ∑ c : Fin k → ZMod 2, F (a + spanMap v c) := by
  set Sp := Submodule.span (ZMod 2) (Set.range v)
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl Sp
  refine ⟨C, ?_, fun F => ?_⟩
  · have h1 := Submodule.finrank_add_eq_of_isCompl hC.symm
    rw [finrank_span_eq_card hv, Fintype.card_fin, Module.finrank_fin_fun] at h1
    exact h1
  · let e := Submodule.prodEquivOfIsCompl C Sp hC.symm
    have he : ∀ p : C × Sp, e p = (p.1 : Cube n) + p.2 := fun p => rfl
    have step1 : ∑ x, F x = ∑ p : C × Sp, F (e p) :=
      (Equiv.sum_comp e.toEquiv F).symm
    rw [step1, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    have hmem : ∀ c : Fin k → ZMod 2, spanMap v c ∈ Sp := fun c =>
      Submodule.mem_span_range_iff_exists_fun (ZMod 2) |>.mpr ⟨c, rfl⟩
    let ψ : (Fin k → ZMod 2) → Sp := fun c => ⟨spanMap v c, hmem c⟩
    have hψ : Function.Bijective ψ := by
      constructor
      · intro c c' hcc
        have h0 : ∑ i, (c i - c' i) • v i = 0 := by
          have := congrArg Subtype.val hcc
          simp only [ψ, spanMap] at this
          simp only [sub_smul, sum_sub_distrib, this, sub_self]
        have := Fintype.linearIndependent_iff.mp hv _ h0
        funext i; exact sub_eq_zero.mp (this i)
      · intro y
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp y.2
        exact ⟨c, Subtype.ext hc⟩
    symm
    exact Fintype.sum_bijective ψ hψ _ _ fun c => by simp only [he, ψ]

/-- The disagreement function of a translated pair of runs of one program (common site
mask, arbitrary constant changes, side-specific input readouts and constants). -/
noncomputable def pairDiff {s : ℕ} (P : Program (Cube n) (ZMod 2) s)
    (a b a' b' : Fin s → ZMod 2) (t t' : Cube n) (ρ : Fin s → ZMod 2)
    (lam₀ lam₁ : Cube n →+ ZMod 2) (c c' : ZMod 2) (x : Cube n) : ZMod 2 :=
  Program.readout ρ lam₁ c' (x + t') (P.eval a' b' (x + t')) -
    Program.readout ρ lam₀ c (x + t) (P.eval a b (x + t))

theorem pairDiff_degLe {s K : ℕ} (P : Program (Cube n) (ZMod 2) s) (hK : 1 ≤ K)
    (hlev : ∀ i, P.lev i < K) (a b a' b' : Fin s → ZMod 2) (t t' : Cube n)
    (ρ : Fin s → ZMod 2) (lam₀ lam₁ : Cube n →+ ZMod 2) (c c' : ZMod 2) :
    DegLe (2 ^ K - 1) (pairDiff P a b a' b' t t' ρ lam₀ lam₁ c c') :=
  P.pair_readout_degLe hK hlev (fun x => P.eval_isTrace a b (x + t))
    (fun x => P.eval_isTrace a' b' (x + t')) ρ lam₀ lam₁ c c'

open Classical in
/-- **Headline: size-free exact pair counting at multiplicative depth two.**
For every product program of multiplicative depth `≤ 2` over `𝔽₂` with **any number `s` of
products**, every translated pair with arbitrary constant changes, a common site mask and
side-specific input readouts, there are `k = ⌊√(2n)⌋` independent directions and a complement
`C` of dimension `n - k` such that (i) the disagreement is a quadratic function on every coset,
and (ii) every statistic of the disagreement is the sum of `2^(n-k)` coset sums.

Only (i) and (ii) are proved. The cost estimate is informal: a quadratic coset sum can be
evaluated in polynomial time by Gaussian elimination, which would make the exact pair count
cost `2^(n - ⌊√(2n)⌋)·poly(n)` plus `O(n³)` program evaluations for interpolation, but neither
that algorithm nor its running time is formalized here. -/
theorem depth_two_pair_compression {s : ℕ} (P : Program (Cube n) (ZMod 2) s)
    (hlev : ∀ i, P.lev i < 2) (a b a' b' : Fin s → ZMod 2) (t t' : Cube n)
    (ρ : Fin s → ZMod 2) (lam₀ lam₁ : Cube n →+ ZMod 2) (c c' : ZMod 2) :
    ∃ (v : Fin (Nat.sqrt (2 * n)) → Cube n) (C : Submodule (ZMod 2) (Cube n)),
      LinearIndependent (ZMod 2) v ∧
      Module.finrank (ZMod 2) C + Nat.sqrt (2 * n) = n ∧
      (∀ a₀ : Cube n, DegLe 2 (fun e => pairDiff P a b a' b' t t' ρ lam₀ lam₁ c c'
          (a₀ + spanMap v e))) ∧
      ∀ F : ZMod 2 → ℤ, ∑ x, F (pairDiff P a b a' b' t t' ρ lam₀ lam₁ c c' x) =
        ∑ a₀ : C, ∑ e : Fin (Nat.sqrt (2 * n)) → ZMod 2,
          F (pairDiff P a b a' b' t t' ρ lam₀ lam₁ c c' (a₀ + spanMap v e)) := by
  have hD : DegLe 3 (pairDiff P a b a' b' t t' ρ lam₀ lam₁ c c') :=
    pairDiff_degLe P (by norm_num) hlev a b a' b' t t' ρ lam₀ lam₁ c c'
  obtain ⟨v, hli, hv⟩ := exists_isotropic hD (Nat.sqrt (2 * n)) (Nat.sqrt_le _)
  obtain ⟨C, hC, hsum⟩ := coset_sum v hli
  exact ⟨v, C, hli, hC, restrict_degLe_two hD v hv, fun F => hsum _⟩

/-- The guaranteed saving is positive as soon as `n ≥ 1`, independently of `s`. -/
theorem saving_pos (hn : 1 ≤ n) : 1 ≤ Nat.sqrt (2 * n) :=
  Nat.le_sqrt.mpr (by omega)

end Compression

section Barrier

variable {n : ℕ}

theorem deriv_single_prod (S : Finset (Fin n)) {i : Fin n} (hi : i ∈ S) :
    Deriv (Pi.single i 1) (fun x : Cube n => ∏ j ∈ S, x j) =
      fun x => ∏ j ∈ S.erase i, x j := by
  funext x
  simp only [Deriv]
  set y : Cube n := x + Pi.single i 1 with hy
  rw [← Finset.mul_prod_erase S (fun j => y j) hi, ← Finset.mul_prod_erase S (fun j => x j) hi]
  have hrest : ∏ j ∈ S.erase i, y j = ∏ j ∈ S.erase i, x j := by
    refine prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    rw [hy, Pi.add_apply, Pi.single_eq_of_ne hji, add_zero]
  have hyi : y i = x i + 1 := by rw [hy, Pi.add_apply, Pi.single_eq_same]
  rw [hrest, hyi]
  ring

/-- **Degree barrier.** A product of `|S|` coordinates has degree at least `|S|`. -/
theorem prod_card_le_of_degLe (S : Finset (Fin n)) :
    ∀ d, DegLe d (fun x : Cube n => ∏ j ∈ S, x j) → S.card ≤ d := by
  intro d
  induction d generalizing S with
  | zero =>
    intro h
    by_contra hS
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have h01 : ∏ j ∈ S, (0 : Cube n) j = ∏ j ∈ S, (fun _ => (1 : ZMod 2)) j := h 0 (fun _ => 1)
    rw [Finset.prod_eq_zero hi (Pi.zero_apply i)] at h01
    simp at h01
  | succ d ih =>
    intro h
    rcases S.eq_empty_or_nonempty with hS | ⟨i, hi⟩
    · simp [hS]
    · have := ih (S.erase i) (by rw [← deriv_single_prod S hi]; exact h _)
      rw [Finset.card_erase_of_mem hi] at this
      omega

/-- **Vacuity of the Williams transfer for this class.** No product program of multiplicative
depth `≤ K` with `2^K < n` computes `AND_n`, whatever its size `s` and offsets. The very
degree bound that powers the size-free counter is itself an unconditional lower bound, so
`E^NP ⊄ C` is already trivial for this `C`. -/
theorem and_not_computed {s K : ℕ} (P : Program (Cube n) (ZMod 2) s) (hlev : ∀ i, P.lev i < K)
    (hK : 2 ^ K < n) (a b : Fin s → ZMod 2) (ρ : Fin s → ZMod 2) (lam : Cube n →+ ZMod 2)
    (c : ZMod 2) :
    (fun x => Program.readout ρ lam c x (P.eval a b x)) ≠ fun x : Cube n => ∏ j, x j := by
  intro heq
  have hdeg := P.readout_degLe (t := 0) hlev (fun x => P.eval_isTrace a b (x + 0)) ρ lam c
  simp only [add_zero] at hdeg
  rw [heq] at hdeg
  have := prod_card_le_of_degLe Finset.univ _ hdeg
  rw [Finset.card_univ, Fintype.card_fin] at this
  omega

end Barrier

end RhoFloor.DepthTwoPairCosetCompression
