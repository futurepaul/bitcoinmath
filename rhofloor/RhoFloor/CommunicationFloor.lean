module

public import RhoFloor.FormulaHittingFloor
public import RhoFloor.GoldreichLevin
public import RhoFloor.NaturalProofs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Two-Party Communication Complexity, Karchmer–Wigderson Formula Depth & Lindsey Discrepancy on `secp256k1`

1. **Part 1 — Deterministic 2-Party Communication (`CommProtocol`), Fooling Sets & Log-Rank:**
   Proves exact monochromatic rectangle partitions, `fooling_set_lower_bound`, and arbitrary-field
   `log_rank_lower_bound` (`Matrix.rank ≤ leafCount ≤ 2 ^ depth`).
2. **Part 2 — Karchmer–Wigderson Exact Formula-Depth Equivalence (`kw_exact_formula_depth_iff`):**
   Bridges `CommProtocol` in BOTH directions onto `FormulaHittingFloor.DeMorganFormula.binDepth`
   (for positive input widths `n ≥ 1`), yielding quadratic `KW` leaf bounds for `Parity` and
   multi-point `secp256k1` summation (`secp256k1_promised_summation_kw_depth_lower`).
3. **Part 3 — Lindsey Discrepancy & Concrete Bitcoin `secp256k1` Communication Floors:**
   Proves `innerProd_rectBias_le`, `distributional_comm_lower_of_discrepancy`, **256-bit**
   deterministic floors on `secp256k1` public-key equality and split-key point-sum LSB (fooling set
   of full size `Secp256k1.n`), and **64 / 126 / 255-bit** (at `1/2 + 2⁻⁶⁴` / `3/4` / exact) floors
   for split-key hard-core inner products on 255-bit `ShortKeys` (`secpDlog P < 2^255`, including `0`).
-/

@[expose] public section

namespace RhoFloor.FormulaHittingFloor.DeMorganFormula

/-- Binary gate depth, with negation free. -/
def binDepth {n : ℕ} : DeMorganFormula n → ℕ
  | .const _ | .var _ => 0
  | .not p => p.binDepth
  | .and p q | .or p q => max p.binDepth q.binDepth + 1

theorem leafSize_le_two_pow_binDepth {n : ℕ} (p : DeMorganFormula n) :
    p.leafSize ≤ 2 ^ p.binDepth := by
  induction p with
  | const => simp [binDepth]
  | var => simp [binDepth]
  | not _ ih => exact ih
  | and p q hp hq | or p q hp hq =>
    have h₁ := hp.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (le_max_left p.binDepth q.binDepth))
    have h₂ := hq.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (le_max_right p.binDepth q.binDepth))
    simp only [binDepth, leafSize_and, leafSize_or, pow_succ]
    omega

end RhoFloor.FormulaHittingFloor.DeMorganFormula

namespace RhoFloor.CommunicationFloor

open FormulaHittingFloor AC0Floor AC0ECBridge CircuitDefs GoldreichLevin
open scoped Matrix

inductive CommProtocol (X Y Z : Type*) where
  | leaf : Z → CommProtocol X Y Z
  | alice : (X → Bool) → CommProtocol X Y Z → CommProtocol X Y Z → CommProtocol X Y Z
  | bob : (Y → Bool) → CommProtocol X Y Z → CommProtocol X Y Z → CommProtocol X Y Z

namespace CommProtocol

variable {X Y Z X' Y' : Type*}

/-- The first child is taken when the transmitted bit is true. -/
def eval : CommProtocol X Y Z → X → Y → Z
  | .leaf z, _, _ => z
  | .alice t p q, x, y => if t x then p.eval x y else q.eval x y
  | .bob t p q, x, y => if t y then p.eval x y else q.eval x y

def depth : CommProtocol X Y Z → ℕ
  | .leaf _ => 0
  | .alice _ p q | .bob _ p q => max p.depth q.depth + 1

def leafCount : CommProtocol X Y Z → ℕ
  | .leaf _ => 1
  | .alice _ p q | .bob _ p q => p.leafCount + q.leafCount

theorem leafCount_le_two_pow_depth (P : CommProtocol X Y Z) :
    P.leafCount ≤ 2 ^ P.depth := by
  induction P with
  | leaf => simp [leafCount, depth]
  | alice t p q hp hq | bob t p q hp hq =>
    have h₁ := hp.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left p.depth q.depth))
    have h₂ := hq.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right p.depth q.depth))
    simp only [depth, leafCount, pow_succ]
    omega

def comap (a : X' → X) (b : Y' → Y) : CommProtocol X Y Z → CommProtocol X' Y' Z
  | .leaf z => .leaf z
  | .alice t p q => .alice (t ∘ a) (p.comap a b) (q.comap a b)
  | .bob t p q => .bob (t ∘ b) (p.comap a b) (q.comap a b)

@[simp] theorem eval_comap (P : CommProtocol X Y Z) (a : X' → X) (b : Y' → Y) (x : X') (y : Y') :
    (P.comap a b).eval x y = P.eval (a x) (b y) := by
  induction P <;> simp [comap, eval, *]

@[simp] theorem depth_comap (P : CommProtocol X Y Z) (a : X' → X) (b : Y' → Y) :
    (P.comap a b).depth = P.depth := by
  induction P <;> simp [comap, depth, *]

@[simp] theorem leafCount_comap (P : CommProtocol X Y Z) (a : X' → X) (b : Y' → Y) :
    (P.comap a b).leafCount = P.leafCount := by
  induction P <;> simp [comap, leafCount, *]

/-- Leaf occurrences, including unreachable leaves and repeated output labels. -/
def Leaf : CommProtocol X Y Z → Type
  | .leaf _ => Unit
  | .alice _ p q | .bob _ p q => p.Leaf ⊕ q.Leaf

instance (P : CommProtocol X Y Z) : Fintype P.Leaf :=
  match P with
  | .leaf _ => inferInstanceAs (Fintype Unit)
  | .alice _ p q | .bob _ p q =>
    letI := instFintypeLeaf p
    letI := instFintypeLeaf q
    inferInstanceAs (Fintype (p.Leaf ⊕ q.Leaf))

theorem card_leaf (P : CommProtocol X Y Z) : Fintype.card P.Leaf = P.leafCount := by
  induction P with
  | leaf => rfl
  | alice t p q hp hq | bob t p q hp hq =>
    exact Fintype.card_sum.trans (congrArg₂ (· + ·) hp hq)

def leafOf : (P : CommProtocol X Y Z) → X → Y → P.Leaf
  | .leaf _, _, _ => ()
  | .alice t p q, x, y => if t x then .inl (p.leafOf x y) else .inr (q.leafOf x y)
  | .bob t p q, x, y => if t y then .inl (p.leafOf x y) else .inr (q.leafOf x y)

def label : (P : CommProtocol X Y Z) → P.Leaf → Z
  | .leaf z, _ => z
  | .alice _ p _, .inl j | .bob _ p _, .inl j => p.label j
  | .alice _ _ q, .inr j | .bob _ _ q, .inr j => q.label j

def left : (P : CommProtocol X Y Z) → P.Leaf → Set X
  | .leaf _, _ => Set.univ
  | .alice t p _, .inl j => {x | t x = true ∧ x ∈ p.left j}
  | .alice t _ q, .inr j => {x | t x = false ∧ x ∈ q.left j}
  | .bob _ p _, .inl j => p.left j
  | .bob _ _ q, .inr j => q.left j

def right : (P : CommProtocol X Y Z) → P.Leaf → Set Y
  | .leaf _, _ => Set.univ
  | .alice _ p _, .inl j => p.right j
  | .alice _ _ q, .inr j => q.right j
  | .bob t p _, .inl j => {y | t y = true ∧ y ∈ p.right j}
  | .bob t _ q, .inr j => {y | t y = false ∧ y ∈ q.right j}

theorem eval_eq_label (P : CommProtocol X Y Z) (x : X) (y : Y) :
    P.eval x y = P.label (P.leafOf x y) := by
  induction P with
  | leaf => rfl
  | alice t p q hp hq => cases h : t x <;> simp [eval, label, leafOf, h, hp, hq]
  | bob t p q hp hq => cases h : t y <;> simp [eval, label, leafOf, h, hp, hq]

/-- The rectangle of each leaf is exactly the set of inputs reaching it. -/
theorem mem_rectangle_iff (P : CommProtocol X Y Z) (j : P.Leaf) (x : X) (y : Y) :
    x ∈ P.left j ∧ y ∈ P.right j ↔ P.leafOf x y = j := by
  induction P with
  | leaf => change Unit at j; cases j; simp only [left, right, leafOf, Set.mem_univ, true_and, true_iff]; rfl
  | alice t p q hp hq =>
    change p.Leaf ⊕ q.Leaf at j
    cases j <;> cases h : t x <;>
      simp [left, right, leafOf, h, hp, hq] <;>
      exact ⟨congrArg _, fun hEq => by injection hEq⟩
  | bob t p q hp hq =>
    change p.Leaf ⊕ q.Leaf at j
    cases j <;> cases h : t y <;>
      simp [left, right, leafOf, h, hp, hq] <;>
      exact ⟨congrArg _, fun hEq => by injection hEq⟩

theorem monochromatic_rectangle_partition (P : CommProtocol X Y Z) (x : X) (y : Y) :
    ∃! j : P.Leaf, x ∈ P.left j ∧ y ∈ P.right j ∧ P.eval x y = P.label j := by
  refine ⟨P.leafOf x y, ?_, ?_⟩
  · exact ⟨(P.mem_rectangle_iff _ _ _).2 rfl |>.1,
      (P.mem_rectangle_iff _ _ _).2 rfl |>.2, P.eval_eq_label x y⟩
  · intro j hj
    exact ((P.mem_rectangle_iff j x y).1 ⟨hj.1, hj.2.1⟩).symm

open Classical in
private theorem sum_over_leaves {M : Type*} [AddCommMonoid M] (P : CommProtocol X Y Z)
    (x : X) (y : Y) (g : P.Leaf → M) :
    (∑ j, if x ∈ P.left j ∧ y ∈ P.right j then g j else 0) = g (P.leafOf x y) := by
  classical
  simp only [mem_rectangle_iff]
  rw [Finset.sum_ite_eq]
  simp

end CommProtocol

/-- A same-output fooling family uses distinct protocol leaves. -/
theorem fooling_family_lower_bound {X Y Z I : Type*} [Fintype I]
    (P : CommProtocol X Y Z) (f : X → Y → Z) (hP : ∀ x y, P.eval x y = f x y)
    (a : I → X) (b : I → Y) (z : Z) (hdiag : ∀ i, f (a i) (b i) = z)
    (hcross : ∀ i j, i ≠ j → f (a i) (b j) ≠ z ∨ f (a j) (b i) ≠ z) :
    Fintype.card I ≤ P.leafCount ∧ Fintype.card I ≤ 2 ^ P.depth := by
  have hinj : Function.Injective (fun i => P.leafOf (a i) (b i)) := by
    intro i j h
    by_contra hne
    let k := P.leafOf (a i) (b i)
    have hi := (P.mem_rectangle_iff k (a i) (b i)).2 rfl
    have hj := (P.mem_rectangle_iff k (a j) (b j)).2 h.symm
    have hz : P.label k = z :=
      (P.eval_eq_label (a i) (b i)).symm.trans ((hP _ _).trans (hdiag i))
    have same (x : X) (y : Y) (hx : x ∈ P.left k) (hy : y ∈ P.right k) : f x y = z := by
      rw [← hP, P.eval_eq_label, (P.mem_rectangle_iff k x y).1 ⟨hx, hy⟩, hz]
    exact (hcross i j hne).elim (fun hn => hn (same _ _ hi.1 hj.2))
      (fun hn => hn (same _ _ hj.1 hi.2))
  have hc := Fintype.card_le_of_injective _ hinj
  rw [P.card_leaf] at hc
  exact ⟨hc, hc.trans P.leafCount_le_two_pow_depth⟩

theorem fooling_set_lower_bound {X Y Z : Type*}
    (P : CommProtocol X Y Z) (f : X → Y → Z) (hP : ∀ x y, P.eval x y = f x y)
    (F : Finset (X × Y)) (z : Z) (hdiag : ∀ u ∈ F, f u.1 u.2 = z)
    (hcross : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → f u.1 v.2 ≠ z ∨ f v.1 u.2 ≠ z) :
    F.card ≤ P.leafCount ∧ F.card ≤ 2 ^ P.depth := by
  classical
  simpa using fooling_family_lower_bound P f hP
    (fun i : F => i.val.1) (fun i : F => i.val.2) z (fun i => hdiag _ i.property)
    (fun i j hij => hcross _ i.property _ j.property (fun h => hij (Subtype.ext h)))

def commMatrix {X Y : Type*} (K : Type*) (f : X → Y → K) : Matrix X Y K :=
  Matrix.of f

/-- Factor the output matrix through its leaf occurrences, one outer product per leaf. -/
theorem log_rank_lower_bound {X Y K Z : Type*} [Fintype Y] [Field K]
    (P : CommProtocol X Y Z) (w : Z → K) (f : X → Y → K)
    (hP : ∀ x y, w (P.eval x y) = f x y) :
    (commMatrix K f).rank ≤ P.leafCount ∧ P.leafCount ≤ 2 ^ P.depth := by
  classical
  let A : Matrix X P.Leaf K := Matrix.of fun x j => if x ∈ P.left j then w (P.label j) else 0
  let B : Matrix P.Leaf Y K := Matrix.of fun j y => if y ∈ P.right j then 1 else 0
  have heq : A * B = commMatrix K f := by
    ext x y
    rw [Matrix.mul_apply]
    calc
      _ = ∑ j, if x ∈ P.left j ∧ y ∈ P.right j then w (P.label j) else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hx : x ∈ P.left j <;> by_cases hy : y ∈ P.right j <;>
          simp [A, B, hx, hy]
      _ = w (P.label (P.leafOf x y)) := P.sum_over_leaves _ _ _
      _ = f x y := by rw [← P.eval_eq_label, hP]
  refine ⟨?_, P.leafCount_le_two_pow_depth⟩
  rw [← heq, ← P.card_leaf]
  exact (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)

abbrev ZeroInputs {n : ℕ} (f : Cube n → Bool) := {x // f x = false}
abbrev OneInputs {n : ℕ} (f : Cube n → Bool) := {y // f y = true}

def KWRel {n : ℕ} {f : Cube n → Bool} (x : ZeroInputs f) (y : OneInputs f)
    (i : Fin n) : Prop := x.val i ≠ y.val i

abbrev KWProtocol {n : ℕ} (f : Cube n → Bool) :=
  CommProtocol (ZeroInputs f) (OneInputs f) (Fin n)

def KWValid {n : ℕ} {f : Cube n → Bool} (P : KWProtocol f) : Prop :=
  ∀ x y, KWRel x y (P.eval x y)

private def formulaProtocol {n : ℕ} (defaultCoord : Fin n) :
    DeMorganFormula n → Bool → CommProtocol (Cube n) (Cube n) (Fin n)
  | .const _, _ => .leaf defaultCoord
  | .var i, _ => .leaf i
  | .not p, b => formulaProtocol defaultCoord p (!b)
  | .and p q, false => .alice (fun x => !p.eval x)
    (formulaProtocol defaultCoord p false) (formulaProtocol defaultCoord q false)
  | .and p q, true => .bob (fun y => !p.eval y)
    (formulaProtocol defaultCoord p true) (formulaProtocol defaultCoord q true)
  | .or p q, false => .bob p.eval
    (formulaProtocol defaultCoord p false) (formulaProtocol defaultCoord q false)
  | .or p q, true => .alice p.eval
    (formulaProtocol defaultCoord p true) (formulaProtocol defaultCoord q true)

private theorem formulaProtocol_depth {n : ℕ} (i : Fin n) (p : DeMorganFormula n) (b : Bool) :
    (formulaProtocol i p b).depth = p.binDepth := by
  induction p generalizing b <;> cases b <;>
    simp [formulaProtocol, CommProtocol.depth, DeMorganFormula.binDepth, *]

private theorem formulaProtocol_valid {n : ℕ} (i : Fin n) (p : DeMorganFormula n)
    (x y : Cube n) (b : Bool) (hx : p.eval x = b) (hy : p.eval y = !b) :
    x ((formulaProtocol i p b).eval x y) ≠ y ((formulaProtocol i p b).eval x y) := by
  induction p generalizing b with
  | const c => cases b <;> simp_all [DeMorganFormula.eval]
  | var j =>
    change x j = b at hx
    change y j = !b at hy
    change x j ≠ y j
    rw [hx, hy]
    cases b <;> decide
  | not p ih =>
    cases b <;> apply ih <;> cases h : p.eval x <;> cases h' : p.eval y <;>
      simp_all [DeMorganFormula.eval]
  | and p q hp hq =>
    cases b <;> cases hpx : p.eval x <;> cases hpy : p.eval y <;>
      cases hqx : q.eval x <;> cases hqy : q.eval y <;>
      simp_all [DeMorganFormula.eval, formulaProtocol, CommProtocol.eval]
  | or p q hp hq =>
    cases b <;> cases hpx : p.eval x <;> cases hpy : p.eval y <;>
      cases hqx : q.eval x <;> cases hqy : q.eval y <;>
      simp_all [DeMorganFormula.eval, formulaProtocol, CommProtocol.eval]

/-- A default coordinate labels unreachable leaves, including the constant-function case. -/
theorem deMorganFormula_to_kwProtocol {n : ℕ} (i : Fin n) {f : Cube n → Bool}
    (p : DeMorganFormula n) (hp : ∀ x, p.eval x = f x) :
    ∃ P : KWProtocol f, KWValid P ∧ P.depth ≤ p.binDepth := by
  let P : KWProtocol f := (formulaProtocol i p false).comap Subtype.val Subtype.val
  refine ⟨P, ?_, ?_⟩
  · intro x y
    unfold KWRel
    simpa [P] using formulaProtocol_valid i p x.val y.val false
      ((hp _).trans x.property) ((hp _).trans y.property)
  · simp [P, formulaProtocol_depth]

private theorem separatingFormula {n : ℕ} {X Y : Type*}
    (a : X → Cube n) (b : Y → Cube n) (P : CommProtocol X Y (Fin n))
    (A : Set X) (B : Set Y)
    (hP : ∀ x ∈ A, ∀ y ∈ B, a x (P.eval x y) ≠ b y (P.eval x y)) :
    ∃ p : DeMorganFormula n, (∀ x ∈ A, p.eval (a x) = false) ∧
      (∀ y ∈ B, p.eval (b y) = true) ∧ p.binDepth ≤ P.depth ∧ p.leafSize ≤ P.leafCount := by
  induction P generalizing A B with
  | leaf i =>
    by_cases ha : A.Nonempty
    · by_cases hb : B.Nonempty
      · obtain ⟨x₀, hx₀⟩ := ha
        obtain ⟨y₀, hy₀⟩ := hb
        have diff (x : X) (hx : x ∈ A) (y : Y) (hy : y ∈ B) : a x i ≠ b y i :=
          hP x hx y hy
        cases h : a x₀ i with
        | false =>
          refine ⟨.var i, ?_, ?_, by rfl, by simp [CommProtocol.leafCount]⟩
          · intro x hx
            have hd := diff x hx y₀ hy₀
            have hd₀ := diff x₀ hx₀ y₀ hy₀
            cases h' : b y₀ i <;> simp_all [DeMorganFormula.eval]
          · intro y hy
            have hd := diff x₀ hx₀ y hy
            simpa [h, DeMorganFormula.eval] using hd
        | true =>
          refine ⟨.not (.var i), ?_, ?_, by rfl, by simp [CommProtocol.leafCount]⟩
          · intro x hx
            have hd := diff x hx y₀ hy₀
            have hd₀ := diff x₀ hx₀ y₀ hy₀
            cases h' : b y₀ i <;> simp_all [DeMorganFormula.eval]
          · intro y hy
            have hd := diff x₀ hx₀ y hy
            simpa [h, DeMorganFormula.eval] using hd
      · exact ⟨.const false, fun _ _ => rfl, fun y hy => (hb ⟨y, hy⟩).elim,
          Nat.zero_le _, Nat.zero_le _⟩
    · exact ⟨.const true, fun x hx => (ha ⟨x, hx⟩).elim, fun _ _ => rfl,
        Nat.zero_le _, Nat.zero_le _⟩
  | alice t P Q ihP ihQ =>
    obtain ⟨p, hp₀, hp₁, hpd, hps⟩ := ihP {x | x ∈ A ∧ t x = true} B
      (fun x hx y hy => by simpa [CommProtocol.eval, hx.2] using hP x hx.1 y hy)
    obtain ⟨q, hq₀, hq₁, hqd, hqs⟩ := ihQ {x | x ∈ A ∧ t x = false} B
      (fun x hx y hy => by simpa [CommProtocol.eval, hx.2] using hP x hx.1 y hy)
    refine ⟨.and p q, ?_, ?_, ?_, Nat.add_le_add hps hqs⟩
    · intro x hx
      cases h : t x
      · simp [DeMorganFormula.eval, hq₀ x ⟨hx, h⟩]
      · simp [DeMorganFormula.eval, hp₀ x ⟨hx, h⟩]
    · intro y hy
      simp [DeMorganFormula.eval, hp₁ y hy, hq₁ y hy]
    · exact Nat.succ_le_succ (max_le_max hpd hqd)
  | bob t P Q ihP ihQ =>
    obtain ⟨p, hp₀, hp₁, hpd, hps⟩ := ihP A {y | y ∈ B ∧ t y = true}
      (fun x hx y hy => by simpa [CommProtocol.eval, hy.2] using hP x hx y hy.1)
    obtain ⟨q, hq₀, hq₁, hqd, hqs⟩ := ihQ A {y | y ∈ B ∧ t y = false}
      (fun x hx y hy => by simpa [CommProtocol.eval, hy.2] using hP x hx y hy.1)
    refine ⟨.or p q, ?_, ?_, ?_, Nat.add_le_add hps hqs⟩
    · intro x hx
      simp [DeMorganFormula.eval, hp₀ x hx, hq₀ x hx]
    · intro y hy
      cases h : t y
      · simp [DeMorganFormula.eval, hq₁ y ⟨hy, h⟩]
      · simp [DeMorganFormula.eval, hp₁ y ⟨hy, h⟩]
    · exact Nat.succ_le_succ (max_le_max hpd hqd)

theorem kwProtocol_to_deMorganFormula {n : ℕ} {f : Cube n → Bool}
    (P : KWProtocol f) (hP : KWValid P) :
    ∃ p : DeMorganFormula n, (∀ x, p.eval x = f x) ∧
      p.binDepth ≤ P.depth ∧ p.leafSize ≤ P.leafCount := by
  obtain ⟨p, hp₀, hp₁, hd, hs⟩ := separatingFormula Subtype.val Subtype.val P
    Set.univ Set.univ (fun x _ y _ => hP x y)
  refine ⟨p, ?_, hd, hs⟩
  intro x
  cases h : f x
  · exact hp₀ ⟨x, h⟩ trivial
  · exact hp₁ ⟨x, h⟩ trivial

theorem kw_exact_formula_depth_iff {n d : ℕ} (i : Fin n) (f : Cube n → Bool) :
    (∃ p : DeMorganFormula n, (∀ x, p.eval x = f x) ∧ p.binDepth ≤ d) ↔
      ∃ P : KWProtocol f, KWValid P ∧ P.depth ≤ d := by
  constructor
  · rintro ⟨p, hp, hd⟩
    obtain ⟨P, hP, hPd⟩ := deMorganFormula_to_kwProtocol i p hp
    exact ⟨P, hP, hPd.trans hd⟩
  · rintro ⟨P, hP, hd⟩
    obtain ⟨p, hp, hpd, _⟩ := kwProtocol_to_deMorganFormula P hP
    exact ⟨p, hp, hpd.trans hd⟩

theorem khrapchenko_kw_depth_lower {n : ℕ} (P : KWProtocol (parityFn n)) (hP : KWValid P) :
    n ^ 2 ≤ P.leafCount ∧ P.leafCount ≤ 2 ^ P.depth := by
  obtain ⟨p, hp, _, hs⟩ := kwProtocol_to_deMorganFormula P hP
  exact ⟨(khrapchenko_parity_lower p hp).trans hs, P.leafCount_le_two_pow_depth⟩

/-- Any total extension of the parity readout on valid compressed point tuples has this floor. -/
theorem secp256k1_summation_kw_depth_lower {m : ℕ} (hm : m < Secp256k1.n)
    {f : Cube (m * 257) → Bool}
    (hf : ∀ Ps : Fin m → Secp256k1.Subgroup,
      f (encodeCompressedSecpTuple Ps) = decide (secpDlog (secpIterAdd m Ps) % 2 = 1))
    (P : KWProtocol f) (hP : KWValid P) :
    m ^ 2 ≤ P.leafCount ∧ P.leafCount ≤ 2 ^ P.depth := by
  obtain ⟨p, hp, _, hs⟩ := kwProtocol_to_deMorganFormula P hP
  exact ⟨(secp256k1_compressed_iterAdd_dlog_lsb_formula_quadratic hm p
    (fun Ps => (hp _).trans (hf Ps))).trans hs, P.leafCount_le_two_pow_depth⟩

abbrev SecpTuple (m : ℕ) := Fin m → Secp256k1.Subgroup

noncomputable def secpTupleLSB {m : ℕ} (Ps : SecpTuple m) : Bool :=
  decide (secpDlog (secpIterAdd m Ps) % 2 = 1)

/-- The same bound for the promise problem whose inputs are valid compressed point tuples. -/
theorem secp256k1_promised_summation_kw_depth_lower {m : ℕ} (hm : m < Secp256k1.n)
    (P : CommProtocol {Ps : SecpTuple m // secpTupleLSB Ps = false}
      {Ps : SecpTuple m // secpTupleLSB Ps = true} (Fin (m * 257)))
    (hP : ∀ x y, encodeCompressedSecpTuple x.val (P.eval x y) ≠
        encodeCompressedSecpTuple y.val (P.eval x y)) :
    m ^ 2 ≤ P.leafCount ∧ P.leafCount ≤ 2 ^ P.depth := by
  obtain ⟨p, hp₀, hp₁, _, hs⟩ := separatingFormula
    (fun x => encodeCompressedSecpTuple x.val) (fun y => encodeCompressedSecpTuple y.val) P
    Set.univ Set.univ (fun x _ y _ => hP x y)
  refine ⟨(secp256k1_compressed_iterAdd_dlog_lsb_formula_quadratic hm p ?_).trans hs,
    P.leafCount_le_two_pow_depth⟩
  intro Ps
  change p.eval (encodeCompressedSecpTuple Ps) = secpTupleLSB Ps
  cases h : secpTupleLSB Ps
  · exact hp₀ ⟨Ps, h⟩ trivial
  · exact hp₁ ⟨Ps, h⟩ trivial

theorem twice_log2_le_depth {m d : ℕ} (h : m ^ 2 ≤ 2 ^ d) : 2 * m.log2 ≤ d := by
  rcases m with _ | m
  · simp
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2 ^ (2 * (m + 1).log2) = (2 ^ (m + 1).log2) ^ 2 := by rw [mul_comm, pow_mul]
    _ ≤ (m + 1) ^ 2 := Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) _
    _ ≤ 2 ^ d := h

theorem secp256k1_summation_formula_log_depth_lower {m : ℕ} (hm : m < Secp256k1.n)
    (p : DeMorganFormula (m * 257))
    (hp : ∀ Ps : SecpTuple m, p.eval (encodeCompressedSecpTuple Ps) = secpTupleLSB Ps) :
    2 * m.log2 ≤ p.binDepth :=
  twice_log2_le_depth ((secp256k1_compressed_iterAdd_dlog_lsb_formula_quadratic hm p hp).trans
    p.leafSize_le_two_pow_binDepth)

def rectBias {X Y : Type*} (f : X → Y → Bool) (A : Finset X) (B : Finset Y) : ℤ :=
  |∑ x ∈ A, ∑ y ∈ B, boolSign (f x y)|

/-- Lindsey's inequality, using integer Cauchy–Schwarz and Walsh Parseval. -/
theorem innerProd_rectBias_le {n : ℕ} (A B : Finset (Cube n)) :
    (∑ x ∈ A, ∑ y ∈ B, boolSign (innerProdMod2 x y)) ^ 2 ≤
      (A.card : ℤ) * B.card * 2 ^ n := by
  classical
  let indicator : Cube n → ℤ := fun y => if y ∈ B then 1 else 0
  have hrow (x : Cube n) : walshCoeff indicator x = ∑ y ∈ B, boolSign (innerProdMod2 x y) := by
    unfold walshCoeff
    simp [indicator, ite_mul, walshChar_eq_boolSign]
  have hnorm : (∑ y, indicator y ^ 2) = (B.card : ℤ) := by
    simp [indicator, apply_ite (fun z : ℤ => z ^ 2)]
  simp only [← hrow]
  calc
    _ ≤ (A.card : ℤ) * ∑ x ∈ A, walshCoeff indicator x ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ (A.card : ℤ) * ∑ x, walshCoeff indicator x ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (by positivity)
    _ = _ := by rw [walsh_parseval, hnorm]; ring

open Classical in
/-- Number of successes under the uniform distribution, before normalization. -/
noncomputable def agreementCount {X Y : Type*} [Fintype X] [Fintype Y]
    (g f : X → Y → Bool) : ℕ :=
  (Finset.univ.filter fun u : X × Y => g u.1 u.2 = f u.1 u.2).card

def correlation {X Y : Type*} [Fintype X] [Fintype Y] (g f : X → Y → Bool) : ℤ :=
  ∑ x, ∑ y, boolSign (g x y) * boolSign (f x y)

theorem correlation_eq_agreementCount {X Y : Type*} [Fintype X] [Fintype Y]
    (g f : X → Y → Bool) :
    correlation g f = 2 * (agreementCount g f : ℤ) - Fintype.card X * Fintype.card Y := by
  classical
  rw [correlation, ← Fintype.sum_prod_type (fun u : X × Y =>
    boolSign (g u.1 u.2) * boolSign (f u.1 u.2))]
  let agrees (u : X × Y) : Prop := g u.1 u.2 = f u.1 u.2
  have h (u : X × Y) :
      boolSign (g u.1 u.2) * boolSign (f u.1 u.2) = (if agrees u then (2 : ℤ) else 0) - 1 := by
    rw [boolSign_mul_eq_ite]
    by_cases hu : agrees u <;> simp [agrees] at hu <;> simp [agrees, hu]
  simp_rw [h, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ, Fintype.card_prod]
  push_cast
  simp [agreementCount, agrees, mul_comm]

/-- Correlation is bounded by the number of leaves times any uniform rectangle-bias bound. -/
theorem correlation_le_leafCount_mul_bias {X Y : Type*} [Fintype X] [Fintype Y]
    (P : CommProtocol X Y Bool) (f : X → Y → Bool) (D : ℤ)
    (hD : ∀ A B, rectBias f A B ≤ D) :
    correlation P.eval f ≤ P.leafCount * D := by
  classical
  let A (j : P.Leaf) := Finset.univ.filter fun x => x ∈ P.left j
  let B (j : P.Leaf) := Finset.univ.filter fun y => y ∈ P.right j
  have hs (x : X) (y : Y) :
      boolSign (P.eval x y) * boolSign (f x y) =
        ∑ j, if x ∈ P.left j ∧ y ∈ P.right j then
          boolSign (P.label j) * boolSign (f x y) else 0 := by
    rw [P.sum_over_leaves, P.eval_eq_label]
  have rectangleSum (j : P.Leaf) :
      (∑ x, ∑ y, if x ∈ P.left j ∧ y ∈ P.right j then
        boolSign (P.label j) * boolSign (f x y) else 0) =
      boolSign (P.label j) * ∑ x ∈ A j, ∑ y ∈ B j, boolSign (f x y) := by
    simp only [A, B, Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ P.left j <;> simp [hx, Finset.mul_sum, mul_ite]
  unfold correlation
  simp_rw [hs]
  conv => lhs; arg 2; ext x; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp_rw [rectangleSum]
  calc
    _ ≤ ∑ j : P.Leaf, D := by
      apply Finset.sum_le_sum
      intro j _
      have hb := hD (A j) (B j)
      unfold rectBias at hb
      cases h : P.label j
      · simpa [h, boolSign] using (le_abs_self _).trans hb
      · simpa [h, boolSign] using (neg_le_abs _).trans hb
    _ = _ := by simp [P.card_leaf]

/-- A rational advantage is represented by clearing its denominator. -/
theorem distributional_comm_lower_of_discrepancy {X Y : Type*} [Fintype X] [Fintype Y]
    (P : CommProtocol X Y Bool) (f : X → Y → Bool) (D : ℤ) (hD₀ : 0 ≤ D)
    (hD : ∀ A B, rectBias f A B ≤ D) (epsNum epsDen : ℕ)
    (hAgree : 2 * (epsNum : ℤ) * (Fintype.card X * Fintype.card Y) ≤
       epsDen * (2 * (agreementCount P.eval f : ℤ) - Fintype.card X * Fintype.card Y)) :
    2 * (epsNum : ℤ) * (Fintype.card X * Fintype.card Y) ≤ epsDen * (P.leafCount * D) ∧
      (P.leafCount : ℤ) * D ≤ (2 : ℤ) ^ P.depth * D := by
  rw [← correlation_eq_agreementCount] at hAgree
  exact ⟨hAgree.trans (mul_le_mul_of_nonneg_left (correlation_le_leafCount_mul_bias P f D hD)
    (by positivity)), mul_le_mul_of_nonneg_right (by exact_mod_cast P.leafCount_le_two_pow_depth) hD₀⟩

/-- For finite public coins with nonnegative weights, the same bound holds after averaging.
Fixing a seed fixes a deterministic protocol; every seed is subject to the depth budget. -/
theorem randomized_correlation_le_of_discrepancy {S X Y : Type*}
    [Fintype S] [Fintype X] [Fintype Y] (P : S → CommProtocol X Y Bool)
    (weight : S → ℤ) (hw : ∀ s, 0 ≤ weight s) (f : X → Y → Bool)
    (d : ℕ) (hd : ∀ s, (P s).depth ≤ d) (D : ℤ) (hD₀ : 0 ≤ D)
    (hD : ∀ A B, rectBias f A B ≤ D) :
    (∑ s, weight s * correlation (P s).eval f) ≤ (∑ s, weight s) * (2 ^ d * D) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (hw s)
  apply (correlation_le_leafCount_mul_bias (P s) f D hD).trans
  apply mul_le_mul_of_nonneg_right _ hD₀
  have hl : (P s).leafCount ≤ 2 ^ d :=
    (P s).leafCount_le_two_pow_depth.trans (Nat.pow_le_pow_right (by decide) (hd s))
  exact_mod_cast hl

private theorem cube_card (n : ℕ) : Fintype.card (Cube n) = 2 ^ n := by
  simp [Cube]

/-- Uniform bias bound with an integral exponent, including odd widths. -/
theorem innerProd_rectBias_le_pow {n k : ℕ} (h : 3 * n ≤ 2 * k) (A B : Finset (Cube n)) :
    rectBias innerProdMod2 A B ≤ (2 : ℤ) ^ k := by
  have hc (S : Finset (Cube n)) : (S.card : ℤ) ≤ (2 : ℤ) ^ n := by
    exact_mod_cast S.card_le_univ.trans_eq (cube_card n)
  apply abs_le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ (A.card : ℤ) * B.card * 2 ^ n := innerProd_rectBias_le A B
    _ ≤ (2 : ℤ) ^ n * 2 ^ n * 2 ^ n :=
      mul_le_mul_of_nonneg_right (mul_le_mul (hc A) (hc B) (by positivity) (by positivity))
        (by positivity)
    _ = (2 : ℤ) ^ (3 * n) := by rw [← pow_add, ← pow_add]; congr 1; omega
    _ ≤ ((2 : ℤ) ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm k]
      exact pow_le_pow_right₀ (by decide) h

private theorem innerProd_leaves_of_correlation {n k d : ℕ} (h : 3 * n ≤ 2 * k)
    (P : CommProtocol (Cube n) (Cube n) Bool)
    (hAgree : (2 : ℤ) ^ (d + k) ≤ correlation P.eval innerProdMod2) :
    2 ^ d ≤ P.leafCount ∧ d ≤ P.depth := by
  have hle := hAgree.trans (correlation_le_leafCount_mul_bias P innerProdMod2 _ (innerProd_rectBias_le_pow h))
  rw [pow_add] at hle
  have hLeaves : 2 ^ d ≤ P.leafCount := by
    exact_mod_cast le_of_mul_le_mul_right hle (by positivity : 0 < (2 : ℤ) ^ k)
  exact ⟨hLeaves, (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hLeaves.trans P.leafCount_le_two_pow_depth)⟩

/-- Success probability at least one half plus 2⁻⁶⁴ on the uniform 256-bit cube. -/
theorem innerProd_distributional_comm_lower (P : CommProtocol (Cube 256) (Cube 256) Bool)
    (hAgree : (2 : ℤ) ^ 449 ≤
      2 * (agreementCount P.eval innerProdMod2 : ℤ) - (2 : ℤ) ^ 512) :
    2 ^ 65 ≤ P.leafCount ∧ 65 ≤ P.depth := by
  apply innerProd_leaves_of_correlation (k := 384) (by decide) P
  rw [correlation_eq_agreementCount]
  simpa only [cube_card, Nat.cast_pow, Nat.cast_ofNat, ← pow_add] using hAgree

theorem innerProd_three_quarters_comm_lower (P : CommProtocol (Cube 256) (Cube 256) Bool)
    (hAgree : (2 : ℤ) ^ 510 * 3 ≤ (agreementCount P.eval innerProdMod2 : ℤ)) :
    127 ≤ P.depth := by
  refine (innerProd_leaves_of_correlation (d := 127) (k := 384) (by decide) P ?_).2
  rw [correlation_eq_agreementCount]
  simp only [cube_card, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
  omega

private theorem hadamard_rank (n : ℕ) :
    (commMatrix ℚ (fun x y : Cube n => (walshChar x y : ℚ))).rank = 2 ^ n := by
  classical
  let H := commMatrix ℚ (fun x y : Cube n => (walshChar x y : ℚ))
  have hH : H * Hᵀ = Matrix.diagonal (fun _ : Cube n => (2 : ℚ) ^ n) := by
    ext x y
    rw [Matrix.mul_apply]
    change (∑ z, (walshChar x z : ℚ) * (walshChar y z : ℚ)) = _
    by_cases hxy : x = y
    · have h := walshChar_orthogonality x y
      rw [ite_eq_left hxy] at h
      simpa [Matrix.diagonal_apply, hxy] using (by exact_mod_cast h :
        (∑ z, (walshChar x z : ℚ) * (walshChar y z : ℚ)) = (2 : ℚ) ^ n)
    · have h := walshChar_orthogonality x y
      rw [ite_eq_right hxy] at h
      simpa [Matrix.diagonal_apply, hxy] using (by exact_mod_cast h :
        (∑ z, (walshChar x z : ℚ) * (walshChar y z : ℚ)) = 0)
  have hd : (H * Hᵀ).det ≠ 0 := by
    rw [hH, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ => pow_ne_zero _ (by decide))
  have hdet : H.det ≠ 0 := by
    intro hn
    exact hd (by rw [Matrix.det_mul, hn, zero_mul])
  rw [← cube_card]
  exact Matrix.rank_of_det_ne_zero hdet

theorem innerProd_exact_comm_lower {n : ℕ} (P : CommProtocol (Cube n) (Cube n) Bool)
    (hP : ∀ x y, P.eval x y = innerProdMod2 x y) :
    2 ^ n ≤ P.leafCount ∧ n ≤ P.depth := by
  have h := log_rank_lower_bound P (fun b => (boolSign b : ℚ))
    (fun x y => (walshChar x y : ℚ)) (fun x y => by rw [hP, walshChar_eq_boolSign])
  rw [hadamard_rank] at h
  exact ⟨h.1, (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h.1.trans h.2)⟩

private theorem two_pow_255_lt_order : 2 ^ 255 < Secp256k1.n := by decide

theorem secp256k1_pubkey_eq_comm_ge_256
    (P : CommProtocol Secp256k1.Subgroup Secp256k1.Subgroup Bool)
    (hP : ∀ x y, P.eval x y = decide (x = y)) :
    Secp256k1.n ≤ P.leafCount ∧ 256 ≤ P.depth := by
  have h := fooling_family_lower_bound P (fun x y => decide (x = y)) hP id id true
    (fun _ => by simp) (fun i j hij => Or.inl (by simpa using hij))
  rw [Secp256k1.card_subgroup] at h
  exact ⟨h.1, Nat.succ_le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (two_pow_255_lt_order.trans_le h.2))⟩

theorem secp256k1_compressed_pubkey_eq_comm_ge_256
    (P : CommProtocol (Cube 257) (Cube 257) Bool)
    (hP : ∀ x y : Secp256k1.Subgroup,
      P.eval (encodeCompressedSecpPoint x) (encodeCompressedSecpPoint y) =
        decide (encodeCompressedSecpPoint x = encodeCompressedSecpPoint y)) :
    Secp256k1.n ≤ P.leafCount ∧ 256 ≤ P.depth := by
  have h := secp256k1_pubkey_eq_comm_ge_256
    (P.comap encodeCompressedSecpPoint encodeCompressedSecpPoint) (fun x y => by
      rw [CommProtocol.eval_comap, hP]
      congr 1
      exact propext encodeCompressedSecpPoint_injective.eq_iff)
  simpa using h

private def keyOfNat (a : ℕ) : Secp256k1.Subgroup := (a : ZMod Secp256k1.n) • Secp256k1.gen

private theorem sum_key_lsb (a b : ℕ) :
    secpDlog (keyOfNat a + keyOfNat b) = (a + b) % Secp256k1.n := by
  unfold keyOfNat secpDlog
  rw [← add_smul, ← Nat.cast_add]
  change (Secp256k1.scalarEquiv.symm (Secp256k1.scalarEquiv
    ((a + b : ℕ) : ZMod Secp256k1.n))).val = _
  rw [Equiv.symm_apply_apply, ZMod.val_natCast]

/-- The antidiagonal is a fooling set: exactly one of the two opposite cross sums wraps. -/
theorem secp256k1_split_key_sum_lsb_comm_ge_256
    (P : CommProtocol Secp256k1.Subgroup Secp256k1.Subgroup Bool)
    (hP : ∀ x y, P.eval x y = decide (secpDlog (x + y) % 2 = 1)) :
    Secp256k1.n ≤ P.leafCount ∧ 256 ≤ P.depth := by
  let N := Secp256k1.n
  have hodd : N % 2 = 1 := by decide
  let a (i : Fin N) := keyOfNat i.val
  let b (i : Fin N) := keyOfNat (N - 1 - i.val)
  have diag (i : Fin N) : decide (secpDlog (a i + b i) % 2 = 1) = false := by
    have hi := i.isLt
    change i.val < N at hi
    have he : i.val + (N - 1 - i.val) = N - 1 := by omega
    simp only [a, b, sum_key_lsb, he]
    change decide (((N - 1) % N) % 2 = 1) = false
    rw [Nat.mod_eq_of_lt (show N - 1 < N by omega)]
    exact decide_eq_false (by omega)
  have cross (i j : Fin N) (hij : i.val < j.val) :
      decide (secpDlog (a i + b j) % 2 = 1) ≠ false ∨
      decide (secpDlog (a j + b i) % 2 = 1) ≠ false := by
    have hi := i.isLt
    have hj := j.isLt
    change i.val < N at hi
    change j.val < N at hj
    let u := i.val + (N - 1 - j.val)
    let v := j.val + (N - 1 - i.val)
    have hu : u < N := by dsimp [u]; omega
    have hv : N ≤ v := by dsimp [v]; omega
    have hv' : v - N < N := by dsimp [v]; omega
    have hsum : u + (v - N) = N - 2 := by dsimp [u, v]; omega
    change decide (secpDlog (keyOfNat i.val + keyOfNat (N - 1 - j.val)) % 2 = 1) ≠ false ∨
      decide (secpDlog (keyOfNat j.val + keyOfNat (N - 1 - i.val)) % 2 = 1) ≠ false
    rw [sum_key_lsb, sum_key_lsb]
    change decide ((u % N) % 2 = 1) ≠ false ∨ decide ((v % N) % 2 = 1) ≠ false
    rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_sub_mod hv, Nat.mod_eq_of_lt hv']
    simp only [ne_eq, decide_eq_false_iff_not, not_not]
    omega
  have h := fooling_family_lower_bound P _ hP a b false diag (fun i j hij => by
    rcases lt_or_gt_of_ne (fun he => hij (Fin.ext he)) with h | h
    · exact cross i j h
    · exact (cross j i h).symm)
  rw [Fintype.card_fin] at h
  exact ⟨h.1, Nat.succ_le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (two_pow_255_lt_order.trans_le h.2))⟩

/-- The public keys of all 255-bit scalars, including the identity for scalar zero. -/
abbrev ShortKeys := {P : Secp256k1.Subgroup // secpDlog P < 2 ^ 255}

noncomputable def shortKeyEquiv : Cube 255 ≃ ShortKeys where
  toFun x := ⟨decodeNat x • Secp256k1.gen, by
    have hx := NaturalProofs.decodeNat_lt_two_pow x
    rw [secpDlog_nsmul_gen (hx.trans two_pow_255_lt_order)]
    exact hx⟩
  invFun P := encodeNat 255 (secpDlog P.val)
  left_inv x := by
    dsimp
    rw [secpDlog_nsmul_gen ((NaturalProofs.decodeNat_lt_two_pow x).trans two_pow_255_lt_order),
      encodeNat_decodeNat]
  right_inv P := by
    apply Subtype.ext
    dsimp
    rw [decodeNat_encodeNat _ _ P.property, secpDlog_smul_gen]

noncomputable instance : Fintype ShortKeys := Fintype.ofEquiv _ shortKeyEquiv

theorem shortKeys_card : Fintype.card ShortKeys = 2 ^ 255 :=
  (Fintype.card_congr shortKeyEquiv.symm).trans (cube_card 255)

noncomputable def splitKeyInnerProd (P : ShortKeys) (r : Cube 255) : Bool :=
  innerProdMod2 (encodeNat 255 (secpDlog P.val)) r

@[simp] theorem splitKeyInnerProd_shortKeyEquiv (x r : Cube 255) :
    splitKeyInnerProd (shortKeyEquiv x) r = innerProdMod2 x r :=
  congrArg (fun y => innerProdMod2 y r) (shortKeyEquiv.symm_apply_apply x)

private theorem shortKey_correlation (P : CommProtocol ShortKeys (Cube 255) Bool) :
    correlation (P.comap shortKeyEquiv id).eval innerProdMod2 =
      correlation P.eval splitKeyInnerProd := by
  classical
  unfold correlation
  calc
    _ = ∑ x : Cube 255, ∑ y : Cube 255,
        boolSign (P.eval (shortKeyEquiv x) y) * boolSign (splitKeyInnerProd (shortKeyEquiv x) y) := by
      simp only [CommProtocol.eval_comap, id_eq, splitKeyInnerProd_shortKeyEquiv]
    _ = _ := Equiv.sum_comp shortKeyEquiv
      (fun x => ∑ y, boolSign (P.eval x y) * boolSign (splitKeyInnerProd x y))

/-- The thresholds are correlations for uniform success of 1/2 + 2⁻⁶⁴ and 3/4. -/
theorem secp256k1_split_key_inner_prod_distributional_comm
    (P : CommProtocol ShortKeys (Cube 255) Bool) :
    ((2 : ℤ) ^ 447 ≤ correlation P.eval splitKeyInnerProd → 64 ≤ P.depth) ∧
    ((2 : ℤ) ^ 509 ≤ correlation P.eval splitKeyInnerProd → 126 ≤ P.depth) ∧
    ((∀ x y, P.eval x y = splitKeyInnerProd x y) → 255 ≤ P.depth) := by
  let Q := P.comap shortKeyEquiv id
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simpa [Q] using (innerProd_leaves_of_correlation (d := 64) (k := 383) (by decide) Q
      ((shortKey_correlation P).symm ▸ h)).2
  · simpa [Q] using (innerProd_leaves_of_correlation (d := 126) (k := 383) (by decide) Q
      ((shortKey_correlation P).symm ▸ h)).2
  · simpa [Q] using (innerProd_exact_comm_lower Q (fun x y => by simp [Q, h])).2

end RhoFloor.CommunicationFloor
