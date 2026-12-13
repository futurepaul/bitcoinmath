module

public import RhoFloor.CommunicationFloor
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Multiparty number-on-forehead communication and generalized inner product

The number of players is written as `d + 1` in the cube bounds. The first `d`
inputs are independently duplicated and the last input is averaged inside the
absolute value. Tensorization evaluates this expression exactly for GIP.

Circuit protocols broadcast all player subtotals. For the size bound we count
their possible values directly, avoiding the rounding cost of binary messages.
A public-key variable can be any Boolean observation of a single party's key.
-/

@[expose] public section

namespace RhoFloor.MultipartyNOFFloor

open Finset
open scoped BigOperators
noncomputable section

variable {k : ℕ} {X O Y : Type*}

/-! ## Public transcripts and monochromatic cylinder intersections -/

abbrev Inputs (k : ℕ) (X : Type*) := Fin k → X

def dependsOnlyOnOthers (p : Fin k) (m : Inputs k X → Y) : Prop :=
  ∀ x y, (∀ i, i ≠ p → x i = y i) → m x = m y

def Cylinder (p : Fin k) (S : Set (Inputs k X)) : Prop :=
  ∀ x y, (∀ i, i ≠ p → x i = y i) → (x ∈ S ↔ y ∈ S)

structure Factors (k : ℕ) (X : Type*) where
  test : Fin k → Inputs k X → Bool
  localTest : ∀ p, dependsOnlyOnOthers p (test p)

def Factors.cell (g : Factors k X) : Set (Inputs k X) := {x | ∀ p, g.test p x = true}

def IsCylinderIntersection (C : Set (Inputs k X)) : Prop := ∃ g : Factors k X, C = g.cell

theorem Factors.cylinder (g : Factors k X) (p : Fin k) : Cylinder p {x | g.test p x = true} := by
  intro x y h
  simp only [Set.mem_ofPred_eq, g.localTest p x y h]

private def trivialFactors : Factors k X := ⟨fun _ _ => true, fun _ _ _ _ => rfl⟩

instance : Nonempty (Factors k X) := ⟨trivialFactors⟩

instance [Finite X] : Finite (Factors k X) :=
  Finite.of_injective Factors.test (fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl)

private def Factors.restrict (g : Factors k X) (p : Fin k) (m : Inputs k X → Bool)
    (hm : dependsOnlyOnOthers p m) (b : Bool) : Factors k X where
  test i x := g.test i x && (if i = p then decide (m x = b) else true)
  localTest i x y h := by
    dsimp only
    rw [g.localTest i x y h]
    by_cases hi : i = p
    · subst i
      rw [hm x y h]
    · simp [hi]

private theorem Factors.mem_restrict (g : Factors k X) (p : Fin k) (m : Inputs k X → Bool)
    (hm : dependsOnlyOnOthers p m) (b : Bool) (x : Inputs k X) :
    x ∈ (g.restrict p m hm b).cell ↔ x ∈ g.cell ∧ m x = b := by
  simp only [cell, Set.mem_ofPred_eq, restrict, Bool.and_eq_true]
  constructor
  · intro h
    exact ⟨fun i => (h i).1, by simpa using (h p).2⟩
  · rintro ⟨h, hb⟩ i
    simp [h, hb]

inductive NOFProtocol (k : ℕ) (X O : Type*) where
  | leaf (value : O)
  | node (speaker : Fin k) (msg : Inputs k X → Bool) (visible : dependsOnlyOnOthers speaker msg)
      (yes no : NOFProtocol k X O)

namespace NOFProtocol

def eval : NOFProtocol k X O → Inputs k X → O
  | .leaf z, _ => z
  | .node _ m _ l r, x => if m x then l.eval x else r.eval x

def depth : NOFProtocol k X O → ℕ
  | .leaf _ => 0
  | .node _ _ _ l r => max l.depth r.depth + 1

def Leaf : NOFProtocol k X O → Type
  | .leaf _ => Unit
  | .node _ _ _ l r => l.Leaf ⊕ r.Leaf

instance (P : NOFProtocol k X O) : Fintype P.Leaf :=
  match P with
  | .leaf _ => inferInstanceAs (Fintype Unit)
  | .node _ _ _ l r =>
    letI := instFintypeLeaf l
    letI := instFintypeLeaf r
    inferInstanceAs (Fintype (l.Leaf ⊕ r.Leaf))

def label : (P : NOFProtocol k X O) → P.Leaf → O
  | .leaf z, _ => z
  | .node _ _ _ l _, .inl t => l.label t
  | .node _ _ _ _ r, .inr t => r.label t

def transcript : (P : NOFProtocol k X O) → Inputs k X → P.Leaf
  | .leaf _, _ => ()
  | .node _ m _ l r, x => if m x then .inl (l.transcript x) else .inr (r.transcript x)

theorem label_transcript (P : NOFProtocol k X O) (x : Inputs k X) :
    P.label (P.transcript x) = P.eval x := by
  induction P with
  | leaf => rfl
  | node p m hm l r hl hr => cases h : m x <;> simp [transcript, eval, label, h, hl, hr]

theorem card_leaf_le (P : NOFProtocol k X O) : Fintype.card P.Leaf ≤ 2 ^ P.depth := by
  induction P with
  | leaf => change Fintype.card Unit ≤ 2^0; decide
  | node p m hm l r hl hr =>
    rw [depth, pow_succ]
    have ha := hl.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left l.depth r.depth))
    have hb := hr.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right l.depth r.depth))
    change Fintype.card (l.Leaf ⊕ r.Leaf) ≤ _
    rw [Fintype.card_sum]
    omega

private theorem fiber (P : NOFProtocol k X O) (t : P.Leaf) :
    IsCylinderIntersection {x | P.transcript x = t} := by
  induction P with
  | leaf =>
    refine ⟨trivialFactors, ?_⟩
    ext x
    exact iff_of_true (show (() : Unit) = t from Subsingleton.elim _ _) (fun _ => rfl)
  | node p m hm l r hl hr =>
    change l.Leaf ⊕ r.Leaf at t
    cases t with
    | inl t =>
      obtain ⟨g, hg⟩ := hl t
      refine ⟨g.restrict p m hm true, ?_⟩
      ext x
      rw [Factors.mem_restrict, ← hg]
      cases h : m x <;> simp [transcript, h]; exact ⟨fun e => by injection e, congrArg _⟩
    | inr t =>
      obtain ⟨g, hg⟩ := hr t
      refine ⟨g.restrict p m hm false, ?_⟩
      ext x
      rw [Factors.mem_restrict, ← hg]
      cases h : m x <;> simp [transcript, h]; exact ⟨fun e => by injection e, congrArg _⟩

end NOFProtocol

theorem nof_partition_cylinder_intersections (P : NOFProtocol k X O) {c : ℕ} (hc : P.depth ≤ c) :
    Fintype.card P.Leaf ≤ 2 ^ c ∧
      (∀ t, IsCylinderIntersection {x | P.transcript x = t}) ∧
      ∀ x, ∃! t, P.transcript x = t ∧ P.eval x = P.label t :=
  ⟨P.card_leaf_le.trans (Nat.pow_le_pow_right (by decide) hc), P.fiber,
    fun x => ⟨_, ⟨rfl, (P.label_transcript x).symm⟩, fun _ h => h.1.symm⟩⟩

section Discrepancy
variable [Fintype X]

open Classical in
def cylinderBias (f : Inputs k X → ℝ) (g : Factors k X) : ℝ :=
  |𝔼 x, if x ∈ g.cell then f x else 0|

open Classical in
def nofDiscrepancy (f : Inputs k X → ℝ) : ℝ :=
  letI := Fintype.ofFinite (Factors k X)
  univ.sup' univ_nonempty (cylinderBias f)

private theorem bias_le (f : Inputs k X → ℝ) (g : Factors k X) :
    cylinderBias f g ≤ nofDiscrepancy f := by
  classical
  let _ := Fintype.ofFinite (Factors k X)
  exact le_sup' _ (mem_univ g)

private theorem disc_nn (f : Inputs k X → ℝ) : 0 ≤ nofDiscrepancy f :=
  (abs_nonneg _).trans (bias_le f trivialFactors)

def sign (b : Bool) : ℝ := if b then -1 else 1

def advantage (P : NOFProtocol k X Bool) (f : Inputs k X → Bool) : ℝ :=
  𝔼 x, sign (P.eval x) * sign (f x)

private theorem partition_correlation {T : Type*} [Fintype T] (tag : Inputs k X → T)
    (label : T → Bool) (cells : ∀ t, IsCylinderIntersection {x | tag x = t})
    (f : Inputs k X → ℝ) :
    (𝔼 x, sign (label (tag x)) * f x) ≤ Fintype.card T * nofDiscrepancy f := by
  classical
  let w (x : Inputs k X) (t : T) : ℝ := if tag x = t then f x else 0
  have eqn (x) : sign (label (tag x)) * f x = ∑ t, sign (label t) * w x t := by
    simp [w, mul_ite]
  have term (t : T) : sign (label t) * (𝔼 x, w x t) ≤ nofDiscrepancy f := by
    obtain ⟨g, hg⟩ := cells t
    have h : |𝔼 x, w x t| = cylinderBias f g := by
      simp [cylinderBias, ← hg, w]
    apply le_trans _ (h.symm ▸ bias_le f g)
    cases label t <;> simp [sign, le_abs_self, neg_le_abs]
  simp_rw [eqn, expect_sum_comm, ← mul_expect]
  simpa using sum_le_sum (s := univ) (fun t _ => term t)

theorem nof_distributional_lower_of_discrepancy (P : NOFProtocol k X Bool)
    (f : Inputs k X → Bool) {δ : ℝ} {c : ℕ} (hc : P.depth ≤ c) (hδ : δ ≤ advantage P f) :
    δ ≤ (2 : ℝ)^c * nofDiscrepancy (sign ∘ f) := by
  have hb := partition_correlation P.transcript P.label P.fiber (sign ∘ f)
  simp only [P.label_transcript, Function.comp_apply] at hb
  apply (hδ.trans hb).trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast
    (nof_partition_cylinder_intersections P hc).1) (disc_nn _)

theorem advantage_eq_one_sub_twice_error [Nonempty X] (P : NOFProtocol k X Bool)
    (f : Inputs k X → Bool) : advantage P f = 1 - 2 * (𝔼 x, if P.eval x = f x then (0 : ℝ) else 1) := by
  rw [mul_expect, ← Fintype.expect_const (ι := Inputs k X) (1 : ℝ), ← expect_sub_distrib]
  apply expect_congr rfl
  intro x _
  cases P.eval x <;> cases f x <;> norm_num [sign]

end Discrepancy

theorem nof_advantage_div_discrepancy_le [Fintype X] (P : NOFProtocol k X Bool)
    (f : Inputs k X → Bool) {δ : ℝ} {c : ℕ} (hc : P.depth ≤ c) (ha : δ ≤ advantage P f) :
    δ / nofDiscrepancy (sign ∘ f) ≤ (2 : ℝ)^c := by
  by_cases hz : nofDiscrepancy (sign ∘ f) = 0
  · simp [hz]
  · exact (div_le_iff₀ (lt_of_le_of_ne (disc_nn _) (Ne.symm hz))).2
      (nof_distributional_lower_of_discrepancy P f hc ha)

/-! ## Repeated Cauchy–Schwarz and the GIP cube calculation -/

section Cube
variable [Fintype X] [Nonempty X]

private theorem avg_pair {A B : Type*} [Fintype A] [Fintype B] (h : A × B → ℝ) :
    (𝔼 z, h z) = 𝔼 a, 𝔼 b, h (a,b) := by
  simpa only [univ_product_univ] using expect_product univ univ h

private theorem avg_cons {A : Type*} [Fintype A] {d : ℕ} (h : Inputs (d+1) A → ℝ) :
    (𝔼 x, h x) = 𝔼 a, 𝔼 y, h (Fin.cons a y) :=
  (Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (d+1) => A)) _ h (fun _ => rfl)).symm.trans (avg_pair _)

private theorem sq_avg {A : Type*} [Fintype A] [Nonempty A] (h : A → ℝ) :
    (𝔼 x, h x)^2 ≤ 𝔼 x, (h x)^2 := by
  simpa using expect_mul_sq_le_sq_mul_sq univ (fun _ : A => (1 : ℝ)) h

private theorem avg_pow_two {A : Type*} [Fintype A] [Nonempty A] (h : A → ℝ)
    (hn : ∀ a, 0 ≤ h a) (d : ℕ) : (𝔼 a, h a)^(2^d) ≤ 𝔼 a, (h a)^(2^d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    simp only [pow_succ 2 d, pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg (expect_nonneg (fun a _ => hn a)) _) ih 2).trans (sq_avg _)

def duplicate {d : ℕ} (f : Inputs (d+1) X → ℝ) (z : X × X) (y : Inputs d X) : ℝ :=
  f (Fin.cons z.1 y) * f (Fin.cons z.2 y)

/-- Peeling a row samples two independent copies. After all duplications the
inner absolute mean is over the one remaining row. -/
def cubeNorm : (d : ℕ) → (Inputs (d+1) X → ℝ) → ℝ
  | 0, f => |𝔼 x, f x|
  | d+1, f => 𝔼 z : X × X, cubeNorm d (duplicate f z)

private def Factors.pair {d : ℕ} (g : Factors (d+1) X) (z : X × X) : Factors d X where
  test i y := g.test i.succ (Fin.cons z.1 y) && g.test i.succ (Fin.cons z.2 y)
  localTest i x y h := by
    have ht (a : X) : g.test i.succ (Fin.cons a x) = g.test i.succ (Fin.cons a y) := by
      apply g.localTest
      intro j hj
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact h j (fun e => hj (congrArg Fin.succ e))
    simp only [ht]

private theorem peeling {d : ℕ} (f : Inputs (d+1) X → ℝ) (g : Factors (d+1) X) :
    cylinderBias f g ^ 2 ≤ 𝔼 z : X × X, cylinderBias (duplicate f z) (g.pair z) := by
  classical
  let a₀ := Classical.choice ‹Nonempty X›
  let s (y : Inputs d X) : ℝ := if g.test 0 (Fin.cons a₀ y) then 1 else 0
  let t (a : X) (y : Inputs d X) : ℝ :=
    if ∀ i : Fin d, g.test i.succ (Fin.cons a y) = true then f (Fin.cons a y) else 0
  have factor (a : X) (y : Inputs d X) :
      (if Fin.cons a y ∈ g.cell then f (Fin.cons a y) else 0) = s y * t a y := by
    have h := g.localTest 0 (Fin.cons a y) (Fin.cons a₀ y) (by
      intro j hj
      cases j using Fin.cases <;> simp_all)
    simp only [Factors.cell, Set.mem_ofPred_eq, Fin.forall_fin_succ, h, s, t]
    split_ifs <;> simp_all
  have prod (z : X × X) (y : Inputs d X) : t z.1 y * t z.2 y =
      (if y ∈ (g.pair z).cell then duplicate f z y else 0) := by
    simp only [Factors.cell, Factors.pair, Set.mem_ofPred_eq, Bool.and_eq_true,
      forall_and, t, duplicate]
    split_ifs <;> simp_all
  have hs : (𝔼 y, s y ^ 2) ≤ 1 := by
    apply expect_le univ_nonempty
    intro y _
    simp only [s]
    split <;> norm_num
  rw [cylinderBias, sq_abs, avg_cons]
  simp_rw [factor]
  rw [expect_comm]
  simp_rw [← mul_expect]
  calc
    _ ≤ (𝔼 y, s y ^ 2) * (𝔼 y, (𝔼 a, t a y)^2) := expect_mul_sq_le_sq_mul_sq ..
    _ ≤ 1 * (𝔼 y, (𝔼 a, t a y)^2) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = 𝔼 z : X × X, 𝔼 y, t z.1 y * t z.2 y := by
      rw [one_mul, expect_comm]
      apply expect_congr rfl
      intro y _
      rw [sq, Fintype.expect_mul_expect, avg_pair]
    _ ≤ _ := by
      apply expect_le_expect
      intro z _
      simp_rw [prod]
      exact le_abs_self _

theorem bns_cylinder_bias_pow_le_cube_norm {d : ℕ} (f : Inputs (d+1) X → ℝ)
    (g : Factors (d+1) X) : cylinderBias f g ^ (2^d) ≤ cubeNorm d f := by
  classical
  induction d with
  | zero =>
    let x₀ : Inputs 1 X := fun _ => Classical.choice ‹Nonempty X›
    have h (x : Inputs 1 X) : x ∈ g.cell ↔ x₀ ∈ g.cell := by
      have eqt (i : Fin 1) := g.localTest i x x₀ (fun j hj => (hj (Fin.ext (by omega))).elim)
      simp only [Factors.cell, Set.mem_ofPred_eq, eqt]
    simp only [pow_zero, pow_one, cylinderBias, cubeNorm]
    simp_rw [h]
    split_ifs <;> simp
  | succ d ih =>
    rw [pow_succ', pow_mul]
    apply (pow_le_pow_left₀ (sq_nonneg _) (peeling f g) _).trans
    apply (avg_pow_two _ (fun _ => abs_nonneg _) d).trans
    exact expect_le_expect (fun z _ => ih _ _)

theorem bns_discrepancy_pow_le {d : ℕ} (f : Inputs (d+1) X → ℝ) :
    nofDiscrepancy f ^ (2^d) ≤ cubeNorm d f := by
  classical
  let _ := Fintype.ofFinite (Factors (d+1) X)
  obtain ⟨g, _, hg⟩ := exists_mem_eq_sup' univ_nonempty (cylinderBias f)
  change (univ.sup' _ (cylinderBias f)) ^ _ ≤ _
  rw [hg]
  exact bns_cylinder_bias_pow_le_cube_norm f g

end Cube

private theorem avg_tensor {A B T : Type*} [Fintype A] [Fintype B] [Fintype T]
    (e : T ≃ A × B) (h : T → ℝ) (f : A → ℝ) (g : B → ℝ)
    (he : ∀ t, h t = f (e t).1 * g (e t).2) :
    (𝔼 t, h t) = (𝔼 a, f a) * (𝔼 b, g b) := by
  rw [Fintype.expect_mul_expect, ← avg_pair (fun z : A × B => f z.1 * g z.2)]
  exact Fintype.expect_equiv e _ _ he

private theorem map_cons {A B : Type*} {d : ℕ} (u : A → B) (a : A) (x : Inputs d A) :
    (fun i => u (Fin.cons (α := fun _ => A) a x i)) = Fin.cons (α := fun _ => B) (u a) (fun i => u (x i)) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem cubeNorm_tensor {A B T : Type*} [Fintype A] [Fintype B] [Fintype T]
    (e : T ≃ A × B) (d : ℕ) (h : Inputs (d+1) T → ℝ)
    (f : Inputs (d+1) A → ℝ) (g : Inputs (d+1) B → ℝ)
    (he : ∀ x, h x = f (fun i => (e (x i)).1) * g (fun i => (e (x i)).2)) :
    cubeNorm d h = cubeNorm d f * cubeNorm d g := by
  induction d with
  | zero =>
    let E := (Equiv.piCongrRight (fun _ : Fin 1 => e)).trans
      (Equiv.arrowProdEquivProdArrow (Fin 1) (fun _ => A) (fun _ => B))
    simp only [cubeNorm, avg_tensor E h f g he, abs_mul]
  | succ d ih =>
    simp only [cubeNorm]
    let E := (Equiv.prodCongr e e).trans (Equiv.prodProdProdComm A B A B)
    apply avg_tensor E
    intro z
    apply ih
    intro y
    simp only [duplicate, he]
    rw [map_cons (fun a => (e a).1), map_cons (fun a => (e a).2),
      map_cons (fun a => (e a).1), map_cons (fun a => (e a).2)]
    exact mul_mul_mul_comm ..

private theorem cube_one (X : Type*) [Fintype X] [Nonempty X] (d : ℕ) :
    cubeNorm d (fun _ : Inputs (d+1) X => 1) = 1 := by
  induction d with
  | zero => simp [cubeNorm]
  | succ d ih =>
    have h (z : X × X) : duplicate (fun _ : Inputs (d+2) X => 1) z = fun _ => 1 := by funext y; simp [duplicate]
    simp [cubeNorm, h, ih]

def column (x : Inputs k Bool) : Bool := decide (∀ i, x i = true)

/-- Parity of the columnwise conjunctions. -/
def GIP (k : ℕ) : (n : ℕ) → Inputs k (Fin n → Bool) → Bool
  | 0, _ => false
  | n+1, x => xor (column (fun i => x i 0)) (GIP k n (fun i j => x i j.succ))

def gipSigned (k n : ℕ) := sign ∘ GIP k n

private theorem sign_xor (a b : Bool) : sign (xor a b) = sign a * sign b := by
  cases a <;> cases b <;> norm_num [sign]

private theorem avg_bool (f : Bool → ℝ) : (𝔼 b, f b) = (f false + f true)/2 := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
  simp [add_comm]

private theorem cube_column (d : ℕ) :
    cubeNorm d (sign ∘ @column (d+1)) = 1 - (1/2 : ℝ)^d := by
  induction d with
  | zero =>
    rw [cubeNorm, avg_cons, avg_bool]
    simp [column, Fin.forall_fin_succ, sign]
  | succ d ih =>
    rw [cubeNorm, avg_pair, avg_bool, avg_bool, avg_bool]
    have diag (a : Bool) : duplicate (sign ∘ @column (d+2)) (a,a) = fun _ => 1 := by
      funext y
      simp only [duplicate, Function.comp_apply, sign]
      split <;> norm_num
    have off (a b : Bool) (hab : a ≠ b) :
        duplicate (sign ∘ @column (d+2)) (a,b) = sign ∘ @column (d+1) := by
      funext y
      cases a <;> cases b <;> simp_all [duplicate, column, Fin.forall_fin_succ, sign]
    rw [diag, diag, off false true (by decide), off true false (by decide), cube_one, ih, pow_succ]
    ring

theorem gip_cube_norm (d n : ℕ) :
    cubeNorm d (gipSigned (d+1) n) = (1 - (1/2 : ℝ)^d)^n := by
  induction n with
  | zero => simpa [gipSigned, GIP, Function.comp_def, sign] using cube_one (Fin 0 → Bool) d
  | succ n ih =>
    rw [cubeNorm_tensor (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).symm d (gipSigned (d+1) (n+1))
      (sign ∘ column) (gipSigned (d+1) n) (fun x => sign_xor _ _), cube_column, ih, pow_succ']

/-- Explicit cube corner. The last player's input stays fixed. -/
def corner : (d : ℕ) → (Fin d → X × X) → (Fin d → Bool) → X → Inputs (d+1) X
  | 0, _, _, a => fun _ => a
  | d+1, z, u, a => Fin.cons (if u 0 then (z 0).2 else (z 0).1)
      (corner d (Fin.tail z) (Fin.tail u) a)

def slice [Fintype X] (d : ℕ) (f : Inputs (d+1) X → ℝ) (z : Fin d → X × X) : ℝ :=
  |𝔼 a, ∏ u : Fin d → Bool, f (corner d z u a)|

private theorem prod_cons {d : ℕ} (h : Inputs (d+1) Bool → ℝ) :
    (∏ x, h x) = (∏ u, h (Fin.cons true u)) * (∏ u, h (Fin.cons false u)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (d+1) => Bool)).prod_comp h, Fintype.prod_prod_type,
    Fintype.prod_bool]
  rfl

private theorem slice_succ [Fintype X] {d : ℕ} (f : Inputs (d+2) X → ℝ)
    (z : Fin (d+1) → X × X) : slice (d+1) f z = slice d (duplicate f (z 0)) (Fin.tail z) := by
  unfold slice
  congr 1
  apply expect_congr rfl
  intro a _
  rw [prod_cons]
  simp only [corner, Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, ite_false, ite_true,
    duplicate, prod_mul_distrib]
  exact mul_comm _ _

private theorem slice_zero [Fintype X] (f : Inputs 1 X → ℝ) (z : Fin 0 → X × X) :
    slice 0 f z = cubeNorm 0 f := by
  unfold slice cubeNorm
  simp only [Fintype.prod_unique, corner]
  congr 1
  exact Fintype.expect_equiv (Equiv.funUnique (Fin 1) X).symm _ _ (fun _ => rfl)

theorem cubeNorm_eq_expect_slice [Fintype X] (d : ℕ) (f : Inputs (d+1) X → ℝ) :
    cubeNorm d f = 𝔼 z, slice d f z := by
  induction d with
  | zero => simp [slice_zero]
  | succ d ih =>
    rw [cubeNorm, avg_cons]
    apply expect_congr rfl
    intro z _
    rw [ih]
    apply expect_congr rfl
    intro zs _
    simp [slice_succ]

theorem bns_explicit_cube_bound [Fintype X] [Nonempty X] (d : ℕ) (f : Inputs (d+1) X → ℝ) :
    nofDiscrepancy f ^ (2^d) ≤ 𝔼 z, |𝔼 a, ∏ u : Fin d → Bool, f (corner d z u a)| :=
  (bns_discrepancy_pow_le f).trans_eq (cubeNorm_eq_expect_slice d f)


private theorem corner_map {A B : Type*} (v : A → B) (d : ℕ) (z : Fin d → A × A)
    (u : Fin d → Bool) (a : A) :
    (fun i => v (corner d z u a i)) =
      corner d (fun i => (v (z i).1, v (z i).2)) u (v a) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [corner, map_cons v, ih]
    split <;> rfl

private theorem slice_tensor {A B T : Type*} [Fintype A] [Fintype B] [Fintype T]
    (e : T ≃ A × B) (d : ℕ) (h : Inputs (d+1) T → ℝ)
    (f : Inputs (d+1) A → ℝ) (g : Inputs (d+1) B → ℝ)
    (he : ∀ x, h x = f (fun i => (e (x i)).1) * g (fun i => (e (x i)).2))
    (z : Fin d → T × T) :
    slice d h z = slice d f (fun i => ((e (z i).1).1, (e (z i).2).1)) *
      slice d g (fun i => ((e (z i).1).2, (e (z i).2).2)) := by
  unfold slice
  rw [← abs_mul]
  congr 1
  apply avg_tensor e
  intro a
  simp only [he, corner_map (fun t => (e t).1), corner_map (fun t => (e t).2), prod_mul_distrib]

private theorem slice_one [Fintype X] [Nonempty X] (d : ℕ) (z : Fin d → X × X) :
    slice d (fun _ => 1) z = 1 := by simp [slice]

open Classical in
private theorem slice_column (d : ℕ) (z : Fin d → Bool × Bool) :
    slice d (sign ∘ @column (d+1)) z = if ∃ i, (z i).1 = (z i).2 then 1 else 0 := by
  induction d with
  | zero =>
    rw [slice_zero, cube_column]
    simp
  | succ d ih =>
    simp only [slice_succ, Fin.exists_fin_succ]
    by_cases hz : (z 0).1 = (z 0).2
    · have he : duplicate (sign ∘ @column (d+2)) (z 0) = fun _ => 1 := by
        funext y
        simp only [duplicate, hz, Function.comp_apply, sign]
        split <;> norm_num
      simp [he, slice_one, hz]
    · have he : duplicate (sign ∘ @column (d+2)) (z 0) = sign ∘ @column (d+1) := by
        funext y
        rcases h0 : z 0 with ⟨a,b⟩
        simp [h0] at hz
        cases a <;> cases b <;> simp_all [duplicate, Function.comp_def, column, Fin.forall_fin_succ, sign]
      simp [he, ih, hz, Fin.tail]
      by_cases h : ∃ i : Fin d, (z i.succ).1 = (z i.succ).2 <;> simp [h]

open Classical in
/-- The inner absolute mean is one precisely when each bit position has an equal
pair in at least one duplicated row. -/
theorem gip_cube_inner (d n : ℕ) (z : Fin d → (Fin n → Bool) × (Fin n → Bool)) :
    slice d (gipSigned (d+1) n) z =
      if ∀ j, ∃ i, (z i).1 j = (z i).2 j then 1 else 0 := by
  induction n with
  | zero =>
    change slice d (fun _ => (1:ℝ)) z = _
    simp [slice_one]
  | succ n ih =>
    rw [slice_tensor (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).symm d
      (gipSigned (d+1) (n+1)) (sign ∘ column) (gipSigned (d+1) n) (fun x => sign_xor _ _) z,
      slice_column, ih]
    simp only [Fin.forall_fin_succ]
    change (if ∃ i, (z i).1 0 = (z i).2 0 then (1:ℝ) else 0) *
        (if ∀ j : Fin n, ∃ i, (z i).1 j.succ = (z i).2 j.succ then 1 else 0) = _
    split_ifs <;> simp_all


theorem gip_nof_discrepancy_pow_le (d n : ℕ) :
    nofDiscrepancy (gipSigned (d+1) n) ^ (2^d) ≤ (1 - (1/2 : ℝ)^d)^n :=
  (bns_discrepancy_pow_le _).trans_eq (gip_cube_norm d n)

theorem gip_nof_dist_comm_lower {d n c : ℕ} (P : NOFProtocol (d+1) (Fin n → Bool) Bool)
    (hc : P.depth ≤ c) {δ : ℝ} (hpos : 0 ≤ δ) (ha : δ ≤ advantage P (GIP (d+1) n)) :
    δ^(2^d) ≤ (2 : ℝ)^(c * 2^d) * (1 - (1/2 : ℝ)^d)^n := by
  have h := pow_le_pow_left₀ hpos (nof_distributional_lower_of_discrepancy P _ hc ha) (2^d)
  rw [mul_pow, ← pow_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (gip_nof_discrepancy_pow_le d n) (by positivity))


private theorem exact_adv [Fintype X] [Nonempty X] (P : NOFProtocol k X Bool)
    (f : Inputs k X → Bool) (h : ∀ x, P.eval x = f x) : advantage P f = 1 := by
  simp [advantage_eq_one_sub_twice_error, h]

theorem nof_exact_lower_of_discrepancy [Fintype X] [Nonempty X]
    (P : NOFProtocol k X Bool) (f : Inputs k X → Bool) (h : ∀ x, P.eval x = f x) :
    1 / nofDiscrepancy (sign ∘ f) ≤ (2 : ℝ)^P.depth := by
  have hl := nof_distributional_lower_of_discrepancy P f le_rfl (exact_adv P f h).ge
  by_cases hz : nofDiscrepancy (sign ∘ f) = 0
  · simp [hz]
  · exact (div_le_iff₀ (lt_of_le_of_ne (disc_nn _) (Ne.symm hz))).2 hl

private theorem count_floor {L d n : ℕ}
    (h : 1 ≤ (L : ℝ)^(2^d) * (1 - (1/2 : ℝ)^d)^n) :
    2^n ≤ L^(4^d) := by
  let M := 2^d
  let t := (1/2 : ℝ)^d
  have ht : 0 ≤ t := by positivity
  have ht' : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hMt : (M : ℝ) * t = 1 := by simp [M, t]
  have hplus : 2 ≤ (1+t)^M := by linarith [one_add_mul_le_pow (show -2 ≤ t by linarith) M]
  have hhalf : 2 * (1-t)^M ≤ 1 := calc
    _ ≤ (1+t)^M * (1-t)^M := mul_le_mul_of_nonneg_right hplus (pow_nonneg (by linarith) _)
    _ = ((1+t)*(1-t))^M := (mul_pow ..).symm
    _ ≤ 1 := pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg t])
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h M
  change 1^M ≤ ((L:ℝ)^M * (1-t)^n)^M at hp
  rw [one_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm n M, pow_mul (1-t)] at hp
  have aux := mul_le_mul_of_nonneg_right hp (show 0 ≤ (2:ℝ)^n by positivity)
  have hh : (2*(1-t)^M)^n ≤ 1 := pow_le_one₀ (mul_nonneg (by norm_num) (pow_nonneg (by linarith) _)) hhalf
  rw [mul_pow] at hh
  have res : (2:ℝ)^n ≤ (L:ℝ)^(M*M) := calc
    _ ≤ (L:ℝ)^(M*M) * ((2:ℝ)^n * ((1-t)^M)^n) := by simpa only [one_mul, mul_assoc, mul_comm (((1-t)^M)^n)] using aux
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hh
  have hm : M*M = 4^d := by simp [M, ← mul_pow]
  rw [hm] at res
  exact_mod_cast res

theorem gip_nof_exact_comm_lower {d n c : ℕ} (P : NOFProtocol (d+1) (Fin n → Bool) Bool)
    (hc : P.depth ≤ c) (h : ∀ x, P.eval x = GIP (d+1) n x) : n ≤ 4^d * c := by
  have hl := gip_nof_dist_comm_lower P hc (by norm_num : (0:ℝ) ≤ 1) (exact_adv P _ h).ge
  rw [one_pow, pow_mul] at hl
  have hn := count_floor (L := 2^c) (d := d) (n := n) (by exact_mod_cast hl)
  rw [← pow_mul, mul_comm] at hn
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hn

/-- Finite public coins with an arbitrary probability mass function. -/
theorem gip_nof_randomized_lower {S : Type*} [Fintype S] {d n c : ℕ}
    (P : S → NOFProtocol (d+1) (Fin n → Bool) Bool) (w : S → ℝ)
    (hw : ∀ s, 0 ≤ w s) (hs : ∑ s, w s = 1) (hc : ∀ s, (P s).depth ≤ c)
    {δ : ℝ} (hpos : 0 ≤ δ) (ha : δ ≤ ∑ s, w s * advantage (P s) (GIP (d+1) n)) :
    δ^(2^d) ≤ (2 : ℝ)^(c * 2^d) * (1 - (1/2 : ℝ)^d)^n := by
  have hb := ha.trans (sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left
    (nof_distributional_lower_of_discrepancy (P s) _ (hc s) le_rfl) (hw s)))
  rw [← sum_mul, hs, one_mul] at hb
  have h := pow_le_pow_left₀ hpos hb (2^d)
  rw [mul_pow, ← pow_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (gip_nof_discrepancy_pow_le d n) (by positivity))


/-! ## Symmetric functions of bounded-width conjunctions -/

/-- A gate contains signed literals. The sign is the value that makes the literal true. -/
structure SymAndCircuit (k n : ℕ) where
  size : ℕ
  lits : Fin size → Finset (Fin n × Bool)
  fanin : ∀ j, (lits j).card ≤ k - 1
  top : ℕ → Bool

namespace SymAndCircuit
variable {v : ℕ}

def gate (C : SymAndCircuit k v) (j : Fin C.size) (x : Fin v → Bool) : Bool :=
  decide (∀ l ∈ C.lits j, x l.1 = l.2)

def eval (C : SymAndCircuit k v) (x : Fin v → Bool) : Bool :=
  C.top (∑ j, (C.gate j x).toNat)

/-- Variables in the same block can be arbitrary local observations of one input. -/
def input (owner : Fin v → Fin k) (readBit : Fin v → X → Bool) (x : Inputs k X) (i : Fin v) : Bool :=
  readBit i (x (owner i))

theorem missing_player {d : ℕ} (C : SymAndCircuit (d+1) v) (owner : Fin v → Fin (d+1))
    (j : Fin C.size) : ∃ p, ∀ l ∈ C.lits j, owner l.1 ≠ p := by
  classical
  let s := (C.lits j).image (fun l => owner l.1)
  have hs : s.card < Fintype.card (Fin (d+1)) := by
    have h := (card_image_le (s := C.lits j) (f := fun l => owner l.1)).trans (C.fanin j)
    simpa [s] using Nat.lt_succ_of_le h
  have hex : ∃ p, p ∉ s := by
    by_contra! hall
    have hu : s = univ := eq_univ_of_forall hall
    simp [hu] at hs
  obtain ⟨p, hp⟩ := hex
  exact ⟨p, fun l hl he => hp (he ▸ mem_image_of_mem _ hl)⟩

variable {d : ℕ} (C : SymAndCircuit (d+1) v) (owner : Fin v → Fin (d+1))
  (readBit : Fin v → X → Bool)

def speaker (j : Fin C.size) := Classical.choose (C.missing_player owner j)

def subtotal (p : Fin (d+1)) (x : Inputs (d+1) X) : ℕ :=
  ∑ j, if C.speaker owner j = p then (C.gate j (input owner readBit x)).toNat else 0

theorem subtotal_local (p : Fin (d+1)) : dependsOnlyOnOthers p (C.subtotal owner readBit p) := by
  intro x y h
  apply sum_congr rfl
  intro j _
  split
  · rename_i he
    have ht (l) (hl : l ∈ C.lits j) : input owner readBit x l.1 = input owner readBit y l.1 := by
      unfold input
      rw [h _ (he ▸ Classical.choose_spec (C.missing_player owner j) l hl)]
    have eq : (∀ l ∈ C.lits j, input owner readBit x l.1 = l.2) ↔
        ∀ l ∈ C.lits j, input owner readBit y l.1 = l.2 := by
      constructor <;> intro H l hl
      · rw [← ht l hl]; exact H l hl
      · rw [ht l hl]; exact H l hl
    simp only [gate, eq]
  · rfl

theorem subtotal_le (p : Fin (d+1)) (x : Inputs (d+1) X) : C.subtotal owner readBit p x ≤ C.size := by
  unfold subtotal
  calc
    _ ≤ ∑ _ : Fin C.size, 1 := by
      apply sum_le_sum
      intro j _
      split <;> simp [Bool.toNat_le]
    _ = _ := by simp

theorem top_subtotals (x : Inputs (d+1) X) :
    C.top (∑ p, C.subtotal owner readBit p x) = C.eval (input owner readBit x) := by
  simp only [subtotal, eval, sum_comm (s := (univ : Finset (Fin (d+1)))) (t := univ),
    sum_ite_eq, mem_univ, ite_true]

end SymAndCircuit

/-- Broadcast a fixed sequence of locally computable bits. -/
private def broadcast {k : ℕ} {X : Type*} : (m : ℕ) → (p : Fin m → Fin k) →
    (b : Fin m → Inputs k X → Bool) → (∀ i, dependsOnlyOnOthers (p i) (b i)) →
    ((Fin m → Bool) → Bool) → NOFProtocol k X Bool
  | 0, _, _, _, out => .leaf (out Fin.elim0)
  | m+1, p, b, hb, out => .node (p 0) (b 0) (hb 0)
      (broadcast m (fun i => p i.succ) (fun i => b i.succ) (fun i => hb i.succ)
        (fun t => out (Fin.cons true t)))
      (broadcast m (fun i => p i.succ) (fun i => b i.succ) (fun i => hb i.succ)
        (fun t => out (Fin.cons false t)))

private theorem broadcast_spec {m : ℕ} (p : Fin m → Fin k) (b : Fin m → Inputs k X → Bool)
    (hb : ∀ i, dependsOnlyOnOthers (p i) (b i)) (out : (Fin m → Bool) → Bool) :
    (broadcast m p b hb out).depth = m ∧
      ∀ x, (broadcast m p b hb out).eval x = out (fun i => b i x) := by
  induction m with
  | zero => exact ⟨rfl, fun x => congrArg out (Subsingleton.elim _ _)⟩
  | succ m ih =>
    let branch (v : Bool) := ih (fun i => p i.succ) (fun i => b i.succ) (fun i => hb i.succ)
      (fun t => out (Fin.cons v t))
    refine ⟨by simp [broadcast, NOFProtocol.depth, (branch true).1, (branch false).1], ?_⟩
    intro x
    cases h : b 0 x <;> simp [broadcast, NOFProtocol.eval, h, (branch true).2, (branch false).2]
    all_goals apply congrArg out; funext i; cases i using Fin.cases <;> simp [h]

open CircuitDefs in
theorem symAnd_to_nof {d v : ℕ} (C : SymAndCircuit (d+1) v)
    (owner : Fin v → Fin (d+1)) (readBit : Fin v → X → Bool) :
    ∃ P : NOFProtocol (d+1) X Bool, P.depth = (d+1) * Nat.clog 2 (C.size+1) ∧
      ∀ x, P.eval x = C.eval (SymAndCircuit.input owner readBit x) := by
  let w := Nat.clog 2 (C.size+1)
  let E : Fin (d+1) × Fin w ≃ Fin ((d+1)*w) := finProdFinEquiv
  let p i := (E.symm i).1
  let b i (x : Inputs (d+1) X) := encodeNat w (C.subtotal owner readBit (p i) x) (E.symm i).2
  have hb i : dependsOnlyOnOthers (p i) (b i) := fun x y h =>
    congrArg (fun s => encodeNat w s (E.symm i).2) (C.subtotal_local owner readBit (p i) x y h)
  let out (t : Fin ((d+1)*w) → Bool) := C.top (∑ j, decodeNat (fun i => t (E (j,i))))
  obtain ⟨hd, hv⟩ := broadcast_spec p b hb out
  refine ⟨_, hd, fun x => (hv x).trans ?_⟩
  change C.top _ = _
  rw [← C.top_subtotals owner readBit x]
  apply congrArg C.top
  apply sum_congr rfl
  intro j _
  simp only [b, p, E.symm_apply_apply]
  exact decodeNat_encodeNat _ _ (lt_of_le_of_lt (C.subtotal_le owner readBit j x)
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_pow_clog (by decide) _)))


private theorem circuit_count_bias {d v n : ℕ} (C : SymAndCircuit (d+1) v)
    (owner : Fin v → Fin (d+1)) (readBit : Fin v → (Fin n → Bool) → Bool)
    (h : ∀ x, C.eval (SymAndCircuit.input owner readBit x) = GIP (d+1) n x) :
    1 ≤ ((C.size+1 : ℕ) : ℝ)^((d+1)*2^d) * (1-(1/2 : ℝ)^d)^n := by
  classical
  let T := Fin (d+1) → Fin (C.size+1)
  let tag (x : Inputs (d+1) (Fin n → Bool)) : T :=
    fun p => ⟨_, Nat.lt_succ_of_le (C.subtotal_le owner readBit p x)⟩
  let label (t : T) := C.top (∑ p, (t p).val)
  have cell (t : T) : IsCylinderIntersection {x | tag x = t} := by
    refine ⟨⟨fun p x => decide (tag x p = t p), ?_⟩, ?_⟩
    · intro p x y hxy
      have he : tag x p = tag y p := Fin.ext (C.subtotal_local owner readBit p x y hxy)
      simp only [he]
    · ext x
      simp only [Factors.cell, Set.mem_ofPred_eq, decide_eq_true_eq]
      exact ⟨congrFun, funext⟩
  have hl := partition_correlation tag label cell (gipSigned (d+1) n)
  have ht (x) : label (tag x) = GIP (d+1) n x := (C.top_subtotals owner readBit x).trans (h x)
  have hs (x) : sign (label (tag x)) * gipSigned (d+1) n x = 1 := by
    rw [ht]
    change sign _ * sign (GIP (d+1) n x) = 1
    cases GIP (d+1) n x <;> norm_num [sign]
  simp_rw [hs, Fintype.expect_const] at hl
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hl (2^d)
  rw [one_pow, mul_pow] at hp
  have hh := hp.trans (mul_le_mul_of_nonneg_left (gip_nof_discrepancy_pow_le d n)
    (pow_nonneg (Nat.cast_nonneg (Fintype.card T)) _))
  simpa [T, Fintype.card_fun, pow_mul] using hh

theorem gip_symAnd_exp_size_lower {d v n : ℕ} (C : SymAndCircuit (d+1) v)
    (owner : Fin v → Fin (d+1)) (readBit : Fin v → (Fin n → Bool) → Bool)
    (h : ∀ x, C.eval (SymAndCircuit.input owner readBit x) = GIP (d+1) n x) :
    2^(n / ((d+1)*4^d)) ≤ C.size+1 := by
  have hh := circuit_count_bias C owner readBit h
  rw [pow_mul] at hh
  have hn := count_floor (L := (C.size+1)^(d+1)) (by exact_mod_cast hh)
  rw [← pow_mul] at hn
  apply (Nat.pow_le_pow_iff_left (show (d+1)*4^d ≠ 0 by positivity)).mp
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)).trans hn

namespace NOFProtocol

def comap (u : X → Y) : NOFProtocol k Y O → NOFProtocol k X O
  | .leaf v => .leaf v
  | .node p b hb l r => .node p (fun x => b (u ∘ x))
    (fun _ _ h => hb _ _ (fun i hi => congrArg u (h i hi))) (l.comap u) (r.comap u)

@[simp] theorem eval_comap (P : NOFProtocol k Y O) (u : X → Y) (x : Inputs k X) :
    (P.comap u).eval x = P.eval (u ∘ x) := by
  induction P <;> simp [comap, eval, *]

@[simp] theorem depth_comap (P : NOFProtocol k Y O) (u : X → Y) :
    (P.comap u).depth = P.depth := by induction P <;> simp [comap, depth, *]

end NOFProtocol

/-! ## Short public keys and concatenated blocks of short keys -/

open CommunicationFloor

def secp256k1SplitGIP (k : ℕ) (x : Inputs k ShortKeys) : Bool :=
  GIP k 255 (shortKeyEquiv.symm ∘ x)

private theorem key_gip (x : Inputs k (Fin 255 → Bool)) :
    secp256k1SplitGIP k (shortKeyEquiv ∘ x) = GIP k 255 x := by
  simp [secp256k1SplitGIP, Function.comp_def]

theorem secp256k1_split_gip_nof_lower {d c : ℕ} (P : NOFProtocol (d+1) ShortKeys Bool)
    (hc : P.depth ≤ c) (h : ∀ x, P.eval x = secp256k1SplitGIP (d+1) x) :
    255 ≤ 4^d * c :=
  gip_nof_exact_comm_lower (P.comap shortKeyEquiv) (by simpa using hc)
    (fun x => by rw [NOFProtocol.eval_comap, h, key_gip])

theorem secp256k1_three_party_gip_ge_16 (P : NOFProtocol 3 ShortKeys Bool)
    (h : ∀ x, P.eval x = secp256k1SplitGIP 3 x) : 16 ≤ P.depth := by
  have hh := secp256k1_split_gip_nof_lower P le_rfl h
  norm_num at hh
  omega

theorem secp256k1_split_gip_dist_lower {d c : ℕ} (P : NOFProtocol (d+1) ShortKeys Bool)
    (hc : P.depth ≤ c) {δ : ℝ} (hpos : 0 ≤ δ)
    (ha : δ ≤ advantage P (secp256k1SplitGIP (d+1))) :
    δ^(2^d) ≤ (2 : ℝ)^(c * 2^d) * (1 - (1/2 : ℝ)^d)^255 := by
  apply gip_nof_dist_comm_lower (P.comap shortKeyEquiv) (by simpa using hc) hpos
  apply ha.trans_eq
  unfold advantage
  exact Fintype.expect_equiv (Equiv.piCongrRight (fun _ => shortKeyEquiv)).symm _ _ (fun x => by
    rw [NOFProtocol.eval_comap]
    change sign (P.eval x) * _ = sign (P.eval (fun i => shortKeyEquiv (shortKeyEquiv.symm (x i)))) * _
    simp only [Equiv.apply_symm_apply]
    rfl)

theorem secp256k1_split_gip_symAnd_size_lower {d v : ℕ} (C : SymAndCircuit (d+1) v)
    (owner : Fin v → Fin (d+1)) (readBit : Fin v → ShortKeys → Bool)
    (h : ∀ x, C.eval (SymAndCircuit.input owner readBit x) = secp256k1SplitGIP (d+1) x) :
    2^(255 / ((d+1)*4^d)) ≤ C.size+1 :=
  gip_symAnd_exp_size_lower C owner (fun i => readBit i ∘ shortKeyEquiv)
    (fun x => (h (shortKeyEquiv ∘ x)).trans (key_gip x))

private theorem key_count {d v : ℕ} (C : SymAndCircuit (d+1) v)
    (owner : Fin v → Fin (d+1)) (readBit : Fin v → ShortKeys → Bool)
    (h : ∀ x, C.eval (SymAndCircuit.input owner readBit x) = secp256k1SplitGIP (d+1) x) :
    1 ≤ ((C.size+1 : ℕ) : ℝ)^((d+1)*2^d) * (1-(1/2 : ℝ)^d)^255 :=
  circuit_count_bias C owner (fun i => readBit i ∘ shortKeyEquiv)
    (fun x => (h (shortKeyEquiv ∘ x)).trans (key_gip x))

theorem secp256k1_three_party_symAnd_ge_255 {v : ℕ} (C : SymAndCircuit 3 v)
    (owner : Fin v → Fin 3) (readBit : Fin v → ShortKeys → Bool)
    (h : ∀ x, C.eval (SymAndCircuit.input owner readBit x) = secp256k1SplitGIP 3 x) :
    255 ≤ C.size := by
  have hh := key_count C owner readBit h
  by_contra! hn
  have hs : ((C.size+1 : ℕ) : ℝ) ≤ 255 := by exact_mod_cast (show C.size+1 ≤ 255 by omega)
  have hu := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs 12)
    (show 0 ≤ (1-(1/2 : ℝ)^2)^255 by norm_num)
  norm_num at hh hu
  linarith

theorem secp256k1_two_party_symAnd_ge {v : ℕ} (C : SymAndCircuit 2 v)
    (owner : Fin v → Fin 2) (readBit : Fin v → ShortKeys → Bool)
    (h : ∀ x, C.eval (SymAndCircuit.input owner readBit x) = secp256k1SplitGIP 2 x) :
    2^63 ≤ C.size := by
  have hh := key_count C owner readBit h
  by_contra! hn
  have hs : ((C.size+1 : ℕ) : ℝ) ≤ 2^63 := by exact_mod_cast (show C.size+1 ≤ 2^63 by omega)
  have hu := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs 4)
    (show 0 ≤ (1-(1/2 : ℝ)^1)^255 by norm_num)
  norm_num at hh hu
  linarith


/-- Row-major concatenation of the scalar bits of a tuple of short public keys. -/
def chunkEquiv (m : ℕ) : (Fin (m*255) → Bool) ≃ (Fin m → ShortKeys) where
  toFun x i := shortKeyEquiv (fun j => x (finProdFinEquiv (i,j)))
  invFun y i := shortKeyEquiv.symm (y (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2
  left_inv x := by
    funext i
    simp only [Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv y := by funext i; simp

def secp256k1ChunkedGIP (k m : ℕ) (x : Inputs k (Fin m → ShortKeys)) : Bool :=
  GIP k (m*255) ((chunkEquiv m).symm ∘ x)

theorem secp256k1_chunked_gip_symAnd_size_lower {d v m : ℕ} (C : SymAndCircuit (d+1) v)
    (owner : Fin v → Fin (d+1)) (readBit : Fin v → (Fin m → ShortKeys) → Bool)
    (h : ∀ x, C.eval (SymAndCircuit.input owner readBit x) = secp256k1ChunkedGIP (d+1) m x) :
    2^((m*255) / ((d+1)*4^d)) ≤ C.size+1 := by
  apply gip_symAnd_exp_size_lower C owner (fun i => readBit i ∘ chunkEquiv m)
  intro x
  apply (h (chunkEquiv m ∘ x)).trans
  simp [secp256k1ChunkedGIP, Function.comp_def]


end
end RhoFloor.MultipartyNOFFloor
