module

public import RhoFloor.ConcreteCircuitPush
public import Cslib.Computability.Circuit.Composition
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# De Morgan Boolean Formula Lower Bounds (`Ω(m²)` Khrapchenko, Nečiporuk) & Non-Commutative Arithmetic Formula Hitting

1. **Part 1 — De Morgan Boolean Formulas & Khrapchenko's Quadratic Lower Bound:**
   Compiles `DeMorganFormula n` linearly into `Cslib` `BoolCircuit n 1` (`≤ 2 * leafSize + 1`
   gates after constant-folding & negation push-down) and proves Khrapchenko's exact Hamming-edge
   inequality (`n² ≤ leafSize` for `Parity n`, pulling back to our first unconditional quadratic
   `m² ≤ leafSize` Boolean lower bound for `m`-point `secp256k1` summation across affine and
   compressed keys when `m < Secp256k1.n`), plus Nečiporuk's integer subfunction-counting bound.
2. **Part 2 — Concrete Single-Point `secp256k1` Formula Lower Bounds:**
   Proves `3 ≤ leafSize` on compressed `lsb(k)`, compiled `Cslib` depth `≥ 3` (counting `.not` as
   `+1`) per output bit, and `768 ≤ ∑ j, (φ j).leafSize` across all 256 outputs.
3. **Part 3 — Non-Commutative Arithmetic Formula Hitting (`NCFormula`, `WordSeries`):**
   Proves exact word-series coefficient expansion and constructs the deterministic word-separating
   matrix hitting family `word_matrix_hitting_family` (matrix dimension `d + 1`, or `|w| + 1` per
   separating word) instantiated over `ℚ` and `ZMod Secp256k1.p`.
   *(Scope note: `wordsUpTo n d` indexes all `∑_{k ≤ d} n^k` words — exponential in `d` for
   `n ≥ 2` — so `word_matrix_hitting_family` certifies polynomial matrix dimension `d + 1` per
   word test rather than a polynomial-size black-box PIT hitting set.)*
-/

@[expose] public section

namespace RhoFloor.FormulaHittingFloor

open Cslib.Circuits RhoFloor.CircuitDefs RhoFloor.AC0Floor RhoFloor.AC0ECBridge

/-- Variable occurrences are counted with multiplicity, and constants and negations are free. -/
inductive DeMorganFormula (n : ℕ) where
  | const : Bool → DeMorganFormula n
  | var : Fin n → DeMorganFormula n
  | not : DeMorganFormula n → DeMorganFormula n
  | and : DeMorganFormula n → DeMorganFormula n → DeMorganFormula n
  | or : DeMorganFormula n → DeMorganFormula n → DeMorganFormula n

namespace DeMorganFormula

variable {n m : ℕ}

def eval : DeMorganFormula n → (Fin n → Bool) → Bool
  | .const b, _ => b
  | .var i, x => x i
  | .not p, x => !(p.eval x)
  | .and p q, x => p.eval x && q.eval x
  | .or p q, x => p.eval x || q.eval x

def occurrences (S : Finset (Fin n)) : DeMorganFormula n → ℕ
  | .const _ => 0
  | .var i => if i ∈ S then 1 else 0
  | .not p => p.occurrences S
  | .and p q | .or p q => p.occurrences S + q.occurrences S

def leafSize (p : DeMorganFormula n) : ℕ := p.occurrences Finset.univ

@[simp] theorem leafSize_const (b : Bool) : (const (n := n) b).leafSize = 0 := rfl
@[simp] theorem leafSize_var (i : Fin n) : (var i).leafSize = 1 := by
  simp [leafSize, occurrences]
@[simp] theorem leafSize_not (p : DeMorganFormula n) : p.not.leafSize = p.leafSize := rfl
@[simp] theorem leafSize_and (p q : DeMorganFormula n) :
    (p.and q).leafSize = p.leafSize + q.leafSize := rfl
@[simp] theorem leafSize_or (p q : DeMorganFormula n) :
    (p.or q).leafSize = p.leafSize + q.leafSize := rfl

def gateSize : DeMorganFormula n → ℕ
  | .const _ => 1
  | .var _ => 0
  | .not p => p.gateSize + 1
  | .and p q | .or p q => p.gateSize + q.gateSize + 1

def gateCircuit (op : Boolean.Op) :
    BoolCircuit (Boolean.signature.Arity op) 1 :=
  ⟨.gate .empty ⟨op, Wire.input⟩, fun _ => .gate 0⟩

private theorem gateCircuit_eval (op : Boolean.Op) (x : Fin (Boolean.signature.Arity op) → Bool) :
    (gateCircuit op).eval Boolean.interpretation x 0 = Boolean.interpretation op x := rfl

def toBoolCircuit : DeMorganFormula n → BoolCircuit n 1
  | .const b => ⟨.gate .empty ⟨.const b, Fin.elim0⟩, fun _ => .gate 0⟩
  | .var i => Circuit.wiring Boolean.signature (fun _ => i)
  | .not p => (gateCircuit .not).comp p.toBoolCircuit
  | .and p q => (gateCircuit .and).comp (p.toBoolCircuit.append q.toBoolCircuit)
  | .or p q => (gateCircuit .or).comp (p.toBoolCircuit.append q.toBoolCircuit)

@[simp] theorem toBoolCircuit_size (p : DeMorganFormula n) :
    p.toBoolCircuit.size = p.gateSize := by
  induction p <;> simp [toBoolCircuit, gateSize, gateCircuit, *]

@[simp] theorem eval_toBoolCircuit (p : DeMorganFormula n) (x : Fin n → Bool) :
    evalBool p.toBoolCircuit x 0 = p.eval x := by
  induction p with
  | const => rfl
  | var => rfl
  | not p ih =>
    change _ = !(p.eval x)
    rw [← ih]
    simp [evalBool, toBoolCircuit, gateCircuit_eval, Boolean.interpretation]
  | and p q ihp ihq =>
    change _ = (p.eval x && q.eval x)
    rw [← ihp, ← ihq]
    simp [evalBool, toBoolCircuit, gateCircuit_eval, Boolean.interpretation]
    rfl
  | or p q ihp ihq =>
    change _ = (p.eval x || q.eval x)
    rw [← ihp, ← ihq]
    simp [evalBool, toBoolCircuit, gateCircuit_eval, Boolean.interpretation]
    rfl

/-- A constant-free tree with negations only at the leaves. -/
inductive LiteralTree (n : ℕ) where
  | lit : Bool → Fin n → LiteralTree n
  | and : LiteralTree n → LiteralTree n → LiteralTree n
  | or : LiteralTree n → LiteralTree n → LiteralTree n

def LiteralTree.toFormula : LiteralTree n → DeMorganFormula n
  | .lit b i => if b then .not (.var i) else .var i
  | .and p q => .and p.toFormula q.toFormula
  | .or p q => .or p.toFormula q.toFormula

private theorem LiteralTree.gate_bound (p : LiteralTree n) :
    p.toFormula.gateSize + 1 ≤ 2 * p.toFormula.leafSize := by
  induction p with
  | lit b i => cases b <;> simp [LiteralTree.toFormula, gateSize]
  | and p q ihp ihq | or p q ihp ihq =>
    simp only [LiteralTree.toFormula, gateSize, leafSize_and, leafSize_or]
    omega

def reduceJoin (isOr : Bool) : Sum Bool (LiteralTree n) → Sum Bool (LiteralTree n) →
    Sum Bool (LiteralTree n)
  | .inl b, q => if b == isOr then .inl b else q
  | p, .inl b => if b == isOr then .inl b else p
  | .inr p, .inr q => .inr (if isOr then p.or q else p.and q)

def reduce : DeMorganFormula n → Bool → Sum Bool (LiteralTree n)
  | .const b, neg => .inl (xor neg b)
  | .var i, neg => .inr (.lit neg i)
  | .not p, neg => reduce p (!neg)
  | .and p q, neg => reduceJoin neg (reduce p neg) (reduce q neg)
  | .or p q, neg => reduceJoin (!neg) (reduce p neg) (reduce q neg)

def fromReduced : Sum Bool (LiteralTree n) → DeMorganFormula n :=
  Sum.elim .const LiteralTree.toFormula

private theorem reduceJoin_eval (isOr : Bool) (p q : Sum Bool (LiteralTree n)) (x : Fin n → Bool) :
    (fromReduced (reduceJoin isOr p q)).eval x =
      (if isOr then (fromReduced p).eval x || (fromReduced q).eval x
       else (fromReduced p).eval x && (fromReduced q).eval x) := by
  cases isOr <;> cases p <;> cases q <;>
    simp [reduceJoin, fromReduced, LiteralTree.toFormula, eval] <;> split <;> simp_all [eval]

private theorem reduceJoin_leaves (isOr : Bool) (p q : Sum Bool (LiteralTree n)) :
    (fromReduced (reduceJoin isOr p q)).leafSize ≤
      (fromReduced p).leafSize + (fromReduced q).leafSize := by
  cases isOr <;> cases p <;> cases q <;>
    simp [reduceJoin, fromReduced, LiteralTree.toFormula] <;> split <;> simp_all

theorem reduce_eval (p : DeMorganFormula n) (neg : Bool) (x : Fin n → Bool) :
    (fromReduced (p.reduce neg)).eval x = xor neg (p.eval x) := by
  induction p generalizing neg with
  | const => rfl
  | var i => cases neg <;> simp [reduce, fromReduced, LiteralTree.toFormula, eval]
  | not p ih =>
    rw [reduce, ih, eval]
    cases neg <;> cases p.eval x <;> rfl
  | and p q ihp ihq | or p q ihp ihq =>
    simp only [reduce, reduceJoin_eval, ihp, ihq, eval]
    cases neg <;> cases p.eval x <;> cases q.eval x <;> rfl

theorem reduce_leafSize_le (p : DeMorganFormula n) (neg : Bool) :
    (fromReduced (p.reduce neg)).leafSize ≤ p.leafSize := by
  induction p generalizing neg with
  | const => simp [reduce, fromReduced]
  | var i => cases neg <;> simp [reduce, fromReduced, LiteralTree.toFormula]
  | not p ih => exact ih (!neg)
  | and p q ihp ihq | or p q ihp ihq =>
    exact (reduceJoin_leaves _ _ _).trans (Nat.add_le_add (ihp neg) (ihq neg))

/-- Compile with a bound in the variable-leaf measure by folding constants and pushing
negations to the leaves first. -/
def toLeafLinearCircuit (p : DeMorganFormula n) : BoolCircuit n 1 :=
  (fromReduced (p.reduce false)).toBoolCircuit

@[simp] theorem eval_toLeafLinearCircuit (p : DeMorganFormula n) (x : Fin n → Bool) :
    evalBool p.toLeafLinearCircuit x 0 = p.eval x := by
  simp [toLeafLinearCircuit, reduce_eval]

theorem toLeafLinearCircuit_size_le (p : DeMorganFormula n) :
    p.toLeafLinearCircuit.size ≤ 2 * p.leafSize + 1 := by
  rw [toLeafLinearCircuit, toBoolCircuit_size]
  have h := p.reduce_leafSize_le false
  cases hr : p.reduce false with
  | inl b => simp [fromReduced, gateSize]
  | inr q =>
    have hb := q.gate_bound
    rw [hr] at h
    change q.toFormula.leafSize ≤ p.leafSize at h
    change q.toFormula.gateSize ≤ _
    omega

def subst (σ : Fin n → DeMorganFormula m) : DeMorganFormula n → DeMorganFormula m
  | .const b => .const b
  | .var i => σ i
  | .not p => .not (p.subst σ)
  | .and p q => .and (p.subst σ) (q.subst σ)
  | .or p q => .or (p.subst σ) (q.subst σ)

@[simp] theorem eval_subst (σ : Fin n → DeMorganFormula m) (p : DeMorganFormula n)
    (x : Fin m → Bool) : (p.subst σ).eval x = p.eval (fun i => (σ i).eval x) := by
  induction p <;> simp [subst, eval, *]

theorem leafSize_subst_le (σ : Fin n → DeMorganFormula m)
    (hσ : ∀ i, (σ i).leafSize ≤ 1) (p : DeMorganFormula n) :
    (p.subst σ).leafSize ≤ p.leafSize := by
  induction p <;> simp [subst, *, Nat.add_le_add]

end DeMorganFormula

/-! ### The Khrapchenko edge bound -/

abbrev Cube (n : ℕ) := Fin n → Bool

def flip {n : ℕ} (x : Cube n) (i : Fin n) : Cube n :=
  fun j => if j = i then !(x i) else x j

@[simp] theorem flip_flip {n : ℕ} (x : Cube n) (i : Fin n) : flip (flip x i) i = x := by
  funext j
  by_cases h : j = i <;> simp [flip, h]

private theorem flip_injective_coord {n : ℕ} (x : Cube n) :
    Function.Injective (flip x) := by
  intro i j h
  by_contra hij
  have he := congrFun h i
  simp [flip, hij] at he

/-- Oriented Hamming edges from `A` to `B`. -/
def hammingEdges {n : ℕ} (A B : Finset (Cube n)) : Finset (Cube n × Cube n) :=
  (A ×ˢ B).filter fun p => ∃ i, flip p.1 i = p.2

private theorem mem_edges {n : ℕ} {A B : Finset (Cube n)} {a b : Cube n} :
    (a, b) ∈ hammingEdges A B ↔ a ∈ A ∧ b ∈ B ∧ ∃ i, flip a i = b := by
  simp [hammingEdges, and_assoc]

theorem mem_hammingEdges_iff {n : ℕ} {A B : Finset (Cube n)} {a b : Cube n} :
    (a,b) ∈ hammingEdges A B ↔
      a ∈ A ∧ b ∈ B ∧ ∃ i, a i ≠ b i ∧ ∀ j, j ≠ i → a j = b j := by
  rw [mem_edges]
  constructor
  · rintro ⟨ha,hb,i,rfl⟩
    refine ⟨ha,hb,i,?_,?_⟩
    · cases he : a i <;> simp [flip, he]
    · intro j hj
      simp [flip, hj]
  · rintro ⟨ha,hb,i,hi,hrest⟩
    refine ⟨ha,hb,i,funext fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      cases he : a i <;> cases hb' : b i <;> simp_all [flip]
    · simpa [flip, hj] using hrest j hj

private theorem edges_swap {n : ℕ} (A B : Finset (Cube n)) :
    (hammingEdges A B).card = (hammingEdges B A).card := by
  apply Finset.card_bijective Prod.swap Prod.swap_bijective
  rintro ⟨a,b⟩
  simp only [Prod.swap, mem_edges]
  constructor <;> rintro ⟨ha,hb,i,hi⟩ <;>
    exact ⟨hb,ha,i, by rw [← hi, flip_flip]⟩

private theorem edges_var_le {n : ℕ} (i : Fin n) (A B : Finset (Cube n))
    (hA : ∀ a ∈ A, a i = false) (hB : ∀ b ∈ B, b i = true) :
    (hammingEdges A B).card ≤ A.card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · rintro ⟨a,b⟩ hp
    exact (mem_edges.mp hp).1
  · rintro ⟨a,b⟩ hp ⟨a',b'⟩ hp' he
    change a = a' at he
    subst a'
    have unique (c : Cube n) (hc : (a,c) ∈ hammingEdges A B) : c = flip a i := by
      obtain ⟨ha,hc,j,rfl⟩ := mem_edges.mp hc
      have hn : i = j := by
        by_contra h
        have hh := hB _ hc
        simp [flip, h, hA _ ha] at hh
      rw [hn]
    exact Prod.ext rfl ((unique _ hp).trans (unique _ hp').symm)

private theorem edges_var {n : ℕ} (i : Fin n) (A B : Finset (Cube n))
    (hA : ∀ a ∈ A, a i = false) (hB : ∀ b ∈ B, b i = true) :
    (hammingEdges A B).card ^ 2 ≤ A.card * B.card := by
  have h₁ := edges_var_le i A B hA hB
  have h₂ : (hammingEdges A B).card ≤ B.card := by
    rw [edges_swap]
    apply Finset.card_le_card_of_injOn Prod.fst
    · rintro ⟨a,b⟩ hp
      exact (mem_edges.mp hp).1
    · rintro ⟨b,a⟩ hp ⟨b',a'⟩ hp' he
      change b = b' at he
      subst b'
      have unique (c : Cube n) (hc : (b,c) ∈ hammingEdges B A) : c = flip b i := by
        obtain ⟨hb,hc,j,rfl⟩ := mem_edges.mp hc
        have hn : i = j := by
          by_contra h
          have hh := hA _ hc
          simp [flip, h, hB _ hb] at hh
        rw [hn]
      exact Prod.ext rfl ((unique _ hp).trans (unique _ hp').symm)
  simpa [pow_two] using Nat.mul_le_mul h₁ h₂

private theorem edge_split {n : ℕ} (A B : Finset (Cube n)) (P : Cube n → Prop)
    [DecidablePred P] :
    (hammingEdges A B).card =
      (hammingEdges (A.filter P) B).card + (hammingEdges (A.filter fun a => ¬ P a) B).card := by
  have h₁ : hammingEdges (A.filter P) B = (hammingEdges A B).filter (fun e => P e.1) := by
    ext ⟨a,b⟩
    simp only [mem_edges, Finset.mem_filter]
    tauto
  have h₂ : hammingEdges (A.filter fun a => ¬ P a) B =
      (hammingEdges A B).filter (fun e => ¬ P e.1) := by
    ext ⟨a,b⟩
    simp only [mem_edges, Finset.mem_filter]
    tauto
  rw [h₁, h₂, Finset.card_filter_add_card_filter_not]

private theorem edge_induction_step {n : ℕ} (A B : Finset (Cube n)) (P : Cube n → Prop)
    [DecidablePred P] (s t : ℕ)
    (hs : (hammingEdges (A.filter P) B).card ^ 2 ≤ (A.filter P).card * B.card * s)
    (ht : (hammingEdges (A.filter fun a => ¬ P a) B).card ^ 2 ≤
      (A.filter fun a => ¬ P a).card * B.card * t) :
    (hammingEdges A B).card ^ 2 ≤ A.card * B.card * (s + t) := by
  let r : Fin 2 → ℕ := ![(hammingEdges (A.filter P) B).card,
    (hammingEdges (A.filter fun a => ¬ P a) B).card]
  let f : Fin 2 → ℕ := ![(A.filter P).card * B.card, (A.filter fun a => ¬ P a).card * B.card]
  let g : Fin 2 → ℕ := ![s, t]
  have h : ∀ i ∈ (Finset.univ : Finset (Fin 2)), r i ^ 2 ≤ f i * g i := by
    intro i _
    fin_cases i
    · exact hs
    · exact ht
  have hh := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun i _ => Nat.zero_le (f i)) (fun i _ => Nat.zero_le (g i)) h
  simp only [Fin.sum_univ_two, r, f, g, Matrix.cons_val_zero, Matrix.cons_val_one] at hh
  rw [← Nat.add_mul, Finset.card_filter_add_card_filter_not] at hh
  rwa [edge_split A B P]

/-- Khrapchenko's exact integer bound, also valid when either set is empty. -/
theorem khrapchenko {n : ℕ} (p : DeMorganFormula n) (A B : Finset (Cube n))
    (hA : ∀ a ∈ A, p.eval a = false) (hB : ∀ b ∈ B, p.eval b = true) :
    (hammingEdges A B).card ^ 2 ≤ A.card * B.card * p.leafSize := by
  induction p generalizing A B with
  | const b =>
    cases b
    · have h : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
        have := hB x hx
        contradiction
      simp [h, hammingEdges]
    · have h : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
        have := hA x hx
        contradiction
      simp [h, hammingEdges]
  | var i => simpa using edges_var i A B hA hB
  | not p ih =>
    rw [edges_swap, Nat.mul_comm A.card B.card]
    exact ih B A (fun b hb => by simpa [DeMorganFormula.eval] using hB b hb)
      (fun a ha => by simpa [DeMorganFormula.eval] using hA a ha)
  | and p q ihp ihq =>
    apply edge_induction_step A B (fun a => p.eval a = false)
    · exact ihp _ _ (fun a ha => (Finset.mem_filter.mp ha).2)
        (fun b hb => (Bool.and_eq_true_iff.mp (hB b hb)).1)
    · apply ihq
      · intro a ha
        obtain ⟨ha, hp⟩ := Finset.mem_filter.mp ha
        have he := hA a ha
        change (p.eval a && q.eval a) = false at he
        cases hp' : p.eval a <;> simp_all
      · exact fun b hb => (Bool.and_eq_true_iff.mp (hB b hb)).2
  | or p q ihp ihq =>
    rw [edges_swap, Nat.mul_comm A.card B.card]
    apply edge_induction_step B A (fun b => p.eval b = true)
    · rw [edges_swap, Nat.mul_comm _ A.card]
      exact ihp _ _ (fun a ha => (Bool.or_eq_false_iff.mp (hA a ha)).1)
        (fun b hb => (Finset.mem_filter.mp hb).2)
    · rw [edges_swap, Nat.mul_comm _ A.card]
      apply ihq
      · exact fun a ha => (Bool.or_eq_false_iff.mp (hA a ha)).2
      · intro b hb
        obtain ⟨hb, hp⟩ := Finset.mem_filter.mp hb
        have he := hB b hb
        change (p.eval b || q.eval b) = true at he
        cases hp' : p.eval b <;> simp_all

/-- Extensional version for subsets of the zero and one fibers of a computed function. -/
theorem khrapchenko_function {n : ℕ} (f : Cube n → Bool)
    (p : DeMorganFormula n) (h : ∀ x, p.eval x = f x) (A B : Finset (Cube n))
    (hA : ∀ a ∈ A, f a = false) (hB : ∀ b ∈ B, f b = true) :
    (hammingEdges A B).card ^ 2 ≤ A.card * B.card * p.leafSize :=
  khrapchenko p A B (fun a ha => (h a).trans (hA a ha)) (fun b hb => (h b).trans (hB b hb))

private theorem parityFn_flip {n : ℕ} (x : Fin n → Bool) (v : Fin n) :
    parityFn n (flip x v) = !(parityFn n x) := by
  unfold parityFn flip
  have hgo : ∀ (l : List (Fin n)) (acc : Bool), l.Nodup →
      l.foldl (fun a i => xor a (if i = v then !(x v) else x i)) acc =
        if v ∈ l then !(l.foldl (fun a i => xor a (x i)) acc)
        else l.foldl (fun a i => xor a (x i)) acc := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons a rest ih =>
        intro acc hnod
        have hnc := List.nodup_cons.mp hnod
        simp only [List.foldl_cons, List.mem_cons]
        by_cases hav : a = v
        · subst hav
          have hnot : a ∉ rest := hnc.1
          simp only [↓reduceIte, true_or]
          rw [ih _ hnc.2]
          simp only [hnot, ↓reduceIte]
          have hflip_acc : ∀ (l' : List (Fin n)) (u : Bool),
              l'.foldl (fun b i => xor b (x i)) (!u) = !(l'.foldl (fun b i => xor b (x i)) u) := by
            intro l'
            induction l' with
            | nil => intro _; rfl
            | cons z zs ihz =>
                intro u; simp only [List.foldl_cons]
                have hx : xor (!u) (x z) = !(xor u (x z)) := by cases u <;> cases x z <;> rfl
                rw [hx, ihz]
          have hx0 : xor acc (!(x a)) = !(xor acc (x a)) := by cases acc <;> cases x a <;> rfl
          rw [hx0, hflip_acc]
        · have hva : v ≠ a := Ne.symm hav
          simp only [hav, hva, ↓reduceIte, false_or]
          exact ih _ hnc.2
  rw [hgo (List.finRange n) false (List.nodup_finRange n)]
  simp only [List.mem_finRange, ↓reduceIte]

private theorem parityFn_eq_countP_mod_two {m : ℕ} (x : Fin m → Bool) :
    parityFn m x = decide (((List.finRange m).countP fun i => x i) % 2 = 1) := by
  unfold parityFn
  have hgo : ∀ (l : List (Fin m)) (acc : Bool),
      l.foldl (fun a i => xor a (x i)) acc =
        decide (((l.countP fun i => x i) + if acc then 1 else 0) % 2 = 1) := by
    intro l
    induction l with
    | nil =>
        intro acc
        cases acc <;> simp
    | cons a rest ih =>
        intro acc
        simp only [List.foldl_cons, ih, List.countP_cons]
        have hmod := Nat.mod_two_eq_zero_or_one (rest.countP fun i => x i)
        cases acc <;> cases hx : x a <;> rcases hmod with hm | hm <;>
          simp [hm, Nat.add_mod]
  simpa using hgo (List.finRange m) false

/-- Every De Morgan formula for parity has at least `n²` variable occurrences. -/
theorem khrapchenko_parity_lower {n : ℕ} (p : DeMorganFormula n)
    (hp : ∀ x, p.eval x = parityFn n x) : n ^ 2 ≤ p.leafSize := by
  rcases n with _ | n
  · simp
  let A : Finset (Cube (n+1)) := Finset.univ.filter fun x => parityFn (n+1) x = false
  let B : Finset (Cube (n+1)) := Finset.univ.filter fun x => parityFn (n+1) x = true
  have hAB : A.card = B.card := by
    apply Finset.card_bijective (fun x => flip x 0)
      (Function.Involutive.bijective fun x => flip_flip x 0)
    intro x
    simp [A, B, parityFn_flip]
  have hE : (hammingEdges A B).card = A.card * (n+1) := by
    suffices (hammingEdges A B).card = (A ×ˢ (Finset.univ : Finset (Fin (n+1)))).card by
      simpa using this
    symm
    apply Finset.card_bij (fun (p : Cube (n+1) × Fin (n+1)) _ => (p.1, flip p.1 p.2))
    · rintro ⟨a,i⟩ h
      have ha : a ∈ A := (Finset.mem_product.mp h).1
      have hb : flip a i ∈ B := by
        have : parityFn (n+1) a = false := (Finset.mem_filter.mp ha).2
        simp [B, parityFn_flip, this]
      exact mem_edges.mpr ⟨ha,hb,i,rfl⟩
    · rintro ⟨a,i⟩ _ ⟨b,j⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      exact Prod.ext rfl (flip_injective_coord a h)
    · rintro ⟨a,b⟩ h
      obtain ⟨ha,_,i,rfl⟩ := mem_edges.mp h
      exact ⟨(a,i), Finset.mem_product.mpr ⟨ha,Finset.mem_univ _⟩, rfl⟩
  have hpos : 0 < A.card := Finset.card_pos.mpr ⟨fun _ => false, by
    simp [A, parityFn_eq_countP_mod_two]⟩
  have h := khrapchenko_function _ p hp A B (fun _ hx => (Finset.mem_filter.mp hx).2)
    (fun _ hx => (Finset.mem_filter.mp hx).2)
  rw [hE, ← hAB, mul_pow, pow_two A.card] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.mul_pos hpos hpos)

private theorem sum_bit_dlog_parity {m : ℕ} (hm : m < Secp256k1.n) (x : Cube m) :
    decide (secpDlog (secpIterAdd m (fun i => bitToSecp (x i))) % 2 = 1) = parityFn m x := by
  rw [secpIterAdd_bitToSecp, parityFn_eq_countP_mod_two, secpDlog_nsmul_gen]
  exact lt_of_le_of_lt (le_trans List.countP_le_length (by simp)) hm

/-- Flatten a tuple of uncompressed point encodings in point order. -/
def encodeAffineSecpTuple {m : ℕ} (Ps : Fin m → Secp256k1.Subgroup) :
    Fin (m * 513) → Bool := fun j =>
  encodeSecpPoint (Ps ⟨j.val / 513, Nat.div_lt_of_lt_mul (by simp [Nat.mul_comm])⟩)
    ⟨j.val % 513, Nat.mod_lt _ (by decide)⟩

private theorem iterAdd_formula_lower {m w : ℕ} (hm : m < Secp256k1.n)
    (enc : Secp256k1.Subgroup → Fin w → Bool) (index : Fin (m*w) → Fin m)
    (coord : Fin (m*w) → Fin w)
    (p : DeMorganFormula (m*w))
    (hp : ∀ Ps : Fin m → Secp256k1.Subgroup,
      p.eval (fun j => enc (Ps (index j)) (coord j)) =
        decide (secpDlog (secpIterAdd m Ps) % 2 = 1)) :
    m ^ 2 ≤ p.leafSize := by
  let σ (j : Fin (m*w)) : DeMorganFormula m :=
    match enc 0 (coord j), enc Secp256k1.gen (coord j) with
    | false, false => .const false
    | true, true => .const true
    | false, true => .var (index j)
    | true, false => .not (.var (index j))
  have hs (j : Fin (m*w)) : (σ j).leafSize ≤ 1 := by
    cases h₀ : enc 0 (coord j) <;> cases h₁ : enc Secp256k1.gen (coord j) <;> simp [σ, h₀, h₁]
  apply le_trans (khrapchenko_parity_lower (p.subst σ) ?_) (p.leafSize_subst_le σ hs)
  intro x
  rw [DeMorganFormula.eval_subst, ← sum_bit_dlog_parity hm x, ← hp]
  congr 1
  funext j
  cases h₀ : enc 0 (coord j) <;> cases h₁ : enc Secp256k1.gen (coord j) <;>
    cases hx : x (index j) <;> simp [σ, h₀, h₁, hx, bitToSecp, DeMorganFormula.eval]

theorem secp256k1_iterAdd_dlog_lsb_formula_quadratic {m : ℕ} (hm : m < Secp256k1.n)
    (p : DeMorganFormula (m * 513))
    (hp : ∀ Ps : Fin m → Secp256k1.Subgroup,
      p.eval (encodeAffineSecpTuple Ps) = decide (secpDlog (secpIterAdd m Ps) % 2 = 1)) :
    m ^ 2 ≤ p.leafSize :=
  iterAdd_formula_lower hm encodeSecpPoint
    (fun j => ⟨j.val / 513, Nat.div_lt_of_lt_mul (by simp [Nat.mul_comm])⟩)
    (fun j => ⟨j.val % 513, Nat.mod_lt _ (by decide)⟩) p hp

theorem secp256k1_compressed_iterAdd_dlog_lsb_formula_quadratic {m : ℕ} (hm : m < Secp256k1.n)
    (p : DeMorganFormula (m * 257))
    (hp : ∀ Ps : Fin m → Secp256k1.Subgroup,
      p.eval (encodeCompressedSecpTuple Ps) = decide (secpDlog (secpIterAdd m Ps) % 2 = 1)) :
    m ^ 2 ≤ p.leafSize :=
  iterAdd_formula_lower hm encodeCompressedSecpPoint
    (fun j => ⟨j.val / 257, Nat.div_lt_of_lt_mul (by simp [Nat.mul_comm])⟩)
    (fun j => ⟨j.val % 257, Nat.mod_lt _ (by decide)⟩) p hp

/-! ### Noncommutative coefficient series and evaluation

The convolution and monoid algebra evaluation proof are adapted from
OpenAI's `OAI.Algebra.FormulaHitting` development.
-/

abbrev Word (n : ℕ) := List (Fin n)
abbrev WordSeries (F : Type*) (n : ℕ) := Word n → F

def convolution {F : Type*} {n : ℕ} [Semiring F]
    (f g : WordSeries F n) : Word n → F
  | [] => f [] * g []
  | i :: w => f [] * g (i :: w) + convolution (fun v => f (i :: v)) g w

inductive NCFormula (F : Type*) (n : ℕ) where
  | scalar : F → NCFormula F n
  | var : Fin n → NCFormula F n
  | add : NCFormula F n → NCFormula F n → NCFormula F n
  | mul : NCFormula F n → NCFormula F n → NCFormula F n

namespace NCFormula

variable {F A : Type*} {n : ℕ}

def size : NCFormula F n → ℕ
  | .scalar _ | .var _ => 1
  | .add f g | .mul f g => f.size + g.size + 1

def degree : NCFormula F n → ℕ
  | .scalar _ => 0
  | .var _ => 1
  | .add f g => max f.degree g.degree
  | .mul f g => f.degree + g.degree

def coeff [Semiring F] : NCFormula F n → WordSeries F n
  | .scalar a => fun w => if w = [] then a else 0
  | .var i => fun w => if w = [i] then 1 else 0
  | .add f g => fun w => coeff f w + coeff g w
  | .mul f g => convolution (coeff f) (coeff g)

def eval [CommSemiring F] [Semiring A] [Algebra F A] (T : Fin n → A) :
    NCFormula F n → A
  | .scalar a => algebraMap F A a
  | .var i => T i
  | .add f g => eval T f + eval T g
  | .mul f g => eval T f * eval T g

end NCFormula

def wordProd {A : Type*} {n : ℕ} [Monoid A] (T : Fin n → A) (w : Word n) : A :=
  (w.map T).prod

theorem convolution_eq_sum {F : Type*} {n : ℕ} [Semiring F]
    (f g : WordSeries F n) (w : Word n) :
    convolution f g w =
      ∑ k ∈ Finset.range (w.length + 1), f (w.take k) * g (w.drop k) := by
  induction w generalizing f with
  | nil => simp [convolution]
  | cons i w ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.take_zero, List.drop_zero, List.take_succ_cons,
      List.drop_succ_cons]
    rw [convolution, ih]
    exact add_comm _ _

namespace NCFormula

theorem coeff_eq_zero_of_length_gt {F : Type*} {n : ℕ} [Semiring F]
    (f : NCFormula F n) (w : Word n) (hw : f.degree < w.length) :
    f.coeff w = 0 := by
  induction f generalizing w with
  | scalar a =>
    simp only [degree] at hw
    have : w ≠ [] := by intro h; simp [h] at hw
    simp [coeff, this]
  | var i =>
    simp only [degree] at hw
    have : w ≠ [i] := by intro h; simp [h] at hw
    simp [coeff, this]
  | add f g ihf ihg =>
    simp only [degree] at hw
    have hf : f.degree < w.length := by omega
    have hg : g.degree < w.length := by omega
    simp [coeff, ihf w hf, ihg w hg]
  | mul f g ihf ihg =>
    simp only [degree] at hw
    rw [coeff, convolution_eq_sum]
    apply Finset.sum_eq_zero
    intro k hk
    have hk' : k ≤ w.length := by
      have hk'' := Finset.mem_range.mp hk
      omega
    by_cases hf : f.degree < (w.take k).length
    · rw [ihf _ hf, zero_mul]
    · have hg : g.degree < (w.drop k).length := by
        simp only [List.length_take, List.length_drop, Nat.min_eq_left hk'] at hf ⊢
        omega
      rw [ihg _ hg, mul_zero]

end NCFormula

def wordsOfLength (n : ℕ) : ℕ → Finset (Word n)
  | 0 => {[]}
  | k + 1 => Finset.univ.biUnion fun i => (wordsOfLength n k).image (List.cons i)

theorem mem_wordsOfLength {n k : ℕ} (w : Word n) :
    w ∈ wordsOfLength n k ↔ w.length = k := by
  induction k generalizing w with
  | zero => simp [wordsOfLength]
  | succ k ih =>
    cases w with
    | nil => simp [wordsOfLength]
    | cons i w => simp [wordsOfLength, ih]

private instance {n : ℕ} : DecidableEq (FreeMonoid (Fin n)) :=
  fun a b => decidable_of_iff (a.toList = b.toList) FreeMonoid.ext_iff.symm

private def wordCuts {n : ℕ} (w : Word n) :
    Finset (FreeMonoid (Fin n) × FreeMonoid (Fin n)) :=
  (Finset.range (w.length + 1)).image fun k =>
    (FreeMonoid.ofList (w.take k), FreeMonoid.ofList (w.drop k))

private theorem mem_wordCuts {n : ℕ} (w : Word n)
    (p : FreeMonoid (Fin n) × FreeMonoid (Fin n)) :
    p ∈ wordCuts w ↔ p.1 * p.2 = FreeMonoid.ofList w := by
  unfold wordCuts
  constructor
  · rintro h
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
    exact FreeMonoid.ext_iff.mpr (List.take_append_drop k w)
  · intro h
    apply Finset.mem_image.mpr
    have hp : p.1.toList ++ p.2.toList = w := FreeMonoid.ext_iff.mp h
    refine ⟨p.1.toList.length, Finset.mem_range.mpr ?_, ?_⟩
    · rw [← hp, List.length_append]
      omega
    · apply Prod.ext <;> apply FreeMonoid.ext_iff.mpr
      · simp [← hp]
      · simp [← hp]

private theorem cuts_injective {n : ℕ} (w : Word n) :
    Set.InjOn (fun k => (FreeMonoid.ofList (w.take k), FreeMonoid.ofList (w.drop k)))
      (Finset.range (w.length + 1)) := by
  intro k hk l hl h
  have he := congrArg (fun p : FreeMonoid (Fin n) × FreeMonoid (Fin n) =>
    p.1.toList.length) h
  simp only [List.length_take] at he
  have hk' : k ≤ w.length := by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hl' : l ≤ w.length := by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  simpa [Nat.min_eq_left hk', Nat.min_eq_left hl'] using he

theorem monoidAlgebra_coeff_mul {F : Type*} {n : ℕ} [Semiring F]
    (f g : MonoidAlgebra F (FreeMonoid (Fin n))) (w : Word n) :
    (f * g).coeff (FreeMonoid.ofList w) =
      convolution (fun v => f.coeff (FreeMonoid.ofList v))
        (fun v => g.coeff (FreeMonoid.ofList v)) w := by
  rw [MonoidAlgebra.coeff_mul_antidiag f g _ (wordCuts w) (fun {_} => mem_wordCuts w _),
    convolution_eq_sum]
  exact Finset.sum_image (cuts_injective w)

namespace NCFormula

noncomputable def monoidPolynomial {F : Type*} {n : ℕ} [Semiring F] :
    NCFormula F n → MonoidAlgebra F (FreeMonoid (Fin n))
  | scalar a => MonoidAlgebra.single 1 a
  | var i => MonoidAlgebra.single (FreeMonoid.of i) 1
  | add f g => monoidPolynomial f + monoidPolynomial g
  | mul f g => monoidPolynomial f * monoidPolynomial g

@[simp] theorem monoidPolynomial_coeff {F : Type*} {n : ℕ} [Semiring F]
    (f : NCFormula F n) (w : Word n) :
    f.monoidPolynomial.coeff (FreeMonoid.ofList w) = f.coeff w := by
  classical
  induction f generalizing w with
  | scalar a =>
    simp only [monoidPolynomial, coeff, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp [FreeMonoid.ext_iff, eq_comm]
  | var i =>
    simp only [monoidPolynomial, coeff, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp [FreeMonoid.ext_iff, eq_comm]
  | add f g ihf ihg => simp [monoidPolynomial, coeff, ihf, ihg]
  | mul f g ihf ihg =>
    rw [monoidPolynomial, monoidAlgebra_coeff_mul]
    simp only [ihf, ihg, coeff]

theorem eval_eq_lift {F A : Type*} {n : ℕ} [CommSemiring F] [Semiring A]
    [Algebra F A] (f : NCFormula F n) (T : Fin n → A) :
    f.eval T =
      MonoidAlgebra.lift F A (FreeMonoid (Fin n)) (FreeMonoid.lift T) f.monoidPolynomial := by
  induction f with
  | scalar a => simp [eval, monoidPolynomial, Algebra.smul_def]
  | var i => simp [eval, monoidPolynomial]
  | add f g ihf ihg => simp [eval, monoidPolynomial, ihf, ihg]
  | mul f g ihf ihg => simp [eval, monoidPolynomial, ihf, ihg]

theorem eval_eq_sum_of_cutoff {F A : Type*} {n d : ℕ}
    [CommSemiring F] [Semiring A] [Algebra F A]
    (f : NCFormula F n) (T : Fin n → A)
    (hcut : ∀ w, d ≤ w.length → f.coeff w = 0) :
    f.eval T = ∑ k ∈ Finset.range d, ∑ w ∈ wordsOfLength n k,
      f.coeff w • wordProd T w := by
  classical
  let W := fun k => (wordsOfLength n k).image FreeMonoid.ofList
  have hmem (w : FreeMonoid (Fin n)) (k : ℕ) : w ∈ W k ↔ w.toList.length = k := by
    simp [W, FreeMonoid.ext_iff, mem_wordsOfLength]
  have hs : f.monoidPolynomial.coeff.support ⊆ (Finset.range d).biUnion W := by
    intro w hw
    have hnz := Finsupp.mem_support_iff.mp hw
    have hn : w.toList.length < d := by
      by_contra! h
      apply hnz
      rw [← FreeMonoid.ofList_toList w, monoidPolynomial_coeff]
      simpa using hcut w.toList h
    exact Finset.mem_biUnion.mpr ⟨w.toList.length, Finset.mem_range.mpr hn, (hmem _ _).mpr rfl⟩
  rw [eval_eq_lift, MonoidAlgebra.lift_apply,
    Finsupp.sum_of_support_subset _ hs _ (by intros; simp), Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_image (by
      intro a _ b _ h
      exact FreeMonoid.ext_iff.mp h)]
    apply Finset.sum_congr rfl
    intro w _
    rw [monoidPolynomial_coeff, FreeMonoid.lift_apply]
    rfl
  · intro k _ j _ h
    exact Finset.disjoint_left.mpr fun w hk hj => h (((hmem _ _).mp hk).symm.trans ((hmem _ _).mp hj))

theorem eval_eq_sum_degree {F A : Type*} {n : ℕ} [CommSemiring F] [Semiring A] [Algebra F A]
    (f : NCFormula F n) (T : Fin n → A) :
    f.eval T = ∑ k ∈ Finset.range (f.degree + 1), ∑ w ∈ wordsOfLength n k,
      f.coeff w • wordProd T w :=
  f.eval_eq_sum_of_cutoff T (fun w hw => f.coeff_eq_zero_of_length_gt w (by omega))

end NCFormula

/-- The matrix for letter `a` advances one state across each edge labeled `a`.
Extra states allow all words in a degree-bounded family to use the same dimension. -/
def wordMatrix {R : Type*} [Zero R] [One R] {n : ℕ} (D : ℕ)
    (w : Word n) (a : Fin n) : Matrix (Fin D) (Fin D) R :=
  fun i j => if j.val = i.val + 1 ∧ (w.drop i.val).head? = some a then 1 else 0

private theorem wordProd_wordMatrix {R : Type*} [Semiring R] {n D : ℕ}
    (w u : Word n) (i j : Fin D) :
    wordProd (wordMatrix (R := R) D w) u i j =
      if j.val = i.val + u.length ∧ w.drop i.val = u ++ w.drop j.val then 1 else 0 := by
  induction u generalizing i with
  | nil =>
    by_cases h : i = j
    · subst j
      simp [wordProd]
    · have hv : j.val ≠ i.val := fun he => h (Fin.ext he.symm)
      simp [wordProd, h, hv]
  | cons a u ih =>
    change (wordMatrix (R := R) D w a * wordProd (wordMatrix (R := R) D w) u) i j = _
    rw [Matrix.mul_apply]
    by_cases hi : i.val + 1 < D
    · let k : Fin D := ⟨i.val + 1, hi⟩
      rw [Finset.sum_eq_single k]
      · rw [ih]
        have hentry : wordMatrix (R := R) D w a i k =
            (if (w.drop i.val).head? = some a then 1 else 0) := by simp [wordMatrix, k]
        rw [hentry]
        by_cases hw : i.val < w.length
        · rw [List.drop_eq_getElem_cons hw]
          simp only [List.head?_cons, Option.some.injEq, List.cons_append, List.cons.injEq,
            List.length_cons]
          dsimp [k]
          have hlen : i.val + 1 + u.length = i.val + (u.length + 1) := by omega
          simp only [hlen]
          by_cases h₁ : w[i.val] = a <;>
            by_cases h₂ : j.val = i.val + (u.length + 1) <;> simp [h₁, h₂]
        · have hz : w.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
          simp [hz]
      · intro b _ hb
        have hv : b.val ≠ i.val + 1 := fun h => hb (Fin.ext h)
        simp [wordMatrix, hv]
      · simp
    · have hz (k : Fin D) : wordMatrix (R := R) D w a i k = 0 := by
        have hk : k.val ≠ i.val + 1 := by omega
        simp [wordMatrix, hk]
      have hj : j.val ≠ i.val + (u.length + 1) := by omega
      simp [hz, hj]

/-- The entry from state zero to the end of a word reads exactly its coefficient. -/
theorem eval_wordMatrix_entry {R : Type*} [CommSemiring R] {n D : ℕ}
    (f : NCFormula R n) (w : Word n) (hw : w.length < D) :
    f.eval (wordMatrix D w) ⟨0, by omega⟩ ⟨w.length, hw⟩ = f.coeff w := by
  by_cases hdegree : w.length ≤ f.degree
  · rw [NCFormula.eval_eq_sum_degree]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, wordProd_wordMatrix,
      Nat.zero_add, List.drop_zero, List.drop_length, List.append_nil]
    have hite (u : Word n) :
        f.coeff u * (if w.length = u.length ∧ w = u then (1 : R) else 0) =
          if u = w then f.coeff w else 0 := by
      by_cases h : u = w
      · simp [h]
      · simp [h, Ne.symm h]
    simp_rw [hite]
    simp [mem_wordsOfLength, Finset.mem_range, hdegree]
  · rw [f.coeff_eq_zero_of_length_gt w (by omega), f.eval_eq_sum_degree]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, wordProd_wordMatrix,
      Nat.zero_add, List.drop_zero, List.drop_length, List.append_nil]
    apply Finset.sum_eq_zero
    intro k hk
    apply Finset.sum_eq_zero
    intro u hu
    have hlen : w.length ≠ u.length := by
      have := (mem_wordsOfLength u).mp hu
      have := Finset.mem_range.mp hk
      omega
    simp [hlen]

/-- The word-indexed family through degree `d` hits every degree-`d` formula with a nonzero
coefficient. Each test uses polynomial matrix dimension `d + 1` (while `wordsUpTo n d` indexes
all `∑_{k ≤ d} n^k` words, which grows exponentially in `d` for `n ≥ 2`). -/
theorem word_matrix_hitting_family {R : Type*} [CommSemiring R] {n d : ℕ}
    (f : NCFormula R n) (hd : f.degree ≤ d) (hf : ∃ w, f.coeff w ≠ 0) :
    ∃ w : Word n, w.length ≤ d ∧ f.eval (wordMatrix (d + 1) w : Fin n → Matrix (Fin (d + 1)) (Fin (d + 1)) R) ≠ 0 := by
  obtain ⟨w, hw⟩ := hf
  have hlen : w.length ≤ d := by
    by_contra! he
    exact hw (f.coeff_eq_zero_of_length_gt w (by omega))
  refine ⟨w, hlen, fun he => hw ?_⟩
  rw [← eval_wordMatrix_entry f w (D := d+1) (by omega), he]
  rfl

/-- All the word indices for the dimension-`d + 1` hitting family. -/
def wordsUpTo (n d : ℕ) : Finset (Word n) :=
  (Finset.range (d + 1)).biUnion (wordsOfLength n)

@[simp] theorem mem_wordsUpTo {n d : ℕ} (w : Word n) :
    w ∈ wordsUpTo n d ↔ w.length ≤ d := by
  simp [wordsUpTo, mem_wordsOfLength, Finset.mem_range]

theorem NCFormula.degree_le_size {F : Type*} {n : ℕ} (f : NCFormula F n) :
    f.degree ≤ f.size := by
  induction f with
  | scalar a => simp [NCFormula.degree, NCFormula.size]
  | var i => simp [NCFormula.degree, NCFormula.size]
  | add p q hp hq | mul p q hp hq =>
    simp only [NCFormula.degree, NCFormula.size]
    omega

/-- A formula-size cap gives an explicit family of tests of uniform dimension `s + 1`. -/
theorem word_matrix_hitting_size {R : Type*} [CommSemiring R] {n s : ℕ}
    (f : NCFormula R n) (hs : f.size ≤ s) (hf : ∃ w, f.coeff w ≠ 0) :
    ∃ w ∈ wordsUpTo n s, f.eval (wordMatrix (R := R) (s + 1) w) ≠ 0 := by
  simpa only [mem_wordsUpTo] using word_matrix_hitting_family f (f.degree_le_size.trans hs) hf

/-- A separating word can also be tested in its own dimension `w.length + 1`. -/
theorem word_matrix_hitting_small {R : Type*} [CommSemiring R] {n d : ℕ}
    (f : NCFormula R n) (hd : f.degree ≤ d) (hf : ∃ w, f.coeff w ≠ 0) :
    ∃ w : Word n, w.length + 1 ≤ d + 1 ∧ f.eval (wordMatrix (w.length + 1) w : Fin n → Matrix (Fin (w.length + 1)) (Fin (w.length + 1)) R) ≠ 0 := by
  obtain ⟨w, hw⟩ := hf
  have hlen : w.length ≤ d := by
    by_contra! he
    exact hw (f.coeff_eq_zero_of_length_gt w (by omega))
  refine ⟨w, by omega, fun he => hw ?_⟩
  rw [← eval_wordMatrix_entry f w (D := w.length+1) (by omega), he]
  rfl

theorem rational_word_matrix_hitting {n d : ℕ} (f : NCFormula ℚ n)
    (hd : f.degree ≤ d) (hf : ∃ w, f.coeff w ≠ 0) :
    ∃ w : Word n, w.length ≤ d ∧ f.eval (wordMatrix (d + 1) w : Fin n → Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ) ≠ 0 :=
  word_matrix_hitting_family f hd hf

theorem secp256k1_word_matrix_hitting {n d : ℕ} (f : NCFormula (ZMod Secp256k1.p) n)
    (hd : f.degree ≤ d) (hf : ∃ w, f.coeff w ≠ 0) :
    ∃ w : Word n, w.length ≤ d ∧ f.eval (wordMatrix (d + 1) w : Fin n → Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod Secp256k1.p)) ≠ 0 :=
  word_matrix_hitting_family f hd hf

/-! ### Subfunction counting -/

/-- Fix the bits outside `S` with `x` and take the remaining bits from `y`. -/
def blockInput {n : ℕ} (S : Finset (Fin n)) (x y : Cube n) : Cube n :=
  fun i => if i ∈ S then y i else x i

noncomputable def subfunctions {n : ℕ} (f : Cube n → Bool) (S : Finset (Fin n)) :
    Finset (Cube n → Bool) := by
  classical
  exact Finset.univ.image (fun x => fun y => f (blockInput S x y))

private noncomputable def joinResiduals {n : ℕ} (op : Bool → Bool → Bool)
    (P Q : Finset (Cube n → Bool)) : Finset (Cube n → Bool) := by
  classical
  exact (P ∪ Q) ∪ (P ×ˢ Q).image (fun pq y => op (pq.1 y) (pq.2 y))

private theorem joinResiduals_card {n : ℕ} (op : Bool → Bool → Bool)
    (P Q : Finset (Cube n → Bool)) :
    (joinResiduals op P Q).card ≤ P.card + Q.card + P.card * Q.card := by
  classical
  unfold joinResiduals
  apply (Finset.card_union_le _ _).trans
  gcongr
  · exact Finset.card_union_le _ _
  · exact Finset.card_image_le.trans_eq (Finset.card_product P Q)

private noncomputable def residualCore {n : ℕ} (S : Finset (Fin n)) :
    DeMorganFormula n → Finset (Cube n → Bool) := by
  classical
  exact fun p => DeMorganFormula.rec
    (fun _ => ∅) (fun i => if i ∈ S then {fun y => y i} else ∅)
    (fun _ P => P.image (fun f y => !(f y)))
    (fun _ _ P Q => joinResiduals (· && ·) P Q)
    (fun _ _ P Q => joinResiduals (· || ·) P Q) p

private theorem residualCore_card {n : ℕ} (S : Finset (Fin n)) (p : DeMorganFormula n) :
    (residualCore S p).card + 1 ≤ 2 ^ p.occurrences S := by
  classical
  have hj (op : Bool → Bool → Bool) (P Q : Finset (Cube n → Bool)) (a b : ℕ)
      (hP : P.card + 1 ≤ 2^a) (hQ : Q.card + 1 ≤ 2^b) :
      (joinResiduals op P Q).card + 1 ≤ 2^(a+b) := by
    calc
      _ ≤ P.card + Q.card + P.card * Q.card + 1 :=
        Nat.add_le_add_right (joinResiduals_card op P Q) 1
      _ = (P.card + 1) * (Q.card + 1) := by ring
      _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul hP hQ
  induction p with
  | const => simp [residualCore, DeMorganFormula.occurrences]
  | var i => by_cases h : i ∈ S <;> simp [residualCore, DeMorganFormula.occurrences, h]
  | not p ih =>
    exact (Nat.add_le_add_right Finset.card_image_le 1).trans ih
  | and p q ihp ihq => exact hj (· && ·) _ _ _ _ ihp ihq
  | or p q ihp ihq => exact hj (· || ·) _ _ _ _ ihp ihq

private theorem residualCore_spec {n : ℕ} (S : Finset (Fin n)) (p : DeMorganFormula n)
    (x : Cube n) :
    (∃ b, (fun y => p.eval (blockInput S x y)) = fun _ => b) ∨
      (fun y => p.eval (blockInput S x y)) ∈ residualCore S p := by
  classical
  have hj (op : Bool → Bool → Bool) (P Q : Finset (Cube n → Bool))
      (f g : Cube n → Bool)
      (h : (∃ b, f = fun _ => b) ∨ f ∈ P)
      (h' : (∃ b, g = fun _ => b) ∨ g ∈ Q)
      (hl : ∀ b, (∀ a, op b a = b) ∨ (∀ a, op b a = a))
      (hr : ∀ b, (∀ a, op a b = b) ∨ (∀ a, op a b = a)) :
      (∃ b, (fun y => op (f y) (g y)) = fun _ => b) ∨
        (fun y => op (f y) (g y)) ∈ joinResiduals op P Q := by
    rcases h with ⟨b,rfl⟩ | hf
    · rcases hl b with hc | hi
      · exact Or.inl ⟨b, funext fun y => hc (g y)⟩
      · simpa only [hi, joinResiduals] using h'.imp_right (fun hg =>
          Finset.mem_union_left _ (Finset.mem_union_right _ hg))
    · rcases h' with ⟨b,rfl⟩ | hg
      · rcases hr b with hc | hi
        · exact Or.inl ⟨b, funext fun y => hc (f y)⟩
        · exact Or.inr (by simpa only [hi, joinResiduals] using
            (Finset.mem_union_left _ (Finset.mem_union_left Q hf) :
              f ∈ joinResiduals op P Q))
      · right
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨(f,g), Finset.mem_product.mpr ⟨hf,hg⟩, rfl⟩
  induction p with
  | const b => exact Or.inl ⟨b,rfl⟩
  | var i =>
    by_cases hi : i ∈ S
    · right
      simp [residualCore, DeMorganFormula.eval, blockInput, hi]
    · left
      exact ⟨x i, by simp [DeMorganFormula.eval, blockInput, hi]⟩
  | not p ih =>
    rcases ih with ⟨b,h⟩ | h
    · exact Or.inl ⟨!b, funext fun y => congrArg Bool.not (congrFun h y)⟩
    · exact Or.inr (Finset.mem_image_of_mem (fun f y => !(f y)) h)
  | and p q ihp ihq =>
    exact hj (· && ·) _ _ _ _ ihp ihq
      (fun b => by cases b <;> simp) (fun b => by cases b <;> simp)
  | or p q ihp ihq =>
    exact hj (· || ·) _ _ _ _ ihp ihq
      (fun b => by cases b <;> simp) (fun b => by cases b <;> simp)

theorem subfunctions_card_le {n : ℕ} (p : DeMorganFormula n) (S : Finset (Fin n)) :
    (subfunctions p.eval S).card ≤ 2 ^ p.occurrences S + 1 := by
  classical
  let P : Finset (Cube n → Bool) := insert (fun _ => false) (insert (fun _ => true) (residualCore S p))
  have hs : subfunctions p.eval S ⊆ P := by
    intro f hf
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hf
    rcases residualCore_spec S p x with ⟨b,h⟩ | h
    · rw [h]
      cases b <;> simp [P]
    · simp [P, h]
  have h₁ := Finset.card_insert_le (fun _ : Cube n => false)
    (insert (fun _ => true) (residualCore S p))
  have h₂ := Finset.card_insert_le (fun _ : Cube n => true) (residualCore S p)
  have hc := residualCore_card S p
  exact (Finset.card_le_card hs).trans (by dsimp [P]; omega)

theorem sum_occurrences_le_leafSize {n : ℕ} {ι : Type*} (I : Finset ι)
    (S : ι → Finset (Fin n)) (hS : (I : Set ι).PairwiseDisjoint S) (p : DeMorganFormula n) :
    ∑ j ∈ I, p.occurrences (S j) ≤ p.leafSize := by
  classical
  induction p with
  | const => simp [DeMorganFormula.occurrences]
  | var i =>
    simp only [DeMorganFormula.occurrences, DeMorganFormula.leafSize_var, ← Finset.sum_filter]
    rw [Finset.sum_const, smul_eq_mul, mul_one]
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha, hai⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb, hbi⟩ := Finset.mem_filter.mp hb
    by_contra! h
    exact Finset.disjoint_left.mp (hS ha hb h) hai hbi
  | not p ih => exact ih
  | and p q ihp ihq | or p q ihp ihq =>
    simp only [DeMorganFormula.occurrences, Finset.sum_add_distrib,
      DeMorganFormula.leafSize_and, DeMorganFormula.leafSize_or]
    exact Nat.add_le_add ihp ihq

/-- Nečiporuk's bound in integer form. If block `j` has more than `2^(k j - 1) + 1`
subfunctions whenever `k j > 0`, every formula uses at least `∑ j ∈ I, k j` leaves. -/
theorem neciporuk_formula_lower {n : ℕ} {ι : Type*} (I : Finset ι)
    (S : ι → Finset (Fin n)) (hS : (I : Set ι).PairwiseDisjoint S)
    (f : Cube n → Bool) (p : DeMorganFormula n) (hp : ∀ x, p.eval x = f x)
    (k : ι → ℕ) (hk : ∀ j ∈ I, 0 < k j → 2 ^ (k j - 1) + 1 < (subfunctions f (S j)).card) :
    ∑ j ∈ I, k j ≤ p.leafSize := by
  apply le_trans _ (sum_occurrences_le_leafSize I S hS p)
  apply Finset.sum_le_sum
  intro j hj
  by_contra! h
  have hcount := subfunctions_card_le p (S j)
  rw [funext hp] at hcount
  have hpow : 2 ^ p.occurrences (S j) ≤ 2 ^ (k j - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have := hk j hj (by omega)
  omega


/-! ### Concrete single-point bounds -/

private theorem eval_eq_of_zero_occurrences {n : ℕ} (p : DeMorganFormula n)
    (S : Finset (Fin n)) (h : p.occurrences S = 0) (x y : Cube n)
    (hxy : ∀ i, i ∉ S → x i = y i) : p.eval x = p.eval y := by
  induction p with
  | const => rfl
  | var i =>
    apply hxy
    intro hi
    simp [DeMorganFormula.occurrences, hi] at h
  | not p ih => exact congrArg Bool.not (ih h)
  | and p q ihp ihq =>
    obtain ⟨hp,hq⟩ := Nat.add_eq_zero_iff.mp h
    simp only [DeMorganFormula.eval, ihp hp, ihq hq]
  | or p q ihp ihq =>
    obtain ⟨hp,hq⟩ := Nat.add_eq_zero_iff.mp h
    simp only [DeMorganFormula.eval, ihp hp, ihq hq]

private theorem single_occurrence_unate {n : ℕ} (p : DeMorganFormula n) (i : Fin n)
    (h : p.occurrences {i} ≤ 1) :
    (∀ x : Cube n, x i = false → p.eval x ≤ p.eval (flip x i)) ∨
      (∀ x : Cube n, x i = false → p.eval (flip x i) ≤ p.eval x) := by
  have hz (q : DeMorganFormula n) (hq : q.occurrences {i} = 0) (x : Cube n) :
      q.eval x = q.eval (flip x i) :=
    eval_eq_of_zero_occurrences q {i} hq x _ (fun j hj => by
      have hne : j ≠ i := fun he => hj (Finset.mem_singleton.mpr he)
      simp [flip, hne])
  induction p with
  | const => exact Or.inl (fun _ _ => le_rfl)
  | var j =>
    by_cases hj : j = i
    · subst j
      exact Or.inl (fun x hx => by simp [DeMorganFormula.eval, flip, hx])
    · exact Or.inl (fun x _ => by simp [DeMorganFormula.eval, flip, hj])
  | not p ih =>
    have hnot (a b : Bool) (hab : a ≤ b) : (!b) ≤ (!a) := by
      cases a <;> cases b <;> first | decide | exact False.elim ((by decide : ¬ true ≤ false) hab)
    rcases ih h with hp | hp
    · exact Or.inr (fun x hx => hnot _ _ (hp x hx))
    · exact Or.inl (fun x hx => hnot _ _ (hp x hx))
  | and p q ihp ihq | or p q ihp ihq =>
    change p.occurrences {i} + q.occurrences {i} ≤ 1 at h
    by_cases hp : p.occurrences {i} = 0
    · rcases ihq (by omega) with hq | hq
      · left
        intro x hx
        have he := hz p hp x
        have hq := hq x hx
        simp only [DeMorganFormula.eval, ← he]
        cases p.eval x <;> simp only [Bool.false_and, Bool.true_and, Bool.false_or, Bool.true_or] <;>
          first | exact hq | exact le_rfl
      · right
        intro x hx
        have he := hz p hp x
        have hq := hq x hx
        simp only [DeMorganFormula.eval, ← he]
        cases p.eval x <;> simp only [Bool.false_and, Bool.true_and, Bool.false_or, Bool.true_or] <;>
          first | exact hq | exact le_rfl
    · have hq : q.occurrences {i} = 0 := by omega
      rcases ihp (by omega) with hp | hp
      · left
        intro x hx
        have he := hz q hq x
        have hp := hp x hx
        simp only [DeMorganFormula.eval, ← he]
        cases q.eval x <;> simp only [Bool.and_false, Bool.and_true, Bool.or_false, Bool.or_true] <;>
          first | exact hp | exact le_rfl
      · right
        intro x hx
        have he := hz q hq x
        have hp := hp x hx
        simp only [DeMorganFormula.eval, ← he]
        cases q.eval x <;> simp only [Bool.and_false, Bool.and_true, Bool.or_false, Bool.or_true] <;>
          first | exact hp | exact le_rfl

/-- On valid compressed keys the sign bit must occur at least twice, and some x-bit must occur. -/
theorem secp256k1_compressed_lsb_formula_occurrences (p : DeMorganFormula 257)
    (hp : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      p.eval (encodeCompressedSecp k) = decide (k % 2 = 1)) :
    2 ≤ p.occurrences {⟨256, by decide⟩} ∧
      1 ≤ p.occurrences (Finset.univ.erase ⟨256, by decide⟩) := by
  let i : Fin 257 := ⟨256, by decide⟩
  have hw (b : Bool) : ∃ x : Cube 257, x i = false ∧
      p.eval x = b ∧ p.eval (flip x i) = !b := by
    obtain ⟨k, hk, hs, hb⟩ := secp256k1_all_four_sign_lsb_classes false b
    have hbounds := Finset.mem_Icc.mp hk
    have hn : 0 < Secp256k1.n := by decide
    have hodd : Secp256k1.n % 2 = 1 := by decide
    have hk' : Secp256k1.n - k ∈ Finset.Icc 1 (Secp256k1.n - 1) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    refine ⟨encodeCompressedSecp k, hs, (hp _ hk).trans hb, ?_⟩
    change p.eval (fun j => if j = i then !(encodeCompressedSecp k i) else encodeCompressedSecp k j) = !b
    rw [← encodeCompressedSecp_neg hbounds.1 (by omega), hp _ hk', ← hb]
    have hmod : (Secp256k1.n-k) % 2 = 1 ↔ ¬ k % 2 = 1 := by omega
    by_cases hh : k % 2 = 1
    · have ht : ¬ (Secp256k1.n-k) % 2 = 1 := fun h => hmod.mp h hh
      simp [hh, ht]
    · have ht := hmod.mpr hh
      simp [hh, ht]
  obtain ⟨x, hx, hx₀, hx₁⟩ := hw false
  obtain ⟨y, hy, hy₁, hy₀⟩ := hw true
  constructor
  · change 2 ≤ p.occurrences {i}
    by_contra! h
    rcases single_occurrence_unate p i (by omega) with h | h
    · exact (by decide : ¬ true ≤ false) (by simpa only [hy₁, hy₀, Bool.not_true] using h y hy)
    · exact (by decide : ¬ true ≤ false) (by simpa only [hx₀, hx₁, Bool.not_false] using h x hx)
  · change 1 ≤ p.occurrences (Finset.univ.erase i)
    by_contra! h
    have he := eval_eq_of_zero_occurrences p (Finset.univ.erase i) (by omega) x y
      (fun j hj => by
        have : j = i := by simpa using hj
        subst j
        exact hx.trans hy.symm)
    simp [hx₀, hy₁] at he

theorem secp256k1_compressed_lsb_formula_leafSize_ge_three (p : DeMorganFormula 257)
    (hp : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      p.eval (encodeCompressedSecp k) = decide (k % 2 = 1)) : 3 ≤ p.leafSize := by
  let i : Fin 257 := ⟨256, by decide⟩
  let S : Bool → Finset (Fin 257) := fun b => if b then {i} else Finset.univ.erase i
  have hd : (↑(Finset.univ : Finset Bool) : Set Bool).PairwiseDisjoint S := by
    intro a _ b _ hab
    cases a <;> cases b <;> simp_all [S, Finset.disjoint_left]
  have hsum := sum_occurrences_le_leafSize Finset.univ S hd p
  rw [Fintype.sum_bool] at hsum
  simp [S] at hsum
  obtain ⟨h₁,h₂⟩ := secp256k1_compressed_lsb_formula_occurrences p hp
  change 2 ≤ p.occurrences {i} at h₁
  change 1 ≤ p.occurrences (Finset.univ.erase i) at h₂
  omega

namespace DeMorganFormula

variable {n k : ℕ}

/-- Compile separate output trees into one circuit whose programs share the input wires. -/
def compileOutputs (p : Fin k → DeMorganFormula n) : BoolCircuit n k :=
  (List.finRange k).foldr (fun j C =>
    (p j).toBoolCircuit.append C |>.comapOutputs (fun i =>
      if i = j then Fin.castAdd k 0 else Fin.natAdd 1 i))
    ((const (n := n) false).toBoolCircuit.comapOutputs (fun _ => 0))

@[simp] theorem eval_compileOutputs (p : Fin k → DeMorganFormula n) (x : Cube n) (i : Fin k) :
    evalBool (compileOutputs p) x i = (p i).eval x := by
  unfold compileOutputs
  let step (j : Fin k) (C : BoolCircuit n k) : BoolCircuit n k :=
    ((p j).toBoolCircuit.append C).comapOutputs (fun i =>
      if i = j then Fin.castAdd k 0 else Fin.natAdd 1 i)
  let init := (const (n := n) false).toBoolCircuit.comapOutputs (fun _ : Fin k => 0)
  change evalBool ((List.finRange k).foldr step init) x i = _
  have aux (l : List (Fin k)) (hi : i ∈ l) :
      evalBool (l.foldr step init) x i = (p i).eval x := by
    induction l with
    | nil => simp at hi
    | cons j l ih =>
      simp only [List.foldr_cons, step, evalBool, Circuit.eval_comapOutputs, Circuit.eval_append,
        Function.comp_apply]
      by_cases h : i = j
      · subst j
        simp only [↓reduceIte, Fin.append_left]
        exact eval_toBoolCircuit _ _
      · simp only [h, ↓reduceIte, Fin.append_right]
        exact ih ((List.mem_cons.mp hi).resolve_left h)
  exact aux _ (List.mem_finRange _)

private theorem depth_append_left (P : Program Boolean.signature n k)
    {g : ℕ} (Q : Program Boolean.signature n g) (w : Wire n k) :
    (P.append Wire.input Q).wireDepths (w.castAdd g) = P.wireDepths w := by
  induction Q with
  | empty => cases w <;> rfl
  | gate Q line ih =>
    cases w <;> exact (Program.wireDepths_gate_castSucc _ _ _).trans ih

private theorem outputDepth_select_left {m : ℕ} (L : BoolCircuit n 1) (R : BoolCircuit n m)
    (j : Fin m) :
    ((L.append R).comapOutputs (fun i => if i = j then Fin.castAdd m 0 else Fin.natAdd 1 i)
      ).outputDepths j = L.outputDepths 0 := by
  simp only [Circuit.outputDepths, Circuit.comapOutputs, Circuit.append, ↓reduceIte,
    Fin.append_left, Function.comp_apply]
  exact depth_append_left L.program R.program (L.outputs 0)

end DeMorganFormula

private theorem exact_output_depth_for_compilation (p : Fin 256 → DeMorganFormula 513)
    (hp : ∀ x : ZMod Secp256k1.n,
      (decodeNat (fun j => (p j).eval (encodeSecpPoint (x • Secp256k1.gen))) :
        ZMod Secp256k1.n) = x) (j : Fin 256) (L : BoolCircuit 513 1)
    (hL : ∀ x, evalBool L x 0 = (p j).eval x) :
    3 ≤ L.outputDepths 0 := by
  let C := (L.append (DeMorganFormula.compileOutputs p)).comapOutputs (fun i =>
    if i = j then Fin.castAdd 256 0 else Fin.natAdd 1 i)
  have hC : SolvesSecpExact C := by
    intro x
    unfold solvesSecpAt
    have he : evalBool C (encodeSecpPoint (x • Secp256k1.gen)) =
        (fun i => (p i).eval (encodeSecpPoint (x • Secp256k1.gen))) := by
      funext i
      simp only [C, evalBool, Circuit.eval_comapOutputs, Circuit.eval_append, Function.comp_apply]
      by_cases hi : i = j
      · subst i
        simp only [↓reduceIte, Fin.append_left]
        exact hL _
      · simp only [hi, ↓reduceIte, Fin.append_right]
        exact DeMorganFormula.eval_compileOutputs _ _ _
    rw [he]
    exact hp x
  have hdepth := RhoFloor.ConcreteCircuitPush.secp256k1_exact_every_output_depth_ge_three C hC j
  exact (DeMorganFormula.outputDepth_select_left L _ j) ▸ hdepth


/-- Every separately compiled output tree for exact recovery has depth at least three. -/
theorem secp256k1_exact_formula_output_depth (p : Fin 256 → DeMorganFormula 513)
    (hp : ∀ x : ZMod Secp256k1.n,
      (decodeNat (fun j => (p j).eval (encodeSecpPoint (x • Secp256k1.gen))) :
        ZMod Secp256k1.n) = x) (j : Fin 256) :
    3 ≤ (p j).toBoolCircuit.outputDepths 0 :=
  exact_output_depth_for_compilation p hp j _ ((p j).eval_toBoolCircuit)

namespace DeMorganFormula

private theorem LiteralTree.leaves_pos {n : ℕ} (p : LiteralTree n) :
    0 < p.toFormula.leafSize := by
  induction p with
  | lit b i => cases b <;> simp [LiteralTree.toFormula]
  | and p q hp hq | or p q hp hq =>
    simp only [LiteralTree.toFormula, leafSize_and, leafSize_or]
    omega

private theorem LiteralTree.single_of_leafSize_le_one {n : ℕ} (p : LiteralTree n)
    (h : p.toFormula.leafSize ≤ 1) : ∃ b i, p = .lit b i := by
  cases p with
  | lit b i => exact ⟨b,i,rfl⟩
  | and p q | or p q =>
    simp only [LiteralTree.toFormula, leafSize_and, leafSize_or] at h
    have := p.leaves_pos
    have := q.leaves_pos
    omega

private theorem LiteralTree.shallow_of_leafSize_le_two {n : ℕ} (p : LiteralTree n)
    (h : p.toFormula.leafSize ≤ 2) : p.toFormula.toBoolCircuit.outputDepths 0 ≤ 2 := by
  cases p with
  | lit b i =>
    cases b
    · change 0 ≤ 2
      decide
    · change 1 ≤ 2
      decide
  | and p q | or p q =>
    simp only [LiteralTree.toFormula, leafSize_and, leafSize_or] at h
    have := p.leaves_pos
    have := q.leaves_pos
    obtain ⟨b,i,rfl⟩ := p.single_of_leafSize_le_one (by omega)
    obtain ⟨c,j,rfl⟩ := q.single_of_leafSize_le_one (by omega)
    cases b <;> cases c <;> first | (change 1 ≤ 2; decide) | (change 2 ≤ 2; decide)

theorem toLeafLinearCircuit_shallow_of_leafSize_le_two {n : ℕ} (p : DeMorganFormula n)
    (h : p.leafSize ≤ 2) : p.toLeafLinearCircuit.outputDepths 0 ≤ 2 := by
  unfold toLeafLinearCircuit
  have hl := (p.reduce_leafSize_le false).trans h
  cases hr : p.reduce false with
  | inl b =>
    change 1 ≤ 2
    decide
  | inr q =>
    rw [hr] at hl
    exact q.shallow_of_leafSize_le_two hl

end DeMorganFormula

/-- After reducing constants and pushing negations to leaves, any tree with at most two
variable leaves has depth at most two. Exact recovery requires at least three leaves per bit. -/
theorem secp256k1_exact_each_formula_leafSize_ge_three (p : Fin 256 → DeMorganFormula 513)
    (hp : ∀ x : ZMod Secp256k1.n,
      (decodeNat (fun j => (p j).eval (encodeSecpPoint (x • Secp256k1.gen))) :
        ZMod Secp256k1.n) = x) (j : Fin 256) :
    3 ≤ (p j).leafSize := by
  have hd := exact_output_depth_for_compilation p hp j _ (p j).eval_toLeafLinearCircuit
  by_contra! h
  have hs := (p j).toLeafLinearCircuit_shallow_of_leafSize_le_two (by omega)
  omega

/-- Independent formulas recovering all 256 scalar bits use at least 768 variable leaves in sum. -/
theorem secp256k1_exact_formula_sum_leafSize_lower (p : Fin 256 → DeMorganFormula 513)
    (hp : ∀ x : ZMod Secp256k1.n,
      (decodeNat (fun j => (p j).eval (encodeSecpPoint (x • Secp256k1.gen))) :
        ZMod Secp256k1.n) = x) :
    768 ≤ ∑ j, (p j).leafSize := by
  calc
    768 = ∑ _j : Fin 256, (3 : ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun j _ => secp256k1_exact_each_formula_leafSize_ge_three p hp j

end RhoFloor.FormulaHittingFloor
