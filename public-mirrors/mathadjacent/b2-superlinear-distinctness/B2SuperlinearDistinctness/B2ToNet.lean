import B2SuperlinearDistinctness.CircuitOps
import OAI.LinearAlgebra.MatrixExponent.Diagram.Present

/-!
# Linear-Size Compiler from Unrestricted Full-`B_2` Circuits to Trivalent Tensor Networks

Given any single-output full-16-gate `B_2` Boolean circuit `C : B2Circuit N 1` (arbitrary fan-out,
arbitrary depth, free constants `0/1`) and any field `F`, we construct a trivalent directed
multigraph `circuitDiagram F C : Diagram F (word N) .unit` with:
- Exact vertex count `Fintype.card (circuitDiagram F C).V = 4 * C.size + 2 * N + 6`,
- Every vertex of total arity `≤ 3` (`Diagram.Trivalent`),
- Exact contraction tensor `(circuitDiagram F C).eval x () = if C.eval (wordToFin N x) 0 = true then 1 else 0`.

Applying `OAI.LinearAlgebra.MatrixExponent.Diagram.net` yields a trivalent `Net F` with
`4 * C.size + 2 * N + 6` vertices, and pre-composing with the zero-cost structural rewiring
`listsFlatEquiv w t` yields `Realizes F w t (4 * C.size + 3 * t * listBits w + 6)` whenever `C`
computes `batchElementDistinctnessAnd w t` (and at `t = 1`, `elementDistinctness w`).
-/

namespace B2SuperlinearDistinctness

open OAI.LinearAlgebra.MatrixExponent

/-! ## Canonical Bit-Position Equivalences -/

/-- Exact row-major bijection `Fin a × Fin b ≃ Fin (a * b)` with `(i, j) ↦ i * b + j`. -/
def flatProdEquiv (a b : ℕ) : Fin a × Fin b ≃ Fin (a * b) where
  toFun p := ⟨p.1.val * b + p.2.val, by
    have h1 : p.1.val * b + p.2.val < (p.1.val + 1) * b := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left p.2.isLt _
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right b p.1.isLt)⟩
  invFun idx :=
    have hb : 0 < b := by
      by_contra h
      have hb0 : b = 0 := Nat.eq_zero_of_not_pos h
      subst hb0
      exact Nat.not_lt_zero idx.val (by simpa using idx.isLt)
    (⟨idx.val / b, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm a b))⟩,
     ⟨idx.val % b, Nat.mod_lt _ hb⟩)
  left_inv p := by
    have hb : 0 < b := Nat.pos_of_ne_zero (by
      intro h; subst h; exact Nat.not_lt_zero p.2.val p.2.isLt)
    ext
    · dsimp only
      rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
    · dsimp only
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv idx := by
    have hb : 0 < b := by
      by_contra h
      have hb0 : b = 0 := Nat.eq_zero_of_not_pos h
      subst hb0
      exact Nat.not_lt_zero idx.val (by simpa using idx.isLt)
    ext
    dsimp only
    rw [Nat.mul_comm]
    exact Nat.div_add_mod idx.val b

/-- Canonical bijection between `Fin n` and `slots (word n)`. -/
def wordSlotEquiv : (n : ℕ) → Fin n ≃ slots (word n)
  | 0 => Equiv.equivOfIsEmpty (Fin 0) Empty
  | n + 1 =>
      { toFun := Fin.cases (.inl ()) (fun i => .inr (wordSlotEquiv n i))
        invFun := Sum.elim (fun _ => 0) (fun s => ((wordSlotEquiv n).symm s).succ)
        left_inv := fun i => Fin.cases rfl (fun j => by simp) i
        right_inv := fun s => by
          rcases s with ⟨⟩ | s
          · rfl
          · simp }

/-- View a `Val (word n)` bundle as a bit-vector `Fin n → Bool`. -/
def wordToFin (n : ℕ) (x : Val (word n)) : Fin n → Bool :=
  fun i => bits (word n) x (wordSlotEquiv n i)

/-! ## Finite Indexing of Circuit Wires and Consumer Slots -/

/-- Explicit equivalence `B2Wire N S ≃ Fin N ⊕ Bool ⊕ Fin S`. -/
def wireEquiv (N S : ℕ) : B2Wire N S ≃ Fin N ⊕ Bool ⊕ Fin S where
  toFun
    | .input i => .inl i
    | .const b => .inr (.inl b)
    | .gate u => .inr (.inr u)
  invFun
    | .inl i => .input i
    | .inr (.inl b) => .const b
    | .inr (.inr u) => .gate u
  left_inv w := by cases w <;> rfl
  right_inv s := by rcases s with i | b | u <;> rfl

instance instFintypeB2Wire (N S : ℕ) : Fintype (B2Wire N S) :=
  Fintype.ofEquiv _ (wireEquiv N S).symm

theorem card_b2Wire (N S : ℕ) : Fintype.card (B2Wire N S) = N + 2 + S := by
  rw [Fintype.card_congr (wireEquiv N S)]
  simp [Nat.add_assoc]

/-- All `2 * S + 1` consumer slots of a single-output `B2Circuit N 1` of size `S`:
left/right gate inputs `Sum.inl (u, false/true)` and the circuit output `Sum.inr ()`. -/
abbrev Consumers (S : ℕ) : Type := (Fin S × Bool) ⊕ Unit

/-- Which wire each consumer slot reads. -/
def readWire {N : ℕ} (C : B2Circuit N 1) : Consumers C.size → B2Wire N C.size
  | .inl (u, false) => (C.program.getGate u).2.1
  | .inl (u, true) => (C.program.getGate u).2.2
  | .inr () => C.outputs 0

/-- Number of consumer slots reading wire `w`. -/
noncomputable def wireDeg {N : ℕ} (C : B2Circuit N 1) (w : B2Wire N C.size) : ℕ :=
  Fintype.card {c : Consumers C.size // readWire C c = w}

/-- Arbitrary `Fintype.equivFin` numbering of the consumers reading wire `w`. -/
noncomputable def useEquiv {N : ℕ} (C : B2Circuit N 1) (w : B2Wire N C.size) :
    {c : Consumers C.size // readWire C c = w} ≃ Fin (wireDeg C w) :=
  Fintype.equivFin _

/-- Index type for fan-out copy vertices: one copy vertex per `(wire, consumer-rank)`. -/
abbrev CopyIdx {N : ℕ} (C : B2Circuit N 1) : Type :=
  Σ w : B2Wire N C.size, Fin (wireDeg C w)

private theorem copyIdx_mk_eq {N : ℕ} (C : B2Circuit N 1) {w₁ w₂ : B2Wire N C.size}
    (hw : w₁ = w₂) (c : {c : Consumers C.size // readWire C c = w₁}) :
    (⟨w₁, useEquiv C w₁ c⟩ : CopyIdx C) = ⟨w₂, useEquiv C w₂ ⟨c.1, hw ▸ c.2⟩⟩ := by
  subst hw
  rfl

/-- Bijection between fan-out copy vertices and consumer slots. -/
noncomputable def copyEquiv {N : ℕ} (C : B2Circuit N 1) :
    CopyIdx C ≃ Consumers C.size where
  toFun p := ((useEquiv C p.1).symm p.2).1
  invFun c := ⟨readWire C c, useEquiv C (readWire C c) ⟨c, rfl⟩⟩
  left_inv p := by
    rcases p with ⟨w, k⟩
    dsimp only
    have hw : readWire C ((useEquiv C w).symm k).1 = w := ((useEquiv C w).symm k).2
    rw [copyIdx_mk_eq C hw ⟨((useEquiv C w).symm k).1, rfl⟩]
    simp
  right_inv c := by
    simp

theorem readWire_copyEquiv {N : ℕ} (C : B2Circuit N 1) (p : CopyIdx C) :
    readWire C (copyEquiv C p) = p.1 :=
  ((useEquiv C p.1).symm p.2).2

/-! ## Trivalent Diagram Construction for Any `B2Circuit N 1` -/

/-- Vertex set of the compiled trivalent diagram:
- `inl w`: producer of wire `w` (`buf` for input, `const` for constant, `gate` for gate)
- `inr (inl p)`: fan-out copy vertex along `w`'s chain
- `inr (inr (inl w))`: terminal discard vertex ending `w`'s chain
- `inr (inr (inr ()))`: output-pinning vertex testing `output = true` -/
abbrev CircuitV {N : ℕ} (C : B2Circuit N 1) : Type :=
  B2Wire N C.size ⊕ CopyIdx C ⊕ B2Wire N C.size ⊕ Unit

/-- Internal edge set: fan-out chain edges `⟨w, j⟩` plus consumer-delivery edges `c`. -/
abbrev ChainEdge {N : ℕ} (C : B2Circuit N 1) : Type :=
  Σ w : B2Wire N C.size, Fin (wireDeg C w + 1)

abbrev CircuitE {N : ℕ} (C : B2Circuit N 1) : Type :=
  ChainEdge C ⊕ Consumers C.size

/-- Vertex truth tables (every vertex has total arity `≤ 3`). -/
def circuitTable (F : Type) [Field F] {N : ℕ} (C : B2Circuit N 1) :
    CircuitV C → Table F
  | .inl (.input _) =>
      ⟨.bit, .bit, fun a b => if a = b then 1 else 0⟩
  | .inl (.const b) =>
      ⟨.unit, .bit, fun _ c => if c = b then 1 else 0⟩
  | .inl (.gate u) =>
      ⟨.pair .bit .bit, .bit, fun ab c =>
        if (C.program.getGate u).1 ab.1 ab.2 = c then 1 else 0⟩
  | .inr (.inl _) =>
      ⟨.bit, .pair .bit .bit, fun a bc => if a = bc.1 ∧ a = bc.2 then 1 else 0⟩
  | .inr (.inr (.inl _)) =>
      ⟨.bit, .unit, fun _ _ => 1⟩
  | .inr (.inr (.inr ())) =>
      ⟨.bit, .unit, fun b _ => if b = true then 1 else 0⟩

private def prodOutSlot {F : Type} [Field F] {N : ℕ} (C : B2Circuit N 1) :
    (w : B2Wire N C.size) → Σ v : CircuitV C, slots (circuitTable F C v).2.1
  | .input i => ⟨.inl (.input i), ()⟩
  | .const b => ⟨.inl (.const b), ()⟩
  | .gate u => ⟨.inl (.gate u), ()⟩

/-- Input-slot incidence bijection `src`. -/
noncomputable def circuitSrc (F : Type) [Field F] {N : ℕ} (C : B2Circuit N 1) :
    (Σ v : CircuitV C, slots (circuitTable F C v).1) ≃ slots (word N) ⊕ CircuitE C where
  toFun
    | ⟨.inl (.input i), ()⟩ => .inl (wordSlotEquiv N i)
    | ⟨.inl (.const _), e⟩ => e.elim
    | ⟨.inl (.gate u), .inl ()⟩ => .inr (.inr (.inl (u, false)))
    | ⟨.inl (.gate u), .inr ()⟩ => .inr (.inr (.inl (u, true)))
    | ⟨.inr (.inl ⟨w, k⟩), ()⟩ => .inr (.inl ⟨w, k.castSucc⟩)
    | ⟨.inr (.inr (.inl w)), ()⟩ => .inr (.inl ⟨w, Fin.last (wireDeg C w)⟩)
    | ⟨.inr (.inr (.inr ())), ()⟩ => .inr (.inr (.inr ()))
  invFun
    | .inl s => ⟨.inl (.input ((wordSlotEquiv N).symm s)), ()⟩
    | .inr (.inl ⟨w, j⟩) =>
        Fin.lastCases
          ⟨.inr (.inr (.inl w)), ()⟩
          (fun k => ⟨.inr (.inl ⟨w, k⟩), ()⟩)
          j
    | .inr (.inr (.inl (u, false))) => ⟨.inl (.gate u), .inl ()⟩
    | .inr (.inr (.inl (u, true))) => ⟨.inl (.gate u), .inr ()⟩
    | .inr (.inr (.inr ())) => ⟨.inr (.inr (.inr ())), ()⟩
  left_inv p := by
    rcases p with ⟨v, s⟩
    rcases v with w | ⟨w, k⟩ | w | ⟨⟩
    · cases w with
      | input i =>
        rcases s with ⟨⟩
        dsimp only
        rw [Equiv.symm_apply_apply]
      | const b => exact s.elim
      | gate u =>
        rcases s with ⟨⟩ | ⟨⟩ <;> rfl
    · rcases s with ⟨⟩
      simp
    · rcases s with ⟨⟩
      simp
    · rcases s with ⟨⟩
      rfl
  right_inv e := by
    rcases e with s | ⟨w, j⟩ | c
    · simp
    · refine Fin.lastCases ?_ ?_ j
      · simp
      · intro k; simp
    · rcases c with ⟨u, b⟩ | ⟨⟩
      · cases b <;> rfl
      · rfl

/-- Output-slot incidence bijection `dst`. -/
noncomputable def circuitDst (F : Type) [Field F] {N : ℕ} (C : B2Circuit N 1) :
    (Σ v : CircuitV C, slots (circuitTable F C v).2.1) ≃ slots .unit ⊕ CircuitE C where
  toFun
    | ⟨.inl (.input i), ()⟩ => .inr (.inl ⟨.input i, 0⟩)
    | ⟨.inl (.const b), ()⟩ => .inr (.inl ⟨.const b, 0⟩)
    | ⟨.inl (.gate u), ()⟩ => .inr (.inl ⟨.gate u, 0⟩)
    | ⟨.inr (.inl p), .inl ()⟩ => .inr (.inr (copyEquiv C p))
    | ⟨.inr (.inl ⟨w, k⟩), .inr ()⟩ => .inr (.inl ⟨w, k.succ⟩)
    | ⟨.inr (.inr (.inl _)), e⟩ => e.elim
    | ⟨.inr (.inr (.inr ())), e⟩ => e.elim
  invFun
    | .inl e => e.elim
    | .inr (.inl ⟨w, j⟩) =>
        Fin.cases (prodOutSlot C w) (fun k => ⟨.inr (.inl ⟨w, k⟩), .inr ()⟩) j
    | .inr (.inr c) => ⟨.inr (.inl ((copyEquiv C).symm c)), .inl ()⟩
  left_inv p := by
    rcases p with ⟨v, s⟩
    rcases v with w | ⟨w, k⟩ | w | ⟨⟩
    · cases w with
      | input i => rcases s with ⟨⟩; rfl
      | const b => rcases s with ⟨⟩; rfl
      | gate u => rcases s with ⟨⟩; rfl
    · rcases s with ⟨⟩ | ⟨⟩
      · dsimp only
        rw [Equiv.symm_apply_apply]
      · simp
    · exact s.elim
    · exact s.elim
  right_inv e := by
    rcases e with e | ⟨w, j⟩ | c
    · exact e.elim
    · refine Fin.cases ?_ ?_ j
      · cases w <;> rfl
      · intro k; simp
    · simp

/-- The compiled trivalent `Diagram F (word N) .unit` of `C : B2Circuit N 1`. -/
noncomputable def circuitDiagram (F : Type) [Field F] {N : ℕ} (C : B2Circuit N 1) :
    Diagram F (word N) .unit where
  V := CircuitV C
  E := CircuitE C
  table := circuitTable F C
  src := circuitSrc F C
  dst := circuitDst F C

theorem circuitDiagram_trivalent (F : Type) [Field F] {N : ℕ} (C : B2Circuit N 1) :
    (circuitDiagram F C).Trivalent := by
  intro v
  rcases v with w | p | w | ⟨⟩
  · cases w <;> simp [Diagram.arity, circuitDiagram, circuitTable, wd]
  · simp [Diagram.arity, circuitDiagram, circuitTable, wd]
  · simp [Diagram.arity, circuitDiagram, circuitTable, wd]
  · simp [Diagram.arity, circuitDiagram, circuitTable, wd]

theorem circuitDiagram_card_V (F : Type) [Field F] {N : ℕ} (C : B2Circuit N 1) :
    Fintype.card (circuitDiagram F C).V = 4 * C.size + 2 * N + 6 := by
  change Fintype.card (CircuitV C) = _
  simp only [Fintype.card_sum, card_b2Wire, Fintype.card_unique]
  have hcopy : Fintype.card (CopyIdx C) = 2 * C.size + 1 := by
    rw [Fintype.card_congr (copyEquiv C)]
    simp [Consumers, Nat.mul_comm]
  rw [hcopy]
  omega

/-! ## Exact Evaluation of `circuitDiagram F C` -/

/-- Canonical edge assignment carrying every wire's true Boolean value. -/
def canonicalAssign {N : ℕ} (C : B2Circuit N 1) (x : Val (word N)) : CircuitE C → Bool
  | .inl ⟨w, _⟩ => C.program.trace (wordToFin N x) w
  | .inr c => C.program.trace (wordToFin N x) (readWire C c)

private theorem vertex_input (F : Type) [Field F] {N : ℕ} (C : B2Circuit N 1)
    (x : Val (word N)) (z : CircuitE C → Bool) (i : Fin N) :
    (circuitDiagram F C).vertex x () z (.inl (.input i)) =
      if wordToFin N x i = z (.inl ⟨.input i, 0⟩) then 1 else 0 := rfl

private theorem vertex_const (F : Type) [Field F] {N : ℕ} (C : B2Circuit N 1)
    (x : Val (word N)) (z : CircuitE C → Bool) (b : Bool) :
    (circuitDiagram F C).vertex x () z (.inl (.const b)) =
      if z (.inl ⟨.const b, 0⟩) = b then 1 else 0 := rfl

private theorem vertex_gate (F : Type) [Field F] {N : ℕ} (C : B2Circuit N 1)
    (x : Val (word N)) (z : CircuitE C → Bool) (u : Fin C.size) :
    (circuitDiagram F C).vertex x () z (.inl (.gate u)) =
      if (C.program.getGate u).1 (z (.inr (.inl (u, false)))) (z (.inr (.inl (u, true)))) =
        z (.inl ⟨.gate u, 0⟩) then 1 else 0 := rfl

private theorem vertex_copy (F : Type) [Field F] {N : ℕ} (C : B2Circuit N 1)
    (x : Val (word N)) (z : CircuitE C → Bool) (w : B2Wire N C.size) (k : Fin (wireDeg C w)) :
    (circuitDiagram F C).vertex x () z (.inr (.inl ⟨w, k⟩)) =
      if z (.inl ⟨w, k.castSucc⟩) = z (.inr (copyEquiv C ⟨w, k⟩)) ∧
         z (.inl ⟨w, k.castSucc⟩) = z (.inl ⟨w, k.succ⟩) then 1 else 0 := rfl

private theorem vertex_drop (F : Type) [Field F] {N : ℕ} (C : B2Circuit N 1)
    (x : Val (word N)) (z : CircuitE C → Bool) (w : B2Wire N C.size) :
    (circuitDiagram F C).vertex x () z (.inr (.inr (.inl w))) = 1 := rfl

private theorem vertex_pin (F : Type) [Field F] {N : ℕ} (C : B2Circuit N 1)
    (x : Val (word N)) (z : CircuitE C → Bool) :
    (circuitDiagram F C).vertex x () z (.inr (.inr (.inr ()))) =
      if z (.inr (.inr ())) = true then 1 else 0 := rfl

private theorem prod_eq_zero_of_ne_canonical (F : Type) [Field F] {N : ℕ} (C : B2Circuit N 1)
    (x : Val (word N)) (z : CircuitE C → Bool) (hz : z ≠ canonicalAssign C x) :
    ∏ v : (circuitDiagram F C).V, (circuitDiagram F C).vertex x () z v = 0 := by
  by_contra hne
  have hv : ∀ v : (circuitDiagram F C).V, (circuitDiagram F C).vertex x () z v ≠ 0 := by
    intro v
    exact (Finset.prod_ne_zero_iff.mp hne) v (Finset.mem_univ v)
  have hcopy_step : ∀ (w : B2Wire N C.size) (k : Fin (wireDeg C w)),
      z (.inl ⟨w, k.castSucc⟩) = z (.inr (copyEquiv C ⟨w, k⟩)) ∧
      z (.inl ⟨w, k.castSucc⟩) = z (.inl ⟨w, k.succ⟩) := by
    intro w k
    have hk := hv (.inr (.inl ⟨w, k⟩))
    rw [vertex_copy] at hk
    by_contra h
    exact hk (by simp [h])
  have hchain : ∀ (w : B2Wire N C.size),
      z (.inl ⟨w, 0⟩) = C.program.trace (wordToFin N x) w →
      (∀ j : Fin (wireDeg C w + 1), z (.inl ⟨w, j⟩) = C.program.trace (wordToFin N x) w) ∧
      (∀ c : Consumers C.size, readWire C c = w →
        z (.inr c) = C.program.trace (wordToFin N x) w) := by
    intro w h0
    have hidx : ∀ (k : ℕ) (hk : k < wireDeg C w + 1),
        z (.inl ⟨w, ⟨k, hk⟩⟩) = C.program.trace (wordToFin N x) w := by
      intro k
      induction k with
      | zero => intro _; exact h0
      | succ k ih =>
        intro hk
        let kf : Fin (wireDeg C w) := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        have hstep := (hcopy_step w kf).2
        have hprev := ih (Nat.lt_of_succ_lt hk)
        exact hstep.symm.trans hprev
    refine ⟨fun j => hidx j.val j.isLt, ?_⟩
    intro c hc
    let p : CopyIdx C := (copyEquiv C).symm c
    have hp_eq : copyEquiv C p = c := (copyEquiv C).apply_symm_apply c
    have hp1 : p.1 = w := by
      have := readWire_copyEquiv C p
      rw [hp_eq, hc] at this
      exact this.symm
    rcases p with ⟨w', k⟩
    dsimp only at hp1
    subst hp1
    have hstep := (hcopy_step w' k).1
    rw [← hp_eq, ← hstep]
    exact hidx k.val (Nat.lt_trans k.isLt (Nat.lt_succ_self _))
  have hwire0 : ∀ w : B2Wire N C.size,
      z (.inl ⟨w, 0⟩) = C.program.trace (wordToFin N x) w := by
    have hgate : ∀ (m : ℕ) (hm : m < C.size),
        z (.inl ⟨.gate ⟨m, hm⟩, 0⟩) = C.program.trace (wordToFin N x) (.gate ⟨m, hm⟩) := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
        intro hm
        let u : Fin C.size := ⟨m, hm⟩
        have hprev_wire : ∀ w : B2Wire N C.size, w.ltGate u →
            z (.inl ⟨w, 0⟩) = C.program.trace (wordToFin N x) w := by
          intro w hw
          cases w with
          | input i =>
            have hi := hv (.inl (.input i))
            rw [vertex_input] at hi
            by_contra h
            simp only [B2Program.trace] at h
            exact hi (by simp [Ne.symm h])
          | const b =>
            have hb := hv (.inl (.const b))
            rw [vertex_const] at hb
            by_contra h
            simp only [B2Program.trace] at h
            exact hb (by simp [h])
          | gate v =>
            exact ih v.val hw v.isLt
        obtain ⟨hl_lt, hr_lt⟩ := C.program.getGate_lt u
        have hl0 := hprev_wire _ hl_lt
        have hr0 := hprev_wire _ hr_lt
        have hl_c := (hchain _ hl0).2 (.inl (u, false)) rfl
        have hr_c := (hchain _ hr0).2 (.inl (u, true)) rfl
        have hu := hv (.inl (.gate u))
        rw [vertex_gate] at hu
        have heq : (C.program.getGate u).1 (z (.inr (.inl (u, false))))
            (z (.inr (.inl (u, true)))) = z (.inl ⟨.gate u, 0⟩) := by
          by_contra h
          exact hu (by simp [h])
        rw [← heq, hl_c, hr_c]
        exact (C.program.eval_eq_getGate (wordToFin N x) u).symm
    intro w
    cases w with
    | input i =>
      have hi := hv (.inl (.input i))
      rw [vertex_input] at hi
      by_contra h
      simp only [B2Program.trace] at h
      exact hi (by simp [Ne.symm h])
    | const b =>
      have hb := hv (.inl (.const b))
      rw [vertex_const] at hb
      by_contra h
      simp only [B2Program.trace] at h
      exact hb (by simp [h])
    | gate u =>
      exact hgate u.val u.isLt
  apply hz
  funext e
  rcases e with ⟨w, j⟩ | c
  · exact (hchain w (hwire0 w)).1 j
  · exact (hchain (readWire C c) (hwire0 (readWire C c))).2 c rfl

theorem circuitDiagram_eval (F : Type) [Field F] {N : ℕ} (C : B2Circuit N 1)
    (x : Val (word N)) :
    (circuitDiagram F C).eval x () = if C.eval (wordToFin N x) 0 = true then 1 else 0 := by
  unfold Diagram.eval
  let z₀ : (circuitDiagram F C).E → Bool := canonicalAssign C x
  trans (∏ v : (circuitDiagram F C).V, (circuitDiagram F C).vertex x () z₀ v)
  · refine Finset.sum_eq_single z₀ ?_ ?_
    · intro z _ hz
      exact prod_eq_zero_of_ne_canonical F C x z hz
    · intro h
      exact (h (by simp)).elim
  · let fv : CircuitV C → F := fun v => (circuitDiagram F C).vertex x () z₀ v
    change ∏ v : CircuitV C, fv v = _
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type]
    have hprod1 : ∏ w : B2Wire N C.size, fv (.inl w) = 1 := by
      apply Finset.prod_eq_one
      intro w _
      cases w with
      | input i =>
        change (circuitDiagram F C).vertex x () (canonicalAssign C x) (.inl (.input i)) = 1
        rw [vertex_input]
        simp [canonicalAssign, B2Program.trace]
      | const b =>
        change (circuitDiagram F C).vertex x () (canonicalAssign C x) (.inl (.const b)) = 1
        rw [vertex_const]
        simp [canonicalAssign, B2Program.trace]
      | gate u =>
        change (circuitDiagram F C).vertex x () (canonicalAssign C x) (.inl (.gate u)) = 1
        rw [vertex_gate]
        exact ite_eq_left_iff.mpr fun h => (h (C.program.eval_eq_getGate (wordToFin N x) u).symm).elim
    have hprod2 : ∏ p : CopyIdx C, fv (.inr (.inl p)) = 1 := by
      apply Finset.prod_eq_one
      intro p _
      rcases p with ⟨w, k⟩
      change (circuitDiagram F C).vertex x () (canonicalAssign C x) (.inr (.inl ⟨w, k⟩)) = 1
      rw [vertex_copy]
      simp only [canonicalAssign, readWire_copyEquiv, and_self, ite_true]
    have hprod3 : ∏ w : B2Wire N C.size, fv (.inr (.inr (.inl w))) = 1 := by
      apply Finset.prod_eq_one
      intro w _
      exact vertex_drop F C x (canonicalAssign C x) w
    have hprod4 : ∏ u : Unit, fv (.inr (.inr (.inr u))) =
        if C.eval (wordToFin N x) 0 = true then 1 else 0 := by
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.prod_singleton]
      rfl
    rw [hprod1, hprod2, hprod3, hprod4, one_mul, one_mul, one_mul]

/-- **Linear-Size Full-`B_2` Circuit to Trivalent `Net F` Compiler.**
Any single-output full-`B_2` circuit `C : B2Circuit N 1` compiles to a trivalent tensor network
`Net F (word N) .unit` with exactly `4 * C.size + 2 * N + 6` vertices. -/
theorem net_of_b2Circuit (F : Type) [Field F] {N : ℕ} (C : B2Circuit N 1) :
    Net F (word N) .unit
      (fun x _ => if C.eval (wordToFin N x) 0 = true then 1 else 0)
      (4 * C.size + 2 * N + 6) := by
  have hnet := Diagram.net (circuitDiagram F C) (circuitDiagram_trivalent F C)
  rw [circuitDiagram_card_V F C] at hnet
  have heq : (circuitDiagram F C).eval =
      fun x _ => if C.eval (wordToFin N x) 0 = true then 1 else 0 := by
    funext x y
    cases y
    exact circuitDiagram_eval F C x
  rwa [heq] at hnet

/-! ## Structural Bit-Indexing Bridge to `lists w t` and `Realizes F w t` -/

private def finTwoPowSucc (w : ℕ) : Fin (2 ^ (w + 1)) ≃ Fin (2 ^ w) ⊕ Fin (2 ^ w) :=
  (finCongr (by rw [pow_succ, mul_two])).trans finSumFinEquiv.symm

/-- Canonical left-to-right leaf-and-slot bijection for `tree w a`. -/
def treeSlotEquiv (a : Wire) : (w : ℕ) → Fin (2 ^ w) × slots a ≃ slots (tree w a)
  | 0 =>
      { toFun := fun p => p.2
        invFun := fun s => (⟨0, by decide⟩, s)
        left_inv := fun ⟨j, s⟩ => by
          ext
          · exact (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp j.isLt)).symm
          · rfl
        right_inv := fun _ => rfl }
  | w + 1 =>
      ((finTwoPowSucc w).prodCongr (Equiv.refl (slots a))).trans
        ((Equiv.sumProdDistrib (Fin (2 ^ w)) (Fin (2 ^ w)) (slots a)).trans
          ((treeSlotEquiv a w).sumCongr (treeSlotEquiv a w)))

/-- Canonical list-index-and-tree-slot bijection for `lists w t`. -/
def listsSlotEquiv (w : ℕ) :
    (t : ℕ) → Fin t × slots (tree w (word (2 * w))) ≃ slots (lists w t)
  | 0 => Equiv.equivOfIsEmpty _ _
  | t + 1 =>
      { toFun := fun p => Fin.cases (.inl p.2) (fun m => .inr (listsSlotEquiv w t (m, p.2))) p.1
        invFun := Sum.elim (fun s => (0, s))
          (fun s => let q := (listsSlotEquiv w t).symm s; (q.1.succ, q.2))
        left_inv := fun ⟨m, s⟩ => Fin.cases rfl (fun m' => by simp) m
        right_inv := fun s => by
          rcases s with s | s
          · rfl
          · simp }

/-- Full structural bit-position bijection `slots (word (t * listBits w)) ≃ slots (lists w t)`. -/
def listsFlatEquiv (w t : ℕ) :
    slots (word (t * listBits w)) ≃ slots (lists w t) :=
  let e1 : slots (word (t * listBits w)) ≃ Fin (t * listBits w) := (wordSlotEquiv _).symm
  let e2 : Fin (t * listBits w) ≃ Fin t × Fin (listBits w) := (flatProdEquiv t (listBits w)).symm
  let e3 : Fin (listBits w) ≃ Fin (2 ^ w) × Fin (2 * w) :=
    (finCongr (show listBits w = 2 ^ w * (2 * w) by unfold listBits; rw [Nat.mul_comm])).trans
      (flatProdEquiv (2 ^ w) (2 * w)).symm
  let e4 : Fin (2 ^ w) × Fin (2 * w) ≃ slots (tree w (word (2 * w))) :=
    ((Equiv.refl (Fin (2 ^ w))).prodCongr (wordSlotEquiv (2 * w))).trans
      (treeSlotEquiv (word (2 * w)) w)
  e1.trans (e2.trans (((Equiv.refl (Fin t)).prodCongr (e3.trans e4)).trans (listsSlotEquiv w t)))

private def treeLeaf {a : Wire} : (w : ℕ) → Val (tree w a) → Fin (2 ^ w) → Val a
  | 0, y, _ => y
  | w + 1, y, j =>
      Sum.elim (treeLeaf w y.1) (treeLeaf w y.2) (finTwoPowSucc w j)

private theorem flatten_eq_ofFn {a : Wire} :
    ∀ (w : ℕ) (y : Val (tree w a)), flatten w y = List.ofFn (treeLeaf w y)
  | 0, y => by
      simp [flatten, treeLeaf, List.ofFn_succ]
  | w + 1, y => by
      rw [flatten, flatten_eq_ofFn w y.1, flatten_eq_ofFn w y.2]
      apply List.ext_getElem
      · simp [pow_succ, mul_two]
      · intro i h1 h2
        rw [List.getElem_ofFn]
        have hi : i < 2 ^ w + 2 ^ w := by
          rw [List.length_ofFn, pow_succ, mul_two] at h2
          exact h2
        by_cases hlt : i < 2 ^ w
        · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
          simp only [treeLeaf, finTwoPowSucc, Equiv.trans_apply, finCongr_apply]
          have hsymm : finSumFinEquiv.symm (⟨i, hi⟩ : Fin (2 ^ w + 2 ^ w)) =
              Sum.inl ⟨i, hlt⟩ := by
            apply finSumFinEquiv.injective
            simp [finSumFinEquiv_apply_left]
          change _ = Sum.elim (treeLeaf w y.1) (treeLeaf w y.2) (finSumFinEquiv.symm ⟨i, hi⟩)
          rw [hsymm]
          rfl
        · have hge : 2 ^ w ≤ i := Nat.le_of_not_lt hlt
          rw [List.getElem_append_right (by simp [hge])]
          simp only [List.length_ofFn, List.getElem_ofFn]
          simp only [treeLeaf, finTwoPowSucc, Equiv.trans_apply, finCongr_apply]
          have hsub : i - 2 ^ w < 2 ^ w := by omega
          have hsymm : finSumFinEquiv.symm (⟨i, hi⟩ : Fin (2 ^ w + 2 ^ w)) =
              Sum.inr ⟨i - 2 ^ w, hsub⟩ := by
            apply finSumFinEquiv.injective
            ext
            simp [finSumFinEquiv_apply_right]
            omega
          change _ = Sum.elim (treeLeaf w y.1) (treeLeaf w y.2) (finSumFinEquiv.symm ⟨i, hi⟩)
          rw [hsymm]
          rfl

private theorem bits_treeSlotEquiv {a : Wire} :
    ∀ (w : ℕ) (y : Val (tree w a)) (j : Fin (2 ^ w)) (s : slots a),
      bits (tree w a) y (treeSlotEquiv a w (j, s)) = bits a (treeLeaf w y j) s
  | 0, y, j, s => rfl
  | w + 1, y, j, s => by
      simp only [treeSlotEquiv, treeLeaf, Equiv.trans_apply, Equiv.prodCongr_apply,
        Equiv.refl_apply, Prod.map]
      cases h : finTwoPowSucc w j with
      | inl j₁ =>
        change bits (tree w a) y.1 (treeSlotEquiv a w (j₁, s)) = _
        exact bits_treeSlotEquiv w y.1 j₁ s
      | inr j₂ =>
        change bits (tree w a) y.2 (treeSlotEquiv a w (j₂, s)) = _
        exact bits_treeSlotEquiv w y.2 j₂ s

private def listEntry (w : ℕ) : (t : ℕ) → Val (lists w t) → Fin t → Val (tree w (word (2 * w)))
  | 0, _, m => Fin.elim0 m
  | t + 1, x, m => Fin.cases x.1 (listEntry w t x.2) m

private theorem bits_listsSlotEquiv (w : ℕ) :
    ∀ (t : ℕ) (x : Val (lists w t)) (m : Fin t) (s : slots (tree w (word (2 * w)))),
      bits (lists w t) x (listsSlotEquiv w t (m, s)) =
        bits (tree w (word (2 * w))) (listEntry w t x m) s
  | 0, _, m, _ => Fin.elim0 m
  | t + 1, x, m, s => by
      refine Fin.cases ?_ ?_ m
      · rfl
      · intro m'
        change bits (lists w t) x.2 (listsSlotEquiv w t (m', s)) = _
        exact bits_listsSlotEquiv w t x.2 m' s

private theorem distinctPower_eq_ite (F : Type) [Field F] (w : ℕ) :
    ∀ (t : ℕ) (x : Val (lists w t)),
      distinctPower F w t x =
        if ∀ m : Fin t, (flatten w (listEntry w t x m)).Nodup then 1 else 0
  | 0, _ => by
      simp [distinctPower]
  | t + 1, x => by
      rw [distinctPower, distinctPower_eq_ite F w t x.2]
      by_cases h1 : (flatten w x.1).Nodup
      · by_cases h2 : ∀ m : Fin t, (flatten w (listEntry w t x.2 m)).Nodup
        · have hall : ∀ m : Fin (t + 1), (flatten w (listEntry w (t + 1) x m)).Nodup :=
            Fin.cases h1 h2
          simp [h1, h2, hall]
        · have hnot : ¬ ∀ m : Fin (t + 1), (flatten w (listEntry w (t + 1) x m)).Nodup :=
            fun hall => h2 (fun m => hall m.succ)
          simp [h1, h2, hnot]
      · have hnot : ¬ ∀ m : Fin (t + 1), (flatten w (listEntry w (t + 1) x m)).Nodup :=
          fun hall => h1 (hall 0)
        simp [h1, hnot]

private theorem record_reindex_listsFlatEquiv (w t : ℕ) (x : Val (lists w t))
    (m : Fin t) (j : Fin (2 ^ w)) (k : Fin (2 * w)) :
    record w (batchSlice w t (wordToFin (t * listBits w) (reindex (listsFlatEquiv w t) x)) m) j k =
      bits (word (2 * w)) (treeLeaf w (listEntry w t x m) j) (wordSlotEquiv (2 * w) k) := by
  unfold record batchSlice wordToFin
  rw [bits_reindex]
  have hjk_lt : j.val * (2 * w) + k.val < listBits w := by
    have hc : 2 ^ w * (2 * w) = listBits w := by unfold listBits; rw [Nat.mul_comm]
    exact hc ▸ (flatProdEquiv (2 ^ w) (2 * w) (j, k)).isLt
  have hmjk_lt : m.val * listBits w + (j.val * (2 * w) + k.val) < t * listBits w :=
    (flatProdEquiv t (listBits w) (m, ⟨j.val * (2 * w) + k.val, hjk_lt⟩)).isLt
  have hslot :
      listsFlatEquiv w t
        (wordSlotEquiv (t * listBits w)
          ⟨m.val * listBits w + (j.val * (2 * w) + k.val), hmjk_lt⟩) =
      listsSlotEquiv w t (m, treeSlotEquiv (word (2 * w)) w (j, wordSlotEquiv (2 * w) k)) := by
    unfold listsFlatEquiv
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    have hm : (flatProdEquiv t (listBits w)).symm
        ⟨m.val * listBits w + (j.val * (2 * w) + k.val), hmjk_lt⟩ =
        (m, ⟨j.val * (2 * w) + k.val, hjk_lt⟩) := by
      apply (flatProdEquiv t (listBits w)).injective
      rw [Equiv.apply_symm_apply]
      rfl
    rw [hm]
    simp only [Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map]
    congr 1
    refine Prod.ext rfl ?_
    have hjk : (flatProdEquiv (2 ^ w) (2 * w)).symm
        (finCongr (show listBits w = 2 ^ w * (2 * w) by unfold listBits; rw [Nat.mul_comm])
          ⟨j.val * (2 * w) + k.val, hjk_lt⟩) = (j, k) := by
      apply (flatProdEquiv (2 ^ w) (2 * w)).injective
      rw [Equiv.apply_symm_apply]
      rfl
    change treeSlotEquiv (word (2 * w)) w
      (((Equiv.refl (Fin (2 ^ w))).prodCongr (wordSlotEquiv (2 * w)))
        ((flatProdEquiv (2 ^ w) (2 * w)).symm
          (finCongr _ ⟨j.val * (2 * w) + k.val, hjk_lt⟩))) = _
    rw [hjk]
    rfl
  rw [hslot, bits_listsSlotEquiv, bits_treeSlotEquiv]

private theorem distinctPower_eq_batchAnd (F : Type) [Field F] (w t : ℕ) (x : Val (lists w t)) :
    distinctPower F w t x =
      if batchElementDistinctnessAnd w t
          (wordToFin (t * listBits w) (reindex (listsFlatEquiv w t) x)) = true
      then 1 else 0 := by
  rw [distinctPower_eq_ite]
  congr 1
  unfold batchElementDistinctnessAnd batchElementDistinctness elementDistinctness
  simp only [decide_eq_true_eq]
  apply propext
  constructor
  · intro h m j₁ j₂ heq
    have hnodup := h m
    rw [flatten_eq_ofFn, List.nodup_ofFn] at hnodup
    apply hnodup
    apply (bits (word (2 * w))).injective
    funext s
    let k := (wordSlotEquiv (2 * w)).symm s
    have hk := congrFun heq k
    rw [record_reindex_listsFlatEquiv, record_reindex_listsFlatEquiv] at hk
    simpa [k] using hk
  · intro h m
    rw [flatten_eq_ofFn, List.nodup_ofFn]
    intro j₁ j₂ heq
    apply h m
    funext k
    rw [record_reindex_listsFlatEquiv, record_reindex_listsFlatEquiv, heq]

/-- **Bridge Theorem (`B2Circuit` → `OAI.LinearAlgebra.MatrixExponent.Realizes`).**
Any single-output full-`B_2` circuit `C : B2Circuit (t * listBits w) 1` computing
`batchElementDistinctnessAnd w t` yields `Realizes F w t (4 * C.size + 3 * t * listBits w + 6)`
over every field `F`. -/
theorem realizes_of_b2Circuit_batchAnd (F : Type) [Field F] (w t : ℕ)
    (C : B2Circuit (t * listBits w) 1)
    (hC : ∀ x, C.eval x 0 = batchElementDistinctnessAnd w t x) :
    Realizes F w t (4 * C.size + 3 * t * listBits w + 6) := by
  have hnet := (net_of_b2Circuit F C).pre (rewire_reindex (listsFlatEquiv w t))
  refine ⟨4 * C.size + 2 * (t * listBits w) + 6, ?_, ?_⟩
  · have hfn : (fun (x : Val (lists w t)) (_ : Val .unit) =>
        if C.eval (wordToFin (t * listBits w) (reindex (listsFlatEquiv w t) x)) 0 = true
        then (1 : F) else 0) =
      (fun x _ => distinctPower F w t x) := by
      funext x _
      rw [hC, distinctPower_eq_batchAnd]
    rwa [hfn] at hnet
  · change 4 * C.size + 3 * t * listBits w + 6 =
      4 * C.size + 2 * (t * listBits w) + 6 + t * listBits w
    ring

end B2SuperlinearDistinctness
