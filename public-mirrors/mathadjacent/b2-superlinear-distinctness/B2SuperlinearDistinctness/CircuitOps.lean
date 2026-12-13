import B2SuperlinearDistinctness.Defs

/-!
# Basic Operations on Full-`B_2` Circuits (`B2SuperlinearDistinctness.CircuitOps`)

Provides wire widening/shifting, gate extraction (`B2Program.getGate`), program concatenation
(`B2Program.append`), prefix input restriction/lifting (`B2Circuit.restrictPrefix`, `B2Circuit.liftPrefix`),
and multi-output conjunction (`B2Circuit.conjOutputs`).
-/

namespace B2SuperlinearDistinctness

/-! ## Wire Widening, Shifting, and Gate Extraction -/

/-- Widen a wire from prefix length `g` to `g'` (`g ≤ g'`). -/
def B2Wire.castLE {n g g' : ℕ} (h : g ≤ g') : B2Wire n g → B2Wire n g'
  | .input i => .input i
  | .const b => .const b
  | .gate u => .gate (u.castLE h)

/-- Shift gate wire indices upward by `offset : ℕ`. -/
def B2Wire.shiftGate {n g : ℕ} (offset : ℕ) : B2Wire n g → B2Wire n (offset + g)
  | .input i => .input i
  | .const b => .const b
  | .gate u => .gate (Fin.natAdd offset u)

/-- Map input wires along a function `f : Fin n → B2Wire n' 0`. -/
def B2Wire.mapInput {n n' g : ℕ} (f : Fin n → B2Wire n' 0) : B2Wire n g → B2Wire n' g
  | .input i => (f i).castLE (Nat.zero_le g)
  | .const b => .const b
  | .gate u => .gate u

/-- Predicate asserting a wire refers strictly earlier than gate `u : Fin g`. -/
def B2Wire.ltGate {n g : ℕ} (u : Fin g) : B2Wire n g → Prop
  | .input _ => True
  | .const _ => True
  | .gate v => v.val < u.val

@[simp]
theorem B2Wire.castLE_refl {n g : ℕ} (w : B2Wire n g) : w.castLE (le_refl g) = w := by
  cases w <;> rfl

@[simp]
theorem B2Wire.castLE_castLE {n g₁ g₂ g₃ : ℕ} (h₁ : g₁ ≤ g₂) (h₂ : g₂ ≤ g₃)
    (w : B2Wire n g₁) : (w.castLE h₁).castLE h₂ = w.castLE (le_trans h₁ h₂) := by
  cases w <;> rfl

theorem B2Program.eval_gate_castSucc {n g : ℕ} (prev : B2Program n g) (line : B2Gate n g)
    (x : Fin n → Bool) (u : Fin g) :
    (B2Program.gate prev line).eval x u.castSucc = prev.eval x u := by
  simp [B2Program.eval]

theorem B2Program.eval_gate_last {n g : ℕ} (prev : B2Program n g) (line : B2Gate n g)
    (x : Fin n → Bool) :
    (B2Program.gate prev line).eval x (Fin.last g) =
      line.op (prev.trace x line.left) (prev.trace x line.right) := by
  simp only [B2Program.eval, Fin.lastCases_last]
  rfl

theorem B2Program.trace_gate_castLE {n g : ℕ} (prev : B2Program n g) (line : B2Gate n g)
    (x : Fin n → Bool) (w : B2Wire n g) :
    (B2Program.gate prev line).trace x (w.castLE (Nat.le_succ g)) = prev.trace x w := by
  cases w with
  | input i => rfl
  | const b => rfl
  | gate u => exact eval_gate_castSucc prev line x u

/-- Extract gate `u : Fin g` (operation and both input wires embedded in `B2Wire n g`). -/
def B2Program.getGate {n : ℕ} :
    ∀ {g : ℕ}, B2Program n g → Fin g → B2Op × B2Wire n g × B2Wire n g
  | 0, .empty, u => Fin.elim0 u
  | g + 1, .gate prev line, u =>
      Fin.lastCases
        (line.op, line.left.castLE (Nat.le_succ g), line.right.castLE (Nat.le_succ g))
        (fun v =>
          let t := prev.getGate v
          (t.1, t.2.1.castLE (Nat.le_succ g), t.2.2.castLE (Nat.le_succ g)))
        u

theorem B2Wire.ltGate_castLE_last {n g : ℕ} (w : B2Wire n g) :
    (w.castLE (Nat.le_succ g)).ltGate (Fin.last g) := by
  cases w with
  | input _ => trivial
  | const _ => trivial
  | gate v => exact v.isLt

theorem B2Wire.ltGate_castLE_castSucc {n g : ℕ} {u : Fin g} {w : B2Wire n g}
    (hw : w.ltGate u) : (w.castLE (Nat.le_succ g)).ltGate u.castSucc := by
  cases w with
  | input _ => trivial
  | const _ => trivial
  | gate v => exact hw

/-- Both inputs of gate `u` are strictly earlier wires. -/
theorem B2Program.getGate_lt {n : ℕ} :
    ∀ {g : ℕ} (P : B2Program n g) (u : Fin g),
      (P.getGate u).2.1.ltGate u ∧ (P.getGate u).2.2.ltGate u
  | 0, .empty, u => Fin.elim0 u
  | g + 1, .gate prev line, u => by
      refine Fin.lastCases ?_ ?_ u
      · simp only [B2Program.getGate, Fin.lastCases_last]
        exact ⟨line.left.ltGate_castLE_last, line.right.ltGate_castLE_last⟩
      · intro v
        simp only [B2Program.getGate, Fin.lastCases_castSucc]
        obtain ⟨hl, hr⟩ := prev.getGate_lt v
        exact ⟨B2Wire.ltGate_castLE_castSucc hl, B2Wire.ltGate_castLE_castSucc hr⟩

/-- Evaluating gate `u` agrees with applying `(P.getGate u).1` to its two input wires. -/
theorem B2Program.eval_eq_getGate {n : ℕ} :
    ∀ {g : ℕ} (P : B2Program n g) (x : Fin n → Bool) (u : Fin g),
      P.eval x u = (P.getGate u).1 (P.trace x (P.getGate u).2.1) (P.trace x (P.getGate u).2.2)
  | 0, .empty, _, u => Fin.elim0 u
  | g + 1, .gate prev line, x, u => by
      refine Fin.lastCases ?_ ?_ u
      · simp only [B2Program.getGate, Fin.lastCases_last]
        rw [eval_gate_last, trace_gate_castLE, trace_gate_castLE]
      · intro v
        simp only [B2Program.getGate, Fin.lastCases_castSucc]
        rw [eval_gate_castSucc, trace_gate_castLE, trace_gate_castLE]
        exact prev.eval_eq_getGate x v

/-! ## Program Concatenation -/

/-- Append program `Q` (with gates shifted by `g₁`) after program `P`. -/
def B2Program.append {n g₁ : ℕ} (P : B2Program n g₁) :
    ∀ {g₂ : ℕ}, B2Program n g₂ → B2Program n (g₁ + g₂)
  | 0, .empty => P
  | _, .gate prev line =>
      .gate (P.append prev)
        ⟨line.op, line.left.shiftGate g₁, line.right.shiftGate g₁⟩

theorem B2Program.trace_append_left {n g₁ : ℕ} (P : B2Program n g₁) :
    ∀ {g₂ : ℕ} (Q : B2Program n g₂) (x : Fin n → Bool) (w : B2Wire n g₁),
      (P.append Q).trace x (w.castLE (Nat.le_add_right g₁ g₂)) = P.trace x w
  | 0, .empty, x, w => by simp [B2Program.append]
  | g₂ + 1, .gate prev line, x, w => by
      have hcast : w.castLE (Nat.le_add_right g₁ (g₂ + 1)) =
          (w.castLE (Nat.le_add_right g₁ g₂)).castLE (Nat.le_succ (g₁ + g₂)) := by
        simp
      rw [hcast, B2Program.append, trace_gate_castLE]
      exact P.trace_append_left prev x w

theorem B2Program.trace_append_right {n g₁ : ℕ} (P : B2Program n g₁) :
    ∀ {g₂ : ℕ} (Q : B2Program n g₂) (x : Fin n → Bool) (w : B2Wire n g₂),
      (P.append Q).trace x (w.shiftGate g₁) = Q.trace x w
  | 0, .empty, x, w => by
      cases w with
      | input i => rfl
      | const b => rfl
      | gate u => exact Fin.elim0 u
  | g₂ + 1, .gate prev line, x, w => by
      cases w with
      | input i => rfl
      | const b => rfl
      | gate u =>
        refine Fin.lastCases ?_ ?_ u
        · change (B2Program.gate (P.append prev) _).eval x (Fin.natAdd g₁ (Fin.last g₂)) =
            (B2Program.gate prev line).eval x (Fin.last g₂)
          have hlast : Fin.natAdd g₁ (Fin.last g₂) = Fin.last (g₁ + g₂) := by
            ext; simp [Fin.natAdd, Fin.last]
          rw [hlast, eval_gate_last, eval_gate_last,
            P.trace_append_right prev x line.left, P.trace_append_right prev x line.right]
        · intro v
          change (B2Program.gate (P.append prev) _).eval x (Fin.natAdd g₁ v.castSucc) =
            (B2Program.gate prev line).eval x v.castSucc
          have hcs : Fin.natAdd g₁ v.castSucc = (Fin.natAdd g₁ v).castSucc := by
            ext; simp [Fin.natAdd]
          rw [hcs, eval_gate_castSucc, eval_gate_castSucc]
          exact P.trace_append_right prev x (.gate v)

/-! ## Input Remapping (Restriction and Lifting) -/

/-- Substitute every primary input `i : Fin n` by a wire `f i : B2Wire n' 0`. -/
def B2Program.mapInput {n n' : ℕ} (f : Fin n → B2Wire n' 0) :
    ∀ {g : ℕ}, B2Program n g → B2Program n' g
  | 0, .empty => .empty
  | _, .gate prev line =>
      .gate (prev.mapInput f) ⟨line.op, line.left.mapInput f, line.right.mapInput f⟩

private def evalZeroWire {n' : ℕ} (x' : Fin n' → Bool) : B2Wire n' 0 → Bool
  | .input i => x' i
  | .const b => b
  | .gate u => Fin.elim0 u

private theorem trace_castLE_zero {n' g : ℕ} (P : B2Program n' g) (x' : Fin n' → Bool)
    (w : B2Wire n' 0) : P.trace x' (w.castLE (Nat.zero_le g)) = evalZeroWire x' w := by
  cases w with
  | input i => rfl
  | const b => rfl
  | gate u => exact Fin.elim0 u

theorem B2Program.trace_mapInput {n n' : ℕ} (f : Fin n → B2Wire n' 0) :
    ∀ {g : ℕ} (P : B2Program n g) (x' : Fin n' → Bool) (w : B2Wire n g),
      (P.mapInput f).trace x' (w.mapInput f) = P.trace (fun i => evalZeroWire x' (f i)) w
  | 0, .empty, x', w => by
      cases w with
      | input i => exact trace_castLE_zero .empty x' (f i)
      | const b => rfl
      | gate u => exact Fin.elim0 u
  | g + 1, .gate prev line, x', w => by
      cases w with
      | input i => exact trace_castLE_zero _ x' (f i)
      | const b => rfl
      | gate u =>
        refine Fin.lastCases ?_ ?_ u
        · change (B2Program.gate (prev.mapInput f) _).eval x' (Fin.last g) =
            (B2Program.gate prev line).eval (fun i => evalZeroWire x' (f i)) (Fin.last g)
          rw [eval_gate_last, eval_gate_last,
            prev.trace_mapInput f x' line.left, prev.trace_mapInput f x' line.right]
        · intro v
          change (B2Program.gate (prev.mapInput f) _).eval x' v.castSucc =
            (B2Program.gate prev line).eval (fun i => evalZeroWire x' (f i)) v.castSucc
          rw [eval_gate_castSucc, eval_gate_castSucc]
          exact prev.trace_mapInput f x' (.gate v)

/-- Restrict a `B2Circuit n m` to its first `k ≤ n` inputs, fixing inputs `i ≥ k` to `false`. -/
def B2Circuit.restrictPrefix {n k m : ℕ} (_hk : k ≤ n) (C : B2Circuit n m) : B2Circuit k m :=
  let f : Fin n → B2Wire k 0 := fun i =>
    if h : i.val < k then .input ⟨i.val, h⟩ else .const false
  { size := C.size
    program := C.program.mapInput f
    outputs := fun j => (C.outputs j).mapInput f }

theorem B2Circuit.eval_restrictPrefix {n k m : ℕ} (hk : k ≤ n) (C : B2Circuit n m)
    (x : Fin k → Bool) (j : Fin m) :
    (C.restrictPrefix hk).eval x j =
      C.eval (fun i => if h : i.val < k then x ⟨i.val, h⟩ else false) j := by
  unfold B2Circuit.restrictPrefix B2Circuit.eval
  dsimp only
  rw [B2Program.trace_mapInput]
  congr 1
  funext i
  split_ifs with h <;> rfl

/-- Lift a `B2Circuit k m` to `n ≥ k` inputs, ignoring inputs `i ≥ k`. -/
def B2Circuit.liftPrefix {n k m : ℕ} (hk : k ≤ n) (C : B2Circuit k m) : B2Circuit n m :=
  let f : Fin k → B2Wire n 0 := fun i => .input ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
  { size := C.size
    program := C.program.mapInput f
    outputs := fun j => (C.outputs j).mapInput f }

theorem B2Circuit.eval_liftPrefix {n k m : ℕ} (hk : k ≤ n) (C : B2Circuit k m)
    (x : Fin n → Bool) (j : Fin m) :
    (C.liftPrefix hk).eval x j =
      C.eval (fun i => x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) j := by
  unfold B2Circuit.liftPrefix B2Circuit.eval
  dsimp only
  rw [B2Program.trace_mapInput]
  rfl

/-! ## Conjunction of All Outputs of a Multi-Output Circuit -/

/-- Append `k` AND gates computing the conjunction of the first `k` outputs of `P`. -/
private def conjWiresAux {n g : ℕ} (P : B2Program n g) :
    ∀ (k : ℕ), (Fin k → B2Wire n g) → B2Program n (g + k) × B2Wire n (g + k)
  | 0, _ => (P, .const true)
  | k + 1, ws =>
      let r := conjWiresAux P k (fun j => ws j.castSucc)
      (.gate r.1 ⟨(· && ·), r.2, (ws (Fin.last k)).castLE (Nat.le_add_right g k)⟩,
        .gate (Fin.last (g + k)))

/-- Exact semantics of `conjWiresAux`. -/
private theorem conjWiresAux_spec {n g : ℕ} (P : B2Program n g) :
    ∀ (k : ℕ) (ws : Fin k → B2Wire n g),
      (∀ x (w : B2Wire n g), (conjWiresAux P k ws).1.trace x (w.castLE (Nat.le_add_right g k)) = P.trace x w) ∧
      (∀ x, (conjWiresAux P k ws).1.trace x (conjWiresAux P k ws).2 =
        decide (∀ j : Fin k, P.trace x (ws j) = true))
  | 0, ws => by
      refine ⟨?_, ?_⟩
      · intro x w; simp [conjWiresAux]
      · intro x; simp [conjWiresAux, B2Program.trace]
  | k + 1, ws => by
      obtain ⟨hpres, heval⟩ := conjWiresAux_spec P k (fun j => ws j.castSucc)
      refine ⟨?_, ?_⟩
      · intro x w
        dsimp only [conjWiresAux]
        have hcast : w.castLE (Nat.le_add_right g (k + 1)) =
            (w.castLE (Nat.le_add_right g k)).castLE (Nat.le_succ (g + k)) := by simp
        rw [hcast, B2Program.trace_gate_castLE, hpres]
      · intro x
        dsimp only [conjWiresAux]
        change (B2Program.gate _ _).eval x (Fin.last (g + k)) = _
        rw [B2Program.eval_gate_last, heval x, hpres x (ws (Fin.last k))]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq, Fin.forall_fin_succ', and_comm]

/-- Collapse a `t`-output `B2Circuit n t` into a single-output `B2Circuit n 1` computing the
conjunction of all `t` outputs, adding exactly `t` AND gates. -/
def B2Circuit.conjOutputs {n t : ℕ} (C : B2Circuit n t) : B2Circuit n 1 :=
  let r := conjWiresAux C.program t C.outputs
  { size := C.size + t
    program := r.1
    outputs := fun _ => r.2 }

theorem B2Circuit.conjOutputs_size {n t : ℕ} (C : B2Circuit n t) :
    C.conjOutputs.size = C.size + t := rfl

theorem B2Circuit.eval_conjOutputs {n t : ℕ} (C : B2Circuit n t) (x : Fin n → Bool) :
    C.conjOutputs.eval x 0 = decide (∀ j : Fin t, C.eval x j = true) :=
  (conjWiresAux_spec C.program t C.outputs).2 x

end B2SuperlinearDistinctness
