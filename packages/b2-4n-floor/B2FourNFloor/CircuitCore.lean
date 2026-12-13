module

public import B2FourNFloor.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Core `B_2` Gate Classification, Acyclic Suffixes, and Constant-Wire Collision Lemma (`B2FourNFloor.CircuitCore`)
-/

@[expose] public section

set_option maxRecDepth 32768

namespace B2FourNFloor

open scoped BigOperators

/-- Returns `true` iff `op` genuinely depends on BOTH Boolean arguments (10 essential `B_2` ops). -/
def isEssentialB2Op (op : B2Op) : Bool :=
  (!(op false false == op false true && op true false == op true true)) &&
  (!(op false false == op true false && op false true == op true true))

/-- Returns `true` iff `op` is an essential affine linear binary operation (`XOR` or `XNOR`, excluding constants and projections). -/
def isLinearB2Op (op : B2Op) : Bool :=
  (op false false == op true true) &&
  (op false true == op true false) &&
  (op false false != op false true)

/-- Returns `true` iff `op` is a quadratic (`AND`-type) binary operation (8 non-linear ops). -/
def isAndTypeB2Op (op : B2Op) : Bool :=
  isEssentialB2Op op && !isLinearB2Op op

/-- Pre-compose a `B2Op` with input polarity flips `(neg₁, neg₂)`. -/
def B2Op.flipInputs (op : B2Op) (neg₁ neg₂ : Bool) : B2Op :=
  fun a b => op (xor neg₁ a) (xor neg₂ b)

theorem isEssentialB2Op_of_isLinear {op : B2Op} (h : isLinearB2Op op = true) :
    isEssentialB2Op op = true := by
  unfold isLinearB2Op at h; unfold isEssentialB2Op
  cases h00 : op false false <;> cases h01 : op false true <;>
    cases h10 : op true false <;> cases h11 : op true true <;> simp_all

theorem isEssentialB2Op_of_isAndType {op : B2Op} (h : isAndTypeB2Op op = true) :
    isEssentialB2Op op = true :=
  (Bool.and_eq_true _ _).mp h |>.1

theorem isEssentialB2Op_iff_linear_or_andType (op : B2Op) :
    isEssentialB2Op op = true ↔ isLinearB2Op op = true ∨ isAndTypeB2Op op = true := by
  unfold isAndTypeB2Op
  cases hlin : isLinearB2Op op
  · simp
  · simp [isEssentialB2Op_of_isLinear hlin]

theorem isLinearB2Op_flipInputs (op : B2Op) (neg₁ neg₂ : Bool) :
    isLinearB2Op (op.flipInputs neg₁ neg₂) = isLinearB2Op op := by
  unfold isLinearB2Op B2Op.flipInputs
  cases neg₁ <;> cases neg₂ <;>
    cases h00 : op false false <;> cases h01 : op false true <;>
    cases h10 : op true false <;> cases h11 : op true true <;> simp_all

theorem isEssentialB2Op_flipInputs (op : B2Op) (neg₁ neg₂ : Bool) :
    isEssentialB2Op (op.flipInputs neg₁ neg₂) = isEssentialB2Op op := by
  unfold isEssentialB2Op B2Op.flipInputs
  cases neg₁ <;> cases neg₂ <;>
    cases h00 : op false false <;> cases h01 : op false true <;>
    cases h10 : op true false <;> cases h11 : op true true <;> simp_all

theorem isAndTypeB2Op_flipInputs (op : B2Op) (neg₁ neg₂ : Bool) :
    isAndTypeB2Op (op.flipInputs neg₁ neg₂) = isAndTypeB2Op op := by
  unfold isAndTypeB2Op
  rw [isEssentialB2Op_flipInputs, isLinearB2Op_flipInputs]

theorem linear_eq_xor_const {op : B2Op} (h : isLinearB2Op op = true) :
    ∃ c : Bool, ∀ a b : Bool, op a b = xor c (xor a b) := by
  unfold isLinearB2Op at h
  refine ⟨op false false, fun a b => ?_⟩
  cases h00 : op false false <;> cases h01 : op false true <;>
    cases h10 : op true false <;> cases h11 : op true true <;>
    cases a <;> cases b <;> simp_all

theorem andType_eq_and_affine {op : B2Op} (h : isAndTypeB2Op op = true) :
    ∃ c a₀ b₀ : Bool, ∀ a b : Bool, op a b = xor c ((xor a₀ a) && (xor b₀ b)) := by
  unfold isAndTypeB2Op isEssentialB2Op isLinearB2Op at h
  cases h00 : op false false <;> cases h01 : op false true <;>
    cases h10 : op true false <;> cases h11 : op true true <;> simp_all


/-! ### Straight-Line Acyclic `B2Program` and `B2Circuit` Helpers -/

/-- Embed a wire from `g` gates into `g + 1` gates. -/
def B2Wire.castSucc {n g : ℕ} : B2Wire n g → B2Wire n (g + 1)
  | .input i => .input i
  | .gate u => .gate u.castSucc

/-- Map the input wires of a `B2Gate`. -/
def B2Gate.mapWires {n g n' g' : ℕ} (f : B2Wire n g → B2Wire n' g') (line : B2Gate n g) :
    B2Gate n' g' :=
  ⟨line.op, f line.left, f line.right⟩

/-- Gate depth in a `B2Program` (`0` for inputs, `+1` per gate). -/
def B2Program.depths {n : ℕ} : ∀ {g : ℕ}, B2Program n g → Fin g → ℕ
  | 0, .empty => Fin.elim0
  | _ + 1, .gate prev line =>
      let prevD := prev.depths
      let wd : B2Wire n _ → ℕ := fun w => match w with | .input _ => 0 | .gate u => prevD u
      Fin.lastCases (max (wd line.left) (wd line.right) + 1) prevD

/-- Wire depth in a `B2Program`. -/
def B2Program.wireDepths {n g : ℕ} (P : B2Program n g) : B2Wire n g → ℕ
  | .input _ => 0
  | .gate u => P.depths u

/-- Output wire depths of a `B2Circuit`. -/
def B2Circuit.outputDepths {n m : ℕ} (C : B2Circuit n m) : Fin m → ℕ :=
  fun j => C.program.wireDepths (C.outputs j)

/-- Circuit depth: maximum output wire depth. -/
def B2Circuit.depth {n m : ℕ} (C : B2Circuit n m) : ℕ :=
  Finset.univ.sup C.outputDepths

@[simp] theorem B2Program.eval_gate_last {n g : ℕ} (P : B2Program n g) (line : B2Gate n g)
    (x : Fin n → Bool) :
    (P.gate line).eval x (Fin.last g) =
      line.op (P.trace x line.left) (P.trace x line.right) := by
  rcases line with ⟨op, l, r⟩
  cases l <;> cases r <;> simp [B2Program.eval, B2Program.trace]

@[simp] theorem B2Program.eval_gate_castSucc {n g : ℕ} (P : B2Program n g) (line : B2Gate n g)
    (x : Fin n → Bool) (u : Fin g) :
    (P.gate line).eval x u.castSucc = P.eval x u := by
  simp [B2Program.eval]

@[simp] theorem B2Program.trace_input {n g : ℕ} (P : B2Program n g) (x : Fin n → Bool) (i : Fin n) :
    P.trace x (.input i) = x i := rfl

@[simp] theorem B2Program.trace_gate {n g : ℕ} (P : B2Program n g) (x : Fin n → Bool) (u : Fin g) :
    P.trace x (.gate u) = P.eval x u := rfl

/-! ### `Bool ↔ ZMod 2` Conversion Lemmas -/

@[simp] theorem z2ToBool_boolToZ2 (b : Bool) : z2ToBool (boolToZ2 b) = b := by
  cases b <;> decide

@[simp] theorem boolToZ2_z2ToBool (z : ZMod 2) : boolToZ2 (z2ToBool z) = z := by
  fin_cases z <;> rfl

theorem boolToZ2_xor (a b : Bool) : boolToZ2 (xor a b) = boolToZ2 a + boolToZ2 b := by
  cases a <;> cases b <;> decide

theorem z2ToBool_add (a b : ZMod 2) : z2ToBool (a + b) = xor (z2ToBool a) (z2ToBool b) := by
  fin_cases a <;> fin_cases b <;> decide

theorem boolToZ2_and (a b : Bool) : boolToZ2 (a && b) = boolToZ2 a * boolToZ2 b := by
  cases a <;> cases b <;> decide

theorem z2ToBool_mul (a b : ZMod 2) : z2ToBool (a * b) = (z2ToBool a && z2ToBool b) := by
  fin_cases a <;> fin_cases b <;> decide

theorem z2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

theorem z2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> rfl

theorem z2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem z2_mul_self (a : ZMod 2) : a * a = a := by
  fin_cases a <;> rfl

theorem z2_mul_add_one (a : ZMod 2) : a * (a + 1) = 0 := by
  fin_cases a <;> rfl

theorem z2_sum_symmDiff {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ZMod 2) :
    (∑ a ∈ symmDiff s t, f a) = (∑ a ∈ s, f a) + (∑ a ∈ t, f a) := by
  have hsd : symmDiff s t = (s \ t) ∪ (t \ s) := Finset.symmDiff_def s t
  have hdisj1 : Disjoint (s \ t) (t \ s) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hdisj2 : Disjoint (s \ t) (s ∩ t) := Finset.disjoint_sdiff_inter s t
  have hdisj3 : Disjoint (t \ s) (s ∩ t) := by
    rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter t s
  have hs_sum : (∑ a ∈ s, f a) = (∑ a ∈ s \ t, f a) + (∑ a ∈ s ∩ t, f a) := by
    rw [← Finset.sum_union hdisj2, Finset.sdiff_union_inter]
  have ht_sum : (∑ a ∈ t, f a) = (∑ a ∈ t \ s, f a) + (∑ a ∈ s ∩ t, f a) := by
    rw [← Finset.sum_union hdisj3, Finset.inter_comm, Finset.sdiff_union_inter]
  rw [hsd, Finset.sum_union hdisj1, hs_sum, ht_sum]
  have htwice : (∑ a ∈ s ∩ t, f a) + (∑ a ∈ s ∩ t, f a) = 0 := z2_add_self _
  calc (∑ a ∈ s \ t, f a) + (∑ a ∈ t \ s, f a)
      = (∑ a ∈ s \ t, f a) + (∑ a ∈ t \ s, f a) + ((∑ a ∈ s ∩ t, f a) + (∑ a ∈ s ∩ t, f a)) := by
          rw [htwice, add_zero]
    _ = ((∑ a ∈ s \ t, f a) + (∑ a ∈ s ∩ t, f a)) + ((∑ a ∈ t \ s, f a) + (∑ a ∈ s ∩ t, f a)) := by
          abel

def z2VecToBool {n : ℕ} (v : Fin n → ZMod 2) : Fin n → Bool := fun i => z2ToBool (v i)

@[simp] theorem boolVecToZ2_z2VecToBool {n : ℕ} (v : Fin n → ZMod 2) :
    boolVecToZ2 (z2VecToBool v) = v := by
  funext i; exact boolToZ2_z2ToBool (v i)

@[simp] theorem z2VecToBool_boolVecToZ2 {n : ℕ} (x : Fin n → Bool) :
    z2VecToBool (boolVecToZ2 x) = x := by
  funext i; exact z2ToBool_boolToZ2 (x i)

theorem inAff_z2VecToBool_add {n : ℕ} (x₀ : Fin n → ZMod 2)
    (W : Submodule (ZMod 2) (Fin n → ZMod 2)) {w : Fin n → ZMod 2} (hw : w ∈ W) :
    inAff x₀ W (z2VecToBool (x₀ + w)) := by
  unfold inAff
  rw [boolVecToZ2_z2VecToBool, add_sub_cancel_left]
  exact hw

theorem isAffineDisperser_xor_const {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsAffineDisperser f d) (b : Bool) :
    IsAffineDisperser (fun x => xor b (f x)) d := by
  intro x₀ W hW
  obtain ⟨x, y, hx, hy, hne⟩ := hf x₀ W hW
  refine ⟨x, y, hx, hy, fun heq => hne ?_⟩
  cases b <;> cases hfx : f x <;> cases hfy : f y <;> simp_all

/-! ### 1.4 `ℕ`-Indexed Acyclic `B_2` Suffix (`AcycGate`), Simplification, & Constant-Wire Collision Lemma -/

/-- Wire in the acyclic suffix: either a Boolean constant or a wire ID `ℕ`. -/
inductive AWire : Type where
  | const (b : Bool) : AWire
  | wire (id : ℕ) : AWire
deriving DecidableEq

/-- A single `B_2` gate in the acyclic suffix with unique wire ID `id`. -/
structure AcycGate : Type where
  id : ℕ
  op : B2Op
  left : AWire
  right : AWire

/-- Symbolic value assigned to each wire ID during forward `D1` simplification. -/
inductive SymVal : Type where
  | const (b : Bool) : SymVal
  | lit (id : ℕ) (neg : Bool) : SymVal
deriving DecidableEq

def SymVal.isConst : SymVal → Bool
  | .const _ => true
  | .lit _ _ => false

def SymVal.eval (val : ℕ → Bool) : SymVal → Bool
  | .const b => b
  | .lit w neg => xor neg (val w)

def evalAWire (val : ℕ → Bool) : AWire → Bool
  | .const b => b
  | .wire w => val w

def evalAcyc (val : ℕ → Bool) : List AcycGate → ℕ → Bool
  | [], w => val w
  | g :: rest, w =>
      let gv := g.op (evalAWire val g.left) (evalAWire val g.right)
      evalAcyc (Function.update val g.id gv) rest w

/-- Topological validity of an acyclic gate list given initially available wire IDs `avail`. -/
def AcycValid (avail : Finset ℕ) : List AcycGate → Prop
  | [] => True
  | g :: rest =>
      g.id ∉ avail ∧
      (∀ w, g.left = .wire w → w ∈ avail) ∧
      (∀ w, g.right = .wire w → w ∈ avail) ∧
      AcycValid (insert g.id avail) rest

/-- All wire IDs available after evaluating `gs` starting from `avail`. -/
def acycFinalAvail (avail : Finset ℕ) : List AcycGate → Finset ℕ
  | [] => avail
  | g :: rest => acycFinalAvail (insert g.id avail) rest

/-- Wire IDs read directly by a single `AWire`. -/
def awireSet : AWire → Finset ℕ
  | .const _ => ∅
  | .wire w => {w}

/-- All wire IDs read by at least one gate in `gs`. -/
def acycReadSet : List AcycGate → Finset ℕ
  | [] => ∅
  | g :: rest => awireSet g.left ∪ awireSet g.right ∪ acycReadSet rest

/-- Every non-output gate in `gs` is read by at least one strictly later gate in `gs`. -/
def AcycNoDead (outId : Option ℕ) : List AcycGate → Prop
  | [] => True
  | g :: rest => (outId = some g.id ∨ g.id ∈ acycReadSet rest) ∧ AcycNoDead outId rest

theorem mem_acycFinalAvail_of_mem {avail : Finset ℕ} {gs : List AcycGate} {w : ℕ}
    (hw : w ∈ avail) : w ∈ acycFinalAvail avail gs := by
  induction gs generalizing avail with
  | nil => exact hw
  | cons g rest ih => exact ih (Finset.mem_insert_of_mem hw)

theorem acycValid_id_not_mem_readSet {avail : Finset ℕ} {g : AcycGate} {rest : List AcycGate}
    (hv : AcycValid avail (g :: rest)) {w : ℕ} (hw : w ∈ acycReadSet (g :: rest)) :
    w ∈ acycFinalAvail avail (g :: rest) := by
  revert avail g hw hv
  intro avail g hv hw
  have hgen : ∀ (a : Finset ℕ) (l : List AcycGate), AcycValid a l →
      ∀ u ∈ acycReadSet l, u ∈ acycFinalAvail a l := by
    intro a l
    induction l generalizing a with
    | nil => intro _ u hu; simp [acycReadSet] at hu
    | cons hd tl ih =>
        rintro ⟨_, hl, hr, htl⟩ u hu
        simp only [acycReadSet, Finset.mem_union] at hu
        rcases hu with (hul | hur) | hutl
        · cases h : hd.left with
          | const _ => simp [h, awireSet] at hul
          | wire x =>
              simp [h, awireSet] at hul; rw [hul]
              exact mem_acycFinalAvail_of_mem (hl x h)
        · cases h : hd.right with
          | const _ => simp [h, awireSet] at hur
          | wire x =>
              simp [h, awireSet] at hur; rw [hur]
              exact mem_acycFinalAvail_of_mem (hr x h)
        · exact ih (insert hd.id a) htl u hutl
  exact hgen avail (g :: rest) hv w hw

theorem acycValid_not_mem_rest_id {avail : Finset ℕ} {gs : List AcycGate}
    (hv : AcycValid avail gs) {w : ℕ} (hw : w ∈ avail) :
    ∀ g ∈ gs, g.id ≠ w := by
  induction gs generalizing avail with
  | nil => intro g hg; cases hg
  | cons hd tl ih =>
      rcases hv with ⟨hni, _, _, htl⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hmem
      · intro heq; exact hni (heq ▸ hw)
      · exact ih htl (Finset.mem_insert_of_mem hw) g hmem

theorem evalAcyc_unchanged_of_not_mem {val : ℕ → Bool} {gs : List AcycGate} {w : ℕ}
    (h : ∀ g ∈ gs, g.id ≠ w) : evalAcyc val gs w = val w := by
  induction gs generalizing val with
  | nil => rfl
  | cons g rest ih =>
      simp only [evalAcyc]
      rw [ih (fun g' hg' => h g' (List.mem_cons_of_mem g hg'))]
      exact Function.update_of_ne (h g List.mem_cons_self).symm _ _

theorem evalAcyc_congr {val₁ val₂ : ℕ → Bool} {avail : Finset ℕ} {gs : List AcycGate}
    (hv : AcycValid avail gs) (heq : ∀ w ∈ avail, val₁ w = val₂ w) :
    ∀ w ∈ acycFinalAvail avail gs, evalAcyc val₁ gs w = evalAcyc val₂ gs w := by
  induction gs generalizing avail val₁ val₂ with
  | nil => exact heq
  | cons g rest ih =>
      rcases hv with ⟨_, hl, hr, htl⟩
      have hleft : evalAWire val₁ g.left = evalAWire val₂ g.left := by
        cases h : g.left with
        | const _ => rfl
        | wire lx => exact heq lx (hl lx h)
      have hright : evalAWire val₁ g.right = evalAWire val₂ g.right := by
        cases h : g.right with
        | const _ => rfl
        | wire rx => exact heq rx (hr rx h)
      simp only [evalAcyc, acycFinalAvail, hleft, hright]
      apply ih htl
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hmem
      · simp
      · by_cases hwg : w = g.id
        · subst hwg; simp
        · simp [Function.update_of_ne hwg, heq w hmem]

/-- Resolve an `AWire` through `env : ℕ → SymVal`. -/
def resolveAWire (env : ℕ → SymVal) : AWire → SymVal
  | .const b => .const b
  | .wire w => env w

/-- Simplify a unary Boolean function applied to a literal `.lit w neg`. -/
def symUnary (f : Bool → Bool) (w : ℕ) (neg : Bool) : SymVal :=
  let v0 := f (xor neg false)
  let v1 := f (xor neg true)
  if v0 == v1 then .const v0 else .lit w v0

theorem symUnary_eval (val : ℕ → Bool) (f : Bool → Bool) (w : ℕ) (neg : Bool) :
    (symUnary f w neg).eval val = f (xor neg (val w)) := by
  unfold symUnary
  cases hv0 : f (xor neg false) <;> cases hv1 : f (xor neg true) <;>
    cases neg <;> cases hvw : val w <;> simp_all [SymVal.eval]

theorem symUnary_lit_eq {f : Bool → Bool} {w u : ℕ} {neg uneg : Bool}
    (h : symUnary f w neg = .lit u uneg) : u = w := by
  unfold symUnary at h
  dsimp only at h
  split_ifs at h
  · injection h with hu _; exact hu.symm

/-- Result of simplifying a single `AcycGate` under `env`. -/
inductive SimpGateRes : Type where
  | elim (sv : SymVal) : SimpGateRes
  | keep (g' : AcycGate) : SimpGateRes

/-- Simplify one `AcycGate` under `env`, eliminating constant-input, same-wire, and non-essential gates. -/
def simplifyOneGate (env : ℕ → SymVal) (g : AcycGate) : SimpGateRes :=
  match resolveAWire env g.left, resolveAWire env g.right with
  | .const a, .const b => .elim (.const (g.op a b))
  | .const a, .lit w neg => .elim (symUnary (fun b => g.op a b) w neg)
  | .lit w neg, .const b => .elim (symUnary (fun a => g.op a b) w neg)
  | .lit w₁ neg₁, .lit w₂ neg₂ =>
      if w₁ = w₂ then
        .elim (symUnary (fun a => g.op a (xor neg₁ (xor neg₂ a))) w₁ neg₁)
      else
        let op' := g.op.flipInputs neg₁ neg₂
        if !isEssentialB2Op op' then
          if op' false false == op' false true && op' true false == op' true true then
            .elim (symUnary (fun a => op' a false) w₁ false)
          else
            .elim (symUnary (fun b => op' false b) w₂ false)
        else
          .keep ⟨g.id, op', .wire w₁, .wire w₂⟩

theorem simplifyOneGate_elim_eval (val : ℕ → Bool) (env : ℕ → SymVal) (g : AcycGate) (sv : SymVal)
    (h : simplifyOneGate env g = .elim sv) :
    sv.eval val = g.op ((resolveAWire env g.left).eval val) ((resolveAWire env g.right).eval val) := by
  unfold simplifyOneGate at h
  cases hl : resolveAWire env g.left with
  | const a =>
      cases hr : resolveAWire env g.right with
      | const b =>
          simp [hl, hr] at h; subst h; rfl
      | lit w neg =>
          simp [hl, hr] at h; subst h
          simpa [SymVal.eval] using symUnary_eval val (fun b => g.op a b) w neg
  | lit w₁ neg₁ =>
      cases hr : resolveAWire env g.right with
      | const b =>
          simp [hl, hr] at h; subst h
          simpa [SymVal.eval] using symUnary_eval val (fun a => g.op a b) w₁ neg₁
      | lit w₂ neg₂ =>
          simp only [hl, hr] at h
          split_ifs at h with hw hessen hdep
          · subst hw
            injection h with h; subst h
            rw [symUnary_eval]
            simp only [SymVal.eval]
            cases neg₁ <;> cases neg₂ <;> cases val w₁ <;> simp
          · injection h with h; subst h
            rw [symUnary_eval]
            simp only [SymVal.eval, Bool.false_xor]
            have h1 : g.op.flipInputs neg₁ neg₂ false false = g.op.flipInputs neg₁ neg₂ false true ∧
                      g.op.flipInputs neg₁ neg₂ true false = g.op.flipInputs neg₁ neg₂ true true := by
              simpa using hdep
            cases hv1 : val w₁ <;> cases hv2 : val w₂ <;>
              simp [B2Op.flipInputs] at h1 ⊢ <;>
              cases neg₁ <;> cases neg₂ <;> simp_all
          · injection h with h; subst h
            rw [symUnary_eval]
            simp only [SymVal.eval, Bool.false_xor]
            unfold isEssentialB2Op at hessen
            have h2 : g.op.flipInputs neg₁ neg₂ false false = g.op.flipInputs neg₁ neg₂ true false ∧
                      g.op.flipInputs neg₁ neg₂ false true = g.op.flipInputs neg₁ neg₂ true true := by
              cases h00 : g.op.flipInputs neg₁ neg₂ false false <;>
              cases h01 : g.op.flipInputs neg₁ neg₂ false true <;>
              cases h10 : g.op.flipInputs neg₁ neg₂ true false <;>
              cases h11 : g.op.flipInputs neg₁ neg₂ true true <;>
              simp_all
            cases hv1 : val w₁ <;> cases hv2 : val w₂ <;>
              simp [B2Op.flipInputs] at h2 ⊢ <;>
              cases neg₁ <;> cases neg₂ <;> simp_all

theorem simplifyOneGate_keep_spec (env : ℕ → SymVal) (g g' : AcycGate)
    (h : simplifyOneGate env g = .keep g') :
    g'.id = g.id ∧
    (∃ w₁ w₂ neg₁ neg₂,
      resolveAWire env g.left = .lit w₁ neg₁ ∧
      resolveAWire env g.right = .lit w₂ neg₂ ∧
      w₁ ≠ w₂ ∧
      g'.left = .wire w₁ ∧ g'.right = .wire w₂ ∧
      g'.op = g.op.flipInputs neg₁ neg₂ ∧
      isEssentialB2Op g'.op = true) := by
  unfold simplifyOneGate at h
  cases hl : resolveAWire env g.left with
  | const a =>
      cases hr : resolveAWire env g.right <;> simp [hl, hr] at h
  | lit w₁ neg₁ =>
      cases hr : resolveAWire env g.right with
      | const b => simp [hl, hr] at h
      | lit w₂ neg₂ =>
          simp only [hl, hr] at h
          split_ifs at h with hw hessen hdep
          · injection h with h; subst h
            refine ⟨rfl, w₁, w₂, neg₁, neg₂, rfl, rfl, hw, rfl, rfl, rfl, ?_⟩
            cases hE : isEssentialB2Op (g.op.flipInputs neg₁ neg₂) <;> simp_all

/-- Forward simplification pass over `gs : List AcycGate`, returning `(keptGates, finalEnv)`. -/
def simplifyAcyc (env : ℕ → SymVal) : List AcycGate → List AcycGate × (ℕ → SymVal)
  | [] => ([], env)
  | g :: rest =>
      match simplifyOneGate env g with
      | .elim sv => simplifyAcyc (Function.update env g.id sv) rest
      | .keep g' =>
          let res := simplifyAcyc (Function.update env g.id (.lit g.id false)) rest
          (g' :: res.1, res.2)

theorem simplifyAcyc_length_le (env : ℕ → SymVal) (gs : List AcycGate) :
    (simplifyAcyc env gs).1.length ≤ gs.length := by
  induction gs generalizing env with
  | nil => simp [simplifyAcyc]
  | cons g rest ih =>
      simp only [simplifyAcyc]
      cases h : simplifyOneGate env g with
      | elim sv =>
          have := ih (Function.update env g.id sv)
          simp only [List.length_cons]
          omega
      | keep g' =>
          simp only [List.length_cons]
          have := ih (Function.update env g.id (.lit g.id false))
          omega

theorem simplifyAcyc_env_unchanged (env : ℕ → SymVal) (gs : List AcycGate) {w : ℕ}
    (h : ∀ g ∈ gs, g.id ≠ w) : (simplifyAcyc env gs).2 w = env w := by
  induction gs generalizing env with
  | nil => rfl
  | cons g rest ih =>
      simp only [simplifyAcyc]
      have hg : g.id ≠ w := h g List.mem_cons_self
      have hrest : ∀ g' ∈ rest, g'.id ≠ w := fun g' hg' => h g' (List.mem_cons_of_mem g hg')
      cases simplifyOneGate env g with
      | elim sv =>
          rw [ih _ hrest, Function.update_of_ne hg.symm]
      | keep g' =>
          rw [ih _ hrest, Function.update_of_ne hg.symm]

/-- Validity of `env` relative to source wire set `src` and current `avail`:
every wire in `avail` maps either to `.const _` or to `.lit w _` with `w ∈ src`. -/
def EnvMapsTo (avail src : Finset ℕ) (env : ℕ → SymVal) : Prop :=
  ∀ w ∈ avail, ∀ u neg, env w = .lit u neg → u ∈ src

theorem simplifyOneGate_elim_mapsTo {avail src : Finset ℕ} {env : ℕ → SymVal} {g : AcycGate}
    {sv : SymVal}
    (hgl : ∀ w, g.left = .wire w → w ∈ avail)
    (hgr : ∀ w, g.right = .wire w → w ∈ avail)
    (henv : EnvMapsTo avail src env)
    (hstep : simplifyOneGate env g = .elim sv) :
    ∀ u neg, sv = .lit u neg → u ∈ src := by
  intro u neg hwu
  have hres : ∀ aw, (∀ w, aw = .wire w → w ∈ avail) → ∀ x nx, resolveAWire env aw = .lit x nx → x ∈ src := by
    intro aw haw x nx hrx
    cases haw' : aw with
    | const _ => simp [haw', resolveAWire] at hrx
    | wire lx => simp [haw', resolveAWire] at hrx; exact henv lx (haw lx haw') x nx hrx
  unfold simplifyOneGate at hstep
  cases hl : resolveAWire env g.left with
  | const a =>
      cases hr : resolveAWire env g.right with
      | const b => simp [hl, hr] at hstep; subst hstep; simp at hwu
      | lit x nx =>
          simp [hl, hr] at hstep; subst hstep
          rw [symUnary_lit_eq hwu]; exact hres g.right hgr x nx hr
  | lit x₁ nx₁ =>
      cases hr : resolveAWire env g.right with
      | const b =>
          simp [hl, hr] at hstep; subst hstep
          rw [symUnary_lit_eq hwu]; exact hres g.left hgl x₁ nx₁ hl
      | lit x₂ nx₂ =>
          simp only [hl, hr] at hstep
          split_ifs at hstep with hxx hessen hdep
          · injection hstep with hstep; subst hstep
            rw [symUnary_lit_eq hwu]; exact hres g.left hgl x₁ nx₁ hl
          · injection hstep with hstep; subst hstep
            rw [symUnary_lit_eq hwu]; exact hres g.left hgl x₁ nx₁ hl
          · injection hstep with hstep; subst hstep
            rw [symUnary_lit_eq hwu]; exact hres g.right hgr x₂ nx₂ hr

theorem simplifyAcyc_valid_and_env (avail src : Finset ℕ) (env : ℕ → SymVal) (gs : List AcycGate)
    (hv : AcycValid avail gs) (henv : EnvMapsTo avail src env)
    (hdisj : ∀ g ∈ gs, g.id ∉ src) :
    AcycValid src (simplifyAcyc env gs).1 ∧
    EnvMapsTo (acycFinalAvail avail gs) (acycFinalAvail src (simplifyAcyc env gs).1)
      (simplifyAcyc env gs).2 ∧
    (∀ w ∈ acycReadSet (simplifyAcyc env gs).1,
      w ∈ src ∨ ∃ g ∈ gs, g.id = w) := by
  induction gs generalizing avail src env with
  | nil =>
      refine ⟨trivial, henv, fun w hw => by simp [simplifyAcyc, acycReadSet] at hw⟩
  | cons g rest ih =>
      rcases hv with ⟨hg_ni, hgl, hgr, hrest⟩
      have hdisj_rest : ∀ g' ∈ rest, g'.id ∉ src :=
        fun g' hg' => hdisj g' (List.mem_cons_of_mem g hg')
      have hgid_not_src : g.id ∉ src := hdisj g List.mem_cons_self
      have hgid_not_rest : ∀ g' ∈ rest, g'.id ≠ g.id :=
        fun g' hg' => acycValid_not_mem_rest_id hrest (Finset.mem_insert_self g.id avail) g' hg'
      simp only [simplifyAcyc, acycFinalAvail]
      cases hstep : simplifyOneGate env g with
      | elim sv =>
          have hMaps : EnvMapsTo (insert g.id avail) src (Function.update env g.id sv) := by
            intro w hw u neg hwu
            rcases Finset.mem_insert.mp hw with rfl | hmem
            · simp only [Function.update_self] at hwu
              exact simplifyOneGate_elim_mapsTo hgl hgr henv hstep u neg hwu
            · have hne : w ≠ g.id := fun h => hg_ni (h ▸ hmem)
              rw [Function.update_of_ne hne] at hwu
              exact henv w hmem u neg hwu
          obtain ⟨h1, h2, h3⟩ := ih (insert g.id avail) src (Function.update env g.id sv)
            hrest hMaps hdisj_rest
          refine ⟨h1, h2, fun w hw => ?_⟩
          rcases h3 w hw with hs | ⟨g', hg', rfl⟩
          · exact Or.inl hs
          · exact Or.inr ⟨g', List.mem_cons_of_mem g hg', rfl⟩
      | keep g' =>
          obtain ⟨hid, w₁, w₂, neg₁, neg₂, hrl, hrr, _, hgl', hgr', _, _⟩ :=
            simplifyOneGate_keep_spec env g g' hstep
          have hw₁_src : w₁ ∈ src := by
            cases h : g.left with
            | const _ => simp [h, resolveAWire] at hrl
            | wire lx => simp [h, resolveAWire] at hrl; exact henv lx (hgl lx h) w₁ neg₁ hrl
          have hw₂_src : w₂ ∈ src := by
            cases h : g.right with
            | const _ => simp [h, resolveAWire] at hrr
            | wire rx => simp [h, resolveAWire] at hrr; exact henv rx (hgr rx h) w₂ neg₂ hrr
          have hMaps : EnvMapsTo (insert g.id avail) (insert g.id src)
              (Function.update env g.id (.lit g.id false)) := by
            intro w hw u neg hwu
            rcases Finset.mem_insert.mp hw with rfl | hmem
            · simp only [Function.update_self] at hwu
              injection hwu with hu _; subst hu
              exact Finset.mem_insert_self _ _
            · have hne : w ≠ g.id := fun h => hg_ni (h ▸ hmem)
              rw [Function.update_of_ne hne] at hwu
              exact Finset.mem_insert_of_mem (henv w hmem u neg hwu)
          have hdisj_rest' : ∀ g'' ∈ rest, g''.id ∉ insert g.id src := by
            intro g'' hg'' hmem
            rcases Finset.mem_insert.mp hmem with heq | hsrc
            · exact hgid_not_rest g'' hg'' heq
            · exact hdisj_rest g'' hg'' hsrc
          obtain ⟨h1, h2, h3⟩ := ih (insert g.id avail) (insert g.id src)
            (Function.update env g.id (.lit g.id false)) hrest hMaps hdisj_rest'
          refine ⟨?_, ?_, ?_⟩
          · refine ⟨hid.symm ▸ hgid_not_src, ?_, ?_, ?_⟩
            · intro w hw; rw [hgl'] at hw; injection hw with hw; exact hw ▸ hw₁_src
            · intro w hw; rw [hgr'] at hw; injection hw with hw; exact hw ▸ hw₂_src
            · simpa [hid] using h1
          · simpa [acycFinalAvail, hid] using h2
          · intro w hw
            simp only [acycReadSet, hgl', hgr', awireSet, Finset.mem_union,
              Finset.mem_singleton] at hw
            rcases hw with (rfl | rfl) | hrestw
            · exact Or.inl hw₁_src
            · exact Or.inl hw₂_src
            · rcases h3 w hrestw with hmem | ⟨g'', hg'', rfl⟩
              · rcases Finset.mem_insert.mp hmem with rfl | hsrc
                · exact Or.inr ⟨g, List.mem_cons_self, rfl⟩
                · exact Or.inl hsrc
              · exact Or.inr ⟨g'', List.mem_cons_of_mem g hg'', rfl⟩

/-- Semantic soundness of `simplifyAcyc`: evaluating `gs` on `valOrig` matches evaluating
`(simplifyAcyc env gs).1` on `valNew` via the final `env' = (simplifyAcyc env gs).2`! -/
theorem simplifyAcyc_sound (avail src : Finset ℕ) (env : ℕ → SymVal) (gs : List AcycGate)
    (valOrig valNew : ℕ → Bool)
    (hv : AcycValid avail gs) (henv : EnvMapsTo avail src env)
    (hdisj : ∀ g ∈ gs, g.id ∉ src)
    (hagree : ∀ w ∈ avail, valOrig w = (env w).eval valNew) :
    ∀ w ∈ acycFinalAvail avail gs,
      evalAcyc valOrig gs w = ((simplifyAcyc env gs).2 w).eval (evalAcyc valNew (simplifyAcyc env gs).1) := by
  induction gs generalizing avail src env valOrig valNew with
  | nil =>
      intro w hw
      simpa [simplifyAcyc, evalAcyc, acycFinalAvail] using hagree w hw
  | cons g rest ih =>
      rcases hv with ⟨hg_ni, hgl, hgr, hrest⟩
      have hdisj_rest : ∀ g' ∈ rest, g'.id ∉ src :=
        fun g' hg' => hdisj g' (List.mem_cons_of_mem g hg')
      have hgid_not_src : g.id ∉ src := hdisj g List.mem_cons_self
      have hgid_not_rest : ∀ g' ∈ rest, g'.id ≠ g.id :=
        fun g' hg' => acycValid_not_mem_rest_id hrest (Finset.mem_insert_self g.id avail) g' hg'
      have hl_eq : evalAWire valOrig g.left = (resolveAWire env g.left).eval valNew := by
        cases h : g.left with
        | const _ => rfl
        | wire lx => exact hagree lx (hgl lx h)
      have hr_eq : evalAWire valOrig g.right = (resolveAWire env g.right).eval valNew := by
        cases h : g.right with
        | const _ => rfl
        | wire rx => exact hagree rx (hgr rx h)
      simp only [simplifyAcyc, evalAcyc, acycFinalAvail]
      cases hstep : simplifyOneGate env g with
      | elim sv =>
          have hMaps : EnvMapsTo (insert g.id avail) src (Function.update env g.id sv) := by
            intro w hw u neg hwu
            rcases Finset.mem_insert.mp hw with rfl | hmem
            · simp only [Function.update_self] at hwu
              exact simplifyOneGate_elim_mapsTo hgl hgr henv hstep u neg hwu
            · have hne : w ≠ g.id := fun h => hg_ni (h ▸ hmem)
              rw [Function.update_of_ne hne] at hwu
              exact henv w hmem u neg hwu
          have hagree' : ∀ w ∈ insert g.id avail,
              Function.update valOrig g.id (g.op (evalAWire valOrig g.left) (evalAWire valOrig g.right)) w =
              (Function.update env g.id sv w).eval valNew := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hmem
            · simp only [Function.update_self, hl_eq, hr_eq]
              exact (simplifyOneGate_elim_eval valNew env g sv hstep).symm
            · have hne : w ≠ g.id := fun h => hg_ni (h ▸ hmem)
              simp only [Function.update_of_ne hne]
              exact hagree w hmem
          exact ih (insert g.id avail) src (Function.update env g.id sv)
            (Function.update valOrig g.id _) valNew hrest hMaps hdisj_rest hagree'
      | keep g' =>
          obtain ⟨hid, w₁, w₂, neg₁, neg₂, hrl, hrr, _, hgl', hgr', hop', _⟩ :=
            simplifyOneGate_keep_spec env g g' hstep
          have hMaps : EnvMapsTo (insert g.id avail) (insert g.id src)
              (Function.update env g.id (.lit g.id false)) := by
            intro w hw u neg hwu
            rcases Finset.mem_insert.mp hw with rfl | hmem
            · simp only [Function.update_self] at hwu
              injection hwu with hu _; subst hu; exact Finset.mem_insert_self _ _
            · have hne : w ≠ g.id := fun h => hg_ni (h ▸ hmem)
              rw [Function.update_of_ne hne] at hwu
              exact Finset.mem_insert_of_mem (henv w hmem u neg hwu)
          have hdisj_rest' : ∀ g'' ∈ rest, g''.id ∉ insert g.id src := by
            intro g'' hg'' hmem
            rcases Finset.mem_insert.mp hmem with heq | hsrc
            · exact hgid_not_rest g'' hg'' heq
            · exact hdisj_rest g'' hg'' hsrc
          let valNew' := Function.update valNew g'.id
            (g'.op (evalAWire valNew g'.left) (evalAWire valNew g'.right))
          have hgv : g'.op (evalAWire valNew g'.left) (evalAWire valNew g'.right) =
              g.op (evalAWire valOrig g.left) (evalAWire valOrig g.right) := by
            rw [hl_eq, hr_eq, hrl, hrr, hgl', hgr', hop']
            rfl
          have hagree' : ∀ w ∈ insert g.id avail,
              Function.update valOrig g.id (g.op (evalAWire valOrig g.left) (evalAWire valOrig g.right)) w =
              (Function.update env g.id (.lit g.id false) w).eval valNew' := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hmem
            · simp only [Function.update_self, SymVal.eval, Bool.false_xor, valNew', hid]
              exact hgv.symm
            · have hne : w ≠ g.id := fun h => hg_ni (h ▸ hmem)
              rw [Function.update_of_ne hne, Function.update_of_ne hne, hagree w hmem]
              cases hew : env w with
              | const b => rfl
              | lit u neg =>
                  have hu_src : u ∈ src := henv w hmem u neg hew
                  have hu_ne : u ≠ g'.id := fun heq => hgid_not_src (hid ▸ heq ▸ hu_src)
                  simp [SymVal.eval, valNew', Function.update_of_ne hu_ne]
          exact ih (insert g.id avail) (insert g.id src)
            (Function.update env g.id (.lit g.id false))
            (Function.update valOrig g.id _) valNew' hrest hMaps hdisj_rest' hagree'

/-- Active raw constant sources: wire IDs mapped to `.const _` by `env` that appear in `acycReadSet gs`. -/
def activeConstSources (env : ℕ → SymVal) (gs : List AcycGate) : Finset ℕ :=
  (acycReadSet gs).filter (fun w => (env w).isConst)

theorem awireSet_card_le_one (w : AWire) : (awireSet w).card ≤ 1 := by
  cases w <;> simp [awireSet]

/-- **Constant-Wire Collision Lemma (`simplifyAcyc_collision`):**
If `gs` is topologically valid with no dead non-output gates (`AcycNoDead outId gs`), no future
gate ID is pre-marked constant (`hfresh`), and `simplifyAcyc env gs` does NOT collapse `outId`
to a constant, then the number of deleted gates is AT LEAST `(activeConstSources env gs).card`!
In particular, `2` active constant sources delete `≥ 2` gates (`+ G = ≥ 3` in Case 5 `k = 1` & `DK-1`),
and `3` active constant sources delete `≥ 3` gates (`+ G = ≥ 4` in Case 5 `k = 2`)! -/
theorem simplifyAcyc_collision (avail : Finset ℕ) (outId : Option ℕ)
    (env : ℕ → SymVal) (gs : List AcycGate)
    (hv : AcycValid avail gs) (hnd : AcycNoDead outId gs)
    (hfresh : ∀ g' ∈ gs, (env g'.id).isConst = false)
    (hnotc : ∀ o, outId = some o → ((simplifyAcyc env gs).2 o).isConst = false) :
    (activeConstSources env gs).card + (simplifyAcyc env gs).1.length ≤ gs.length := by
  induction gs generalizing avail env with
  | nil =>
      simp [activeConstSources, acycReadSet, simplifyAcyc]
  | cons g rest ih =>
      rcases hv with ⟨hg_ni, hgl, hgr, hrest⟩
      rcases hnd with ⟨hg_live, hnd_rest⟩
      have hgid_not_rest : ∀ g' ∈ rest, g'.id ≠ g.id :=
        fun g' hg' => acycValid_not_mem_rest_id hrest (Finset.mem_insert_self g.id avail) g' hg'
      have hg_fresh : (env g.id).isConst = false := hfresh g List.mem_cons_self
      have hfresh_rest : ∀ sv, ∀ g' ∈ rest, (Function.update env g.id sv g'.id).isConst = false := by
        intro sv g' hg'
        rw [Function.update_of_ne (hgid_not_rest g' hg')]
        exact hfresh g' (List.mem_cons_of_mem g hg')
      simp only [simplifyAcyc] at hnotc ⊢
      cases hstep : simplifyOneGate env g with
      | elim sv =>
          simp only [hstep] at hnotc
          have hih := ih (insert g.id avail) (Function.update env g.id sv)
            hrest hnd_rest (hfresh_rest sv) hnotc
          cases hsv : sv with
          | const b =>
              have hne_out : outId ≠ some g.id := by
                intro ho
                have hfc := hnotc g.id ho
                rw [simplifyAcyc_env_unchanged _ rest hgid_not_rest, Function.update_self, hsv] at hfc
                simp [SymVal.isConst] at hfc
              have hg_in_rest : g.id ∈ acycReadSet rest := hg_live.resolve_left hne_out
              have hg_in_act : g.id ∈ activeConstSources (Function.update env g.id (.const b)) rest := by
                exact Finset.mem_filter.mpr ⟨hg_in_rest, by simp [SymVal.isConst]⟩
              have hsub : activeConstSources env (g :: rest) ⊆
                  (awireSet g.left ∪ awireSet g.right) ∪
                  (activeConstSources (Function.update env g.id (.const b)) rest).erase g.id := by
                intro w hw
                simp only [activeConstSources, acycReadSet, Finset.mem_filter, Finset.mem_union] at hw
                rcases hw with ⟨(hwl | hwr) | hwrest, hwc⟩
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ hwl)
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ hwr)
                · have hwg : w ≠ g.id := by intro heq; subst heq; simp [hg_fresh] at hwc
                  refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hwg, ?_⟩)
                  simp [activeConstSources, hwrest, Function.update_of_ne hwg, hwc]
              have hcard_le := Finset.card_le_card hsub
              have hu1 := Finset.card_union_le (awireSet g.left ∪ awireSet g.right)
                ((activeConstSources (Function.update env g.id (.const b)) rest).erase g.id)
              have hu2 := Finset.card_union_le (awireSet g.left) (awireSet g.right)
              have hl1 := awireSet_card_le_one g.left
              have hr1 := awireSet_card_le_one g.right
              have herase : ((activeConstSources (Function.update env g.id (.const b)) rest).erase g.id).card + 1 =
                  (activeConstSources (Function.update env g.id (.const b)) rest).card :=
                Finset.card_erase_add_one hg_in_act
              simp only [List.length_cons, hsv] at hih ⊢
              omega
          | lit u neg =>
              -- Since sv is a lit, at most ONE of g.left, g.right was a constant wire!
              have hnot_both : ¬ ((∀ a, g.left = .wire a → (env a).isConst = true) ∧
                  (∀ b, g.right = .wire b → (env b).isConst = true) ∧
                  (∃ a, g.left = .wire a) ∧ (∃ b, g.right = .wire b)) := by
                rintro ⟨hlc, hrc, ⟨a, ha⟩, ⟨b, hb⟩⟩
                have ha' : ∃ ca, env a = .const ca := by
                  cases h : env a <;> simp_all [SymVal.isConst]
                have hb' : ∃ cb, env b = .const cb := by
                  cases h : env b <;> simp_all [SymVal.isConst]
                rcases ha' with ⟨ca, hca⟩; rcases hb' with ⟨cb, hcb⟩
                simp [simplifyOneGate, ha, hb, resolveAWire, hca, hcb] at hstep
                rw [hsv] at hstep; cases hstep
              have hpair_le : ((awireSet g.left ∪ awireSet g.right).filter (fun w => (env w).isConst)).card ≤ 1 := by
                cases hgl' : g.left with
                | const _ =>
                    calc ((awireSet (.const _) ∪ awireSet g.right).filter (fun w => (env w).isConst)).card
                        ≤ (awireSet g.right).card := by
                          simpa [awireSet] using Finset.card_filter_le (awireSet g.right) _
                      _ ≤ 1 := awireSet_card_le_one g.right
                | wire a =>
                    cases hgr' : g.right with
                    | const _ =>
                        calc ((awireSet (.wire a) ∪ awireSet (.const _)).filter (fun w => (env w).isConst)).card
                            ≤ (awireSet (.wire a)).card := by
                              simpa [awireSet] using Finset.card_filter_le (awireSet (.wire a)) _
                          _ ≤ 1 := awireSet_card_le_one (.wire a)
                    | wire b =>
                        by_cases ha : (env a).isConst = true
                        · have hb : (env b).isConst = false := by
                            cases hcb : (env b).isConst
                            · rfl
                            · exfalso; apply hnot_both
                              refine ⟨fun x hx => by rw [hgl'] at hx; injection hx with hx; exact hx ▸ ha,
                                fun y hy => by rw [hgr'] at hy; injection hy with hy; exact hy ▸ hcb,
                                ⟨a, hgl'⟩, ⟨b, hgr'⟩⟩
                          have hsub1 : (awireSet (.wire a) ∪ awireSet (.wire b)).filter (fun w => (env w).isConst) ⊆ {a} := by
                            intro w hw
                            simp only [awireSet, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton] at hw ⊢
                            rcases hw with ⟨rfl | rfl, hwc⟩
                            · rfl
                            · simp [hb] at hwc
                          exact (Finset.card_le_card hsub1).trans (by simp)
                        · have ha_f : (env a).isConst = false := Bool.eq_false_iff.mpr ha
                          have hsub1 : (awireSet (.wire a) ∪ awireSet (.wire b)).filter (fun w => (env w).isConst) ⊆ {b} := by
                            intro w hw
                            simp only [awireSet, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton] at hw ⊢
                            rcases hw with ⟨rfl | rfl, hwc⟩
                            · simp [ha_f] at hwc
                            · rfl
                          exact (Finset.card_le_card hsub1).trans (by simp)
              have hsub : activeConstSources env (g :: rest) ⊆
                  ((awireSet g.left ∪ awireSet g.right).filter (fun w => (env w).isConst)) ∪
                  activeConstSources (Function.update env g.id (.lit u neg)) rest := by
                intro w hw
                simp only [activeConstSources, acycReadSet, Finset.mem_filter, Finset.mem_union] at hw
                rcases hw with ⟨(hwl | hwr) | hwrest, hwc⟩
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hwl, hwc⟩)
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hwr, hwc⟩)
                · have hwg : w ≠ g.id := by intro heq; subst heq; simp [hg_fresh] at hwc
                  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwrest, by simp [Function.update_of_ne hwg, hwc]⟩)
              have hcard_le := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
              simp only [List.length_cons, hsv] at hih ⊢
              omega
      | keep g' =>
          simp only [hstep] at hnotc
          obtain ⟨_, w₁, w₂, neg₁, neg₂, hrl, hrr, _, _, _, _, _⟩ :=
            simplifyOneGate_keep_spec env g g' hstep
          have hih := ih (insert g.id avail) (Function.update env g.id (.lit g.id false))
            hrest hnd_rest (hfresh_rest (.lit g.id false)) hnotc
          have hsub : activeConstSources env (g :: rest) ⊆
              activeConstSources (Function.update env g.id (.lit g.id false)) rest := by
            intro w hw
            simp only [activeConstSources, acycReadSet, Finset.mem_filter, Finset.mem_union] at hw ⊢
            rcases hw with ⟨(hwl | hwr) | hwrest, hwc⟩
            · exfalso
              cases h : g.left with
              | const _ => simp [h, awireSet] at hwl
              | wire lx =>
                  simp [h, awireSet] at hwl; subst hwl
                  simp [h, resolveAWire] at hrl; rw [hrl] at hwc; simp [SymVal.isConst] at hwc
            · exfalso
              cases h : g.right with
              | const _ => simp [h, awireSet] at hwr
              | wire rx =>
                  simp [h, awireSet] at hwr; subst hwr
                  simp [h, resolveAWire] at hrr; rw [hrr] at hwc; simp [SymVal.isConst] at hwc
            · have hwg : w ≠ g.id := by intro heq; subst heq; simp [hg_fresh] at hwc
              exact ⟨hwrest, by simp [Function.update_of_ne hwg, hwc]⟩
          have hcard_le := Finset.card_le_card hsub
          simp only [List.length_cons] at hih ⊢
          omega

end B2FourNFloor
