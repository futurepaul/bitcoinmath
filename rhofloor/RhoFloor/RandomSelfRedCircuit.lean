module

public import RhoFloor.RandomSelfRed
public import Cslib.Computability.Circuit.Composition

/-!
# Constructive `Cslib` Boolean Circuits for `secp256k1` Adleman Derandomization

This module closes the `MAP.md` Adleman wiring caveat constructively on `Cslib` De Morgan fan-in-2
Boolean circuits (`BoolCircuit`):

1. **Verified `𝔽_p` & `ZMod n` Modular Arithmetic Library:**
   - `addModP`, `subModP`, `mulModP`, and `invModP` (Fermat's Little Theorem `a^(p - 2) mod p`,
     total with `0 ↦ 0`), plus `subModN` (reducing an arbitrary 256-bit word modulo `n` and
     subtracting a constant shift `r : ZMod n`).
2. **Verified `secp256k1` Elliptic-Curve Circuits:**
   - `ecAddCircuit : BoolCircuit 1026 513` and `ecAddConstCircuit : Secp256k1.Subgroup → BoolCircuit 513 513`
     computing exact affine addition `encodeSecpPoint (P + Q)` across all cases (`0`, `P = -Q`,
     doubling `P = Q`, and chord addition `x_P ≠ x_Q`) using a single shared `invModP`.
   - `scalarMulGCircuit : BoolCircuit 256 513` computing fixed-base scalar multiplication
     `encodeSecpPoint ((decodeNat bits : ZMod n) • gen)` via 256 conditional `ecAddConst (2^b • gen)`
     steps matching `CircuitDefs.encodeNat`.
   - `secpVerifyCircuit : BoolCircuit 769 1` deciding `encodeSecpPoint ((decodeNat kBits : ZMod n) • gen) = qBits`.
   - Explicit concrete gate-count upper bounds (`ecAddBudget`, `scalarMulGBudget`, `secpVerifyBudget`).
3. **Constructive `50% → 100%` Adleman Derandomization & Floor Transfers:**
   - `adlemanKCircuit` / `adlemanExactCircuit` wiring `k` (or `256`) shifted queries to `C` with
     verified `secpVerifyCircuit` selection and explicit additive overhead `adlemanOverhead < 2^48`.
   - `secp256k1_adleman_exact_circuit`, `secp256k1_adleman_exact_circuit_of_threshold`,
     `secp256k1_adleman_exact_circuit_of_prob`, `secp256k1_adleman_exact_circuit_of_any_prob`.
   - Contrapositive floor transfers (`exactFloor_implies_halfFloor`,
     `exactFloor_rules_out_small_half`, `concreteFloor_adleman_rules_out_small_half`).
-/

@[expose] public section

namespace RhoFloor.RandomSelfRedCircuit

open Cslib.Circuits
open RhoFloor.CircuitDefs
open RhoFloor.Secp256k1 (p n gen)
open RhoFloor.RandomSelfRed

abbrev Bits (w : ℕ) := Fin w → Bool

/-- A circuit paired with its Boolean specification and gate budget. -/
structure Built (m k : ℕ) (f : Bits m → Bits k) (budget : ℕ) where
  circuit : BoolCircuit m k
  eval_eq (x : Bits m) : evalBool circuit x = f x
  size_le : circuit.size ≤ budget

namespace Built

variable {m k j l a b : ℕ}
variable {f : Bits m → Bits k} {g : Bits k → Bits j} {h : Bits m → Bits l}

def seq (u : Built m k f a) (v : Built k j g b) :
    Built m j (fun x => g (f x)) (a + b) where
  circuit := v.circuit.comp u.circuit
  eval_eq x := by
    simp only [evalBool, Circuit.eval_comp]
    change evalBool v.circuit (evalBool u.circuit x) = _
    rw [u.eval_eq, v.eval_eq]
  size_le := Nat.add_le_add u.size_le v.size_le

def pair (u : Built m k f a) (v : Built m l h b) :
    Built m (k + l) (fun x => Fin.append (f x) (h x)) (a + b) where
  circuit := u.circuit.append v.circuit
  eval_eq x := by
    simp only [evalBool, Circuit.eval_append]
    change Fin.append (evalBool u.circuit x) (evalBool v.circuit x) = _
    rw [u.eval_eq, v.eval_eq]
  size_le := Nat.add_le_add u.size_le v.size_le

def wire (ports : Fin k → Fin m) : Built m k (fun x => x ∘ ports) 0 :=
  ⟨Circuit.wiring _ ports, fun _ => rfl, Nat.le_refl _⟩

def spec {f' : Bits m → Bits k} (u : Built m k f a) (eq : ∀ x, f x = f' x) :
    Built m k f' a :=
  ⟨u.circuit, fun x => (u.eval_eq x).trans (eq x), u.size_le⟩

def budget (u : Built m k f a) (le : a ≤ b) : Built m k f b :=
  ⟨u.circuit, u.eval_eq, u.size_le.trans le⟩

def keep (u : Built m k f a) : Built m (k + m) (fun x => Fin.append (f x) x) a :=
  (u.pair (wire id)).spec fun _ => rfl

end Built

def left {a b : ℕ} (x : Bits (a + b)) : Bits a := x ∘ Fin.castAdd b
def right {a b : ℕ} (x : Bits (a + b)) : Bits b := x ∘ Fin.natAdd a
def word (b : Bool) : Bits 1 := fun _ => b

@[simp] theorem left_append {a b : ℕ} (x : Bits a) (y : Bits b) :
    left (Fin.append x y) = x := funext fun i => Fin.append_left x y i

@[simp] theorem right_append {a b : ℕ} (x : Bits a) (y : Bits b) :
    right (Fin.append x y) = y := funext fun i => Fin.append_right x y i

def take {a b : ℕ} : Built (a + b) a left 0 := Built.wire _
def drop {a b : ℕ} : Built (a + b) b right 0 := Built.wire _

def gate {m : ℕ} (op : Boolean.Op) (ports : Fin (Boolean.signature.Arity op) → Fin m) :
    Built m 1 (fun x => word (Boolean.interpretation op (x ∘ ports))) 1 :=
  ⟨
    ⟨Program.gate Program.empty ⟨op, fun i => .input (ports i)⟩, fun _ => .gate 0⟩,
    fun _ => rfl,
    Nat.le_refl _
  ⟩

def bitConst {m : ℕ} (b : Bool) : Built m 1 (fun _ => word b) 1 :=
  gate (.const b) Fin.elim0

def gateNot {m : ℕ} (i : Fin m) : Built m 1 (fun x => word (!x i)) 1 :=
  gate .not (fun _ => i)

def gateAnd {m : ℕ} (i j : Fin m) : Built m 1 (fun x => word (x i && x j)) 1 :=
  gate .and ![i, j]

def gateOr {m : ℕ} (i j : Fin m) : Built m 1 (fun x => word (x i || x j)) 1 :=
  gate .or ![i, j]

def gateXor {m : ℕ} (i j : Fin m) : Built m 1 (fun x => word (x i ^^ x j)) 4 :=
  (((gateOr i j).pair ((gateAnd i j).seq (gateNot 0))).seq (gateAnd 0 1)).spec (by
    intro x
    change word ((x i || x j) && !(x i && x j)) = _
    cases x i <;> cases x j <;> rfl)

def consB {m k a b : ℕ} {head : Bits m → Bits 1} {tail : Bits m → Bits k}
    (u : Built m 1 head a) (v : Built m k tail b) :
    Built m (k + 1) (fun x => Fin.cons (head x 0) (tail x)) (a + b) :=
  ((u.pair v).seq (Built.wire (Fin.cases (Fin.castAdd k 0) (Fin.natAdd 1)))).spec (by
    intro x
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Fin.append_left _ _ 0
    · exact Fin.append_right _ _ j)

def gather {m : ℕ} (b : ℕ) (k : ℕ) (f : Bits m → Bits k)
    (u : ∀ i : Fin k, Built m 1 (fun x => word (f x i)) b) :
    Built m k f (k * b) :=
  match k with
  | 0 => ((Built.wire Fin.elim0).spec (fun _ => funext fun i => i.elim0)).budget (by simp)
  | k + 1 =>
    ((consB (u 0) (gather b k (fun x i => f x i.succ) (fun i => u i.succ))).spec (by
      intro x
      funext i
      exact Fin.cases rfl (fun _ => rfl) i)).budget (by rw [Nat.succ_mul, Nat.add_comm])

def constant {m k : ℕ} (x : Bits k) : Built m k (fun _ => x) k :=
  (gather 1 k (fun _ => x) (fun i => bitConst (x i))).budget (by simp)

def bitMux {m : ℕ} (s t f : Fin m) :
    Built m 1 (fun x => word (if x s then x t else x f)) 4 :=
  (((gateAnd s t).pair ((gateNot s).keep.seq (gateAnd 0 (Fin.natAdd 1 f)))).seq (gateOr 0 1)).spec (by
      intro x
      have h : Fin.append (word (!x s)) x 0 = !x s := Fin.append_left _ _ 0
      simp only [Fin.append_right, h]
      change word ((x s && x t) || (!x s && x f)) = _
      cases x s <;> simp)

def mux (w : ℕ) :
    Built (1 + (w + w)) w
      (fun x => if left x 0 then left (right x) else right (right x)) (w * 4) :=
  gather 4 w _ fun i => (bitMux 0
    (Fin.natAdd 1 (Fin.castAdd w i)) (Fin.natAdd 1 (Fin.natAdd w i))).spec (by
      intro x
      change word (if left x 0 then left (right x) i else right (right x) i) = _
      split <;> rfl)

def select {m w a b c : ℕ} {s : Bits m → Bits 1} {u v : Bits m → Bits w}
    (test : Built m 1 s a) (yes : Built m w u b) (no : Built m w v c) :
    Built m w (fun x => if s x 0 then u x else v x) (a + (b + c) + w * 4) :=
  ((test.pair (yes.pair no)).seq (mux w)).spec (by intro x; simp)

def fullAdder : Built 3 2
    (fun x => Fin.append (word ((x 1 ^^ x 2) ^^ x 0))
      (word ((x 1 && x 2) || ((x 1 ^^ x 2) && x 0)))) 12 :=
  (((gateXor 1 2).keep.seq
    ((gateXor 0 1).pair (((gateAnd 2 3).pair (gateAnd 0 1)).seq (gateOr 0 1)))).spec (by
    intro x
    have h : Fin.append (word (x 1 ^^ x 2)) x 0 = (x 1 ^^ x 2) := Fin.append_left _ _ 0
    simp only [show (1 : Fin 4) = Fin.natAdd 1 (0 : Fin 3) from rfl,
      show (2 : Fin 4) = Fin.natAdd 1 (1 : Fin 3) from rfl,
      show (3 : Fin 4) = Fin.natAdd 1 (2 : Fin 3) from rfl, Fin.append_right, h]
    rfl)).budget (by decide)

def bn (b : Bool) : ℕ := if b then 1 else 0

theorem fullAdder_correct (x : Bits 3) :
    bn ((x 1 ^^ x 2) ^^ x 0) + 2 * bn ((x 1 && x 2) || ((x 1 ^^ x 2) && x 0)) =
      bn (x 0) + bn (x 1) + bn (x 2) := by
  cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl

theorem decode_cons {w : ℕ} (x : Bits (w + 1)) :
    decodeNat x = bn (x 0) + 2 * decodeNat (fun i : Fin w => x i.succ) := by
  unfold decodeNat
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.val_succ, pow_succ']
    split <;> simp

theorem decode_lt {w : ℕ} (x : Bits w) : decodeNat x < 2 ^ w := by
  induction w with
  | zero => simp [decodeNat]
  | succ w ih =>
    rw [decode_cons, pow_succ']
    have := ih (fun i => x i.succ)
    cases x 0 <;> simp [bn] <;> omega

theorem decode_injective {w : ℕ} : Function.Injective (@decodeNat w) := by
  induction w with
  | zero => intro x y _; exact funext (fun i => i.elim0)
  | succ w ih =>
    intro x y h
    rw [decode_cons, decode_cons] at h
    have h0 : x 0 = y 0 := by
      cases hx : x 0 <;> cases hy : y 0 <;> simp_all [bn] <;> omega
    have ht : (fun i : Fin w => x i.succ) = fun i => y i.succ := ih (by rw [h0] at h; omega)
    funext i
    exact Fin.cases h0 (congrFun ht) i

def adderSpec : (w : ℕ) → Bits (1 + (w + w)) → Bits (w + 1)
  | 0, x => word (x 0)
  | w + 1, x =>
    let c := left x 0
    let a := left (right x)
    let b := right (right x)
    Fin.cons ((a 0 ^^ b 0) ^^ c)
      (adderSpec w (Fin.append (word ((a 0 && b 0) || ((a 0 ^^ b 0) && c)))
        (Fin.append (a ∘ Fin.succ) (b ∘ Fin.succ))))

def rippleAdder : (w : ℕ) → Built (1 + (w + w)) (w + 1) (adderSpec w) (12 * w)
  | 0 => Built.wire (fun _ => 0)
  | w + 1 => by
    let c : Fin 1 → Fin (1 + (w + 1 + (w + 1))) := Fin.castAdd _
    let a : Fin (w + 1) → Fin (1 + (w + 1 + (w + 1))) := fun i =>
      Fin.natAdd 1 (Fin.castAdd (w + 1) i)
    let b : Fin (w + 1) → Fin (1 + (w + 1 + (w + 1))) := fun i =>
      Fin.natAdd 1 (Fin.natAdd (w + 1) i)
    refine (((Built.wire ![c 0, a 0, b 0]).seq fullAdder).keep.seq
      (consB ((take (a := 2)).seq (Built.wire fun (_ : Fin 1) => 0))
        ((((take (a := 2)).seq (Built.wire fun (_ : Fin 1) => 1)).pair
          ((drop (a := 2)).seq ((Built.wire (a ∘ Fin.succ)).pair (Built.wire (b ∘ Fin.succ))))).seq (rippleAdder w)))).spec ?_ |>.budget ?_
    · intro x
      simp only [left_append, right_append, Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two]
      rw [show (0 : Fin (1 + 1)) = Fin.castAdd 1 (0 : Fin 1) from rfl, Fin.append_left,
        show (1 : Fin (1 + 1)) = Fin.natAdd 1 (0 : Fin 1) from rfl]
      simp only [Function.comp_def, Fin.append_right]
      rfl
    · simp [Nat.mul_succ, Nat.add_comm]

theorem adderSpec_correct (w : ℕ) (x : Bits (1 + (w + w))) :
    decodeNat (adderSpec w x) =
      bn (left x 0) + decodeNat (left (right x)) + decodeNat (right (right x)) := by
  induction w with
  | zero => simp [adderSpec, decodeNat, left, word, bn]
  | succ w ih =>
    simp only [adderSpec]
    rw [decode_cons, decode_cons (left (right x)), decode_cons (right (right x))]
    simp only [Fin.cons_zero, Fin.cons_succ, ih, left_append, right_append, word, Function.comp_def]
    have h : bn ((left (right x) 0 ^^ right (right x) 0) ^^ left x 0) +
        2 * bn ((left (right x) 0 && right (right x) 0) ||
          ((left (right x) 0 ^^ right (right x) 0) && left x 0)) =
        bn (left x 0) + bn (left (right x) 0) + bn (right (right x) 0) :=
      fullAdder_correct ![left x 0, left (right x) 0, right (right x) 0]
    omega

def low {w : ℕ} (x : Bits (w + 1)) : Bits w := x ∘ Fin.castSucc

theorem decode_low {w : ℕ} (x : Bits (w + 1)) :
    decodeNat x = decodeNat (low x) + 2 ^ w * bn (x (Fin.last w)) := by
  unfold decodeNat low
  rw [Fin.sum_univ_castSucc]
  congr 1
  cases x (Fin.last w) <;> simp [bn]

theorem decode_not {w : ℕ} (x : Bits w) :
    decodeNat (fun i => !x i) + decodeNat x + 1 = 2 ^ w := by
  induction w with
  | zero => simp [decodeNat]
  | succ w ih =>
    rw [decode_cons, decode_cons x, pow_succ']
    have h := ih (fun i => x i.succ)
    cases x 0 <;> simp [bn] <;> omega

def subtractSpec (w : ℕ) (x : Bits (w + w)) : Bits (w + 1) :=
  adderSpec w (Fin.append (word true) (Fin.append (left x) (fun i => !right x i)))

def subtractor (w : ℕ) : Built (w + w) (w + 1) (subtractSpec w) (1 + w + 12 * w) :=
  ((bitConst true).pair
    (take.pair (gather 1 w (fun x i => !right x i) (fun i => gateNot (Fin.natAdd w i)))))
      |>.seq (rippleAdder w) |>.budget (by simp [Nat.add_assoc])

theorem subtractSpec_correct (w : ℕ) (a b : Bits w) :
    let s := subtractSpec w (Fin.append a b)
    (s (Fin.last w) = true ↔ decodeNat b ≤ decodeNat a) ∧
      (decodeNat b ≤ decodeNat a → decodeNat (low s) = decodeNat a - decodeNat b) := by
  intro s
  have h : decodeNat s + decodeNat b = 2 ^ w + decodeNat a := by
    dsimp only [s, subtractSpec]
    rw [adderSpec_correct]
    simp only [left_append, right_append, word, bn, ite_true]
    have := decode_not b
    omega
  rw [decode_low] at h
  have hl := decode_lt (low s)
  constructor
  · cases hs : s (Fin.last w) <;> simp [hs, bn] at h ⊢ <;> omega
  · intro hab
    cases hs : s (Fin.last w) <;> simp [hs, bn] at h <;> omega

def wide {w : ℕ} (x : Bits w) : Bits (w + 1) := Fin.snoc x false

theorem decode_wide {w : ℕ} (x : Bits w) : decodeNat (wide x) = decodeNat x := by
  rw [decode_low]
  simp [low, wide, Function.comp_def, bn]

def extend {w : ℕ} : Built w (w + 1) wide 1 :=
  ((Built.wire id).pair (bitConst false) |>.seq
    (Built.wire fun i => Fin.lastCases (Fin.natAdd w 0) (Fin.castAdd 1) i)).spec (by
    intro x
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [wide, word]
    · simp [wide])

def reduceSpec (w q : ℕ) (x : Bits (w + 1)) : Bits w :=
  let s := subtractSpec (w + 1) (Fin.append x (encodeNat (w + 1) q))
  if s (Fin.last (w + 1)) then low (low s) else low x

/-- A single conditional subtraction suffices below twice the modulus. -/
def reduceOnce (w q : ℕ) : Built (w + 1) w (reduceSpec w q)
    (w + 1 + (1 + (w + 1) + 12 * (w + 1)) + w * 4) :=
  ((((Built.wire id).pair (constant (encodeNat (w + 1) q))).seq (subtractor (w + 1))).keep.seq
    (select (take.seq (Built.wire fun (_ : Fin 1) => Fin.last (w + 1)))
      (take.seq (Built.wire (Fin.castSucc ∘ Fin.castSucc))) (drop.seq (Built.wire Fin.castSucc)))).spec
      (f' := reduceSpec w q) (by intro x; simp [reduceSpec, low, Function.comp_def]) |>.budget (by simp)

theorem reduceSpec_correct {w q : ℕ} (hq : q < 2 ^ w) (x : Bits (w + 1))
    (hx : decodeNat x < 2 * q) : decodeNat (reduceSpec w q x) = decodeNat x % q := by
  have hqw : q < 2 ^ (w + 1) := by rw [pow_succ']; omega
  have h := subtractSpec_correct (w + 1) x (encodeNat (w + 1) q)
  rw [decodeNat_encodeNat _ _ hqw] at h
  dsimp only at h
  simp only [reduceSpec]
  split
  · rename_i hs
    have hle := h.1.mp hs
    have hsub := h.2 hle
    rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (show decodeNat x - q < q by omega)]
    have hd := decode_low (low (subtractSpec (w + 1) (Fin.append x (encodeNat (w + 1) q))))
    generalize he : low (subtractSpec (w + 1) (Fin.append x (encodeNat (w + 1) q))) = y at *
    cases hy : y (Fin.last w) <;> simp [hy, bn] at hd <;> omega
  · rename_i hs
    have hlt : decodeNat x < q := Nat.lt_of_not_ge (fun hle => hs (h.1.mpr hle))
    rw [Nat.mod_eq_of_lt hlt]
    have hd := decode_low x
    cases he : x (Fin.last w) <;> simp [he, bn] at hd <;> omega

def addSpec (w q : ℕ) (x : Bits (w + w)) : Bits w :=
  reduceSpec w q (adderSpec w (Fin.append (word false) x))

def addBudget (w : ℕ) : ℕ :=
  1 + 12 * w + (w + 1 + (1 + (w + 1) + 12 * (w + 1)) + w * 4)

def modAdd (w q : ℕ) : Built (w + w) w (addSpec w q) (addBudget w) :=
  (((bitConst false).pair (Built.wire id)).seq (rippleAdder w)).seq (reduceOnce w q)

theorem addSpec_correct {w q : ℕ} (hq : q < 2 ^ w) (a b : Bits w)
    (hab : decodeNat a + decodeNat b < 2 * q) :
    decodeNat (addSpec w q (Fin.append a b)) = (decodeNat a + decodeNat b) % q := by
  have h := adderSpec_correct w (Fin.append (word false) (Fin.append a b))
  simp only [left_append, right_append, word, bn, Bool.false_eq_true, ite_false, zero_add] at h
  unfold addSpec
  rw [reduceSpec_correct hq _ (h ▸ hab), h]

def subSpec (w q : ℕ) (x : Bits (w + w)) : Bits w :=
  addSpec w q (Fin.append (left x)
    (low (subtractSpec w (Fin.append (encodeNat w q) (right x)))))

def subBudget (w : ℕ) : ℕ := w + (1 + w + 12 * w) + addBudget w

def modSub (w q : ℕ) : Built (w + w) w (subSpec w q) (subBudget w) :=
  (take.pair ((((constant (encodeNat w q)).pair drop).seq (subtractor w)).seq
    (Built.wire Fin.castSucc))).seq (modAdd w q) |>.budget (by simp [subBudget])

def zbits (w : ℕ) {q : ℕ} (a : ZMod q) : Bits w := encodeNat w a.val

theorem decode_zbits {w q : ℕ} [NeZero q] (hq : q < 2 ^ w) (a : ZMod q) :
    decodeNat (zbits w a) = a.val :=
  decodeNat_encodeNat _ _ ((ZMod.val_lt a).trans hq)

theorem zbits_injective {w q : ℕ} [NeZero q] (hq : q < 2 ^ w) :
    Function.Injective (@zbits w q) := by
  intro a b h
  apply ZMod.val_injective q
  simpa only [decode_zbits hq] using congrArg decodeNat h

theorem addSpec_zbits {w q : ℕ} [NeZero q] (hq : q < 2 ^ w) (a b : ZMod q) :
    addSpec w q (Fin.append (zbits w a) (zbits w b)) = zbits w (a + b) := by
  apply decode_injective
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  rw [addSpec_correct hq, decode_zbits hq, decode_zbits hq, decode_zbits hq, ZMod.val_add]
  rw [decode_zbits hq, decode_zbits hq]
  omega

theorem subSpec_zbits {w q : ℕ} [NeZero q] (hq : q < 2 ^ w) (a b : ZMod q) :
    subSpec w q (Fin.append (zbits w a) (zbits w b)) = zbits w (a - b) := by
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  have h := (subtractSpec_correct w (encodeNat w q) (zbits w b)).2
  rw [decodeNat_encodeNat _ _ hq, decode_zbits hq] at h
  specialize h hb.le
  apply decode_injective
  simp only [subSpec, left_append, right_append]
  rw [addSpec_correct hq, h, decode_zbits hq, decode_zbits hq]
  · calc
      (a.val + (q - b.val)) % q = ((↑(a.val + (q - b.val)) : ZMod q)).val :=
        (ZMod.val_natCast _ _).symm
      _ = (a - b).val := by
        congr 1
        push_cast [Nat.cast_sub hb.le, ZMod.natCast_self, ZMod.natCast_zmod_val]
        ring
  · rw [h, decode_zbits hq]
    omega

/-! ## Arithmetic on encoded values -/

def prodEnc {α β : Type} {m k : ℕ} (a : α → Bits m) (b : β → Bits k)
    (x : α × β) : Bits (m + k) := Fin.append (a x.1) (b x.2)

abbrev raw (w : ℕ) : Bits w → Bits w := id

/-- The specification of a circuit on inputs from a particular encoding. -/
structure Checked {α β : Type} {m k : ℕ} (a : α → Bits m) (b : β → Bits k)
    (f : α → β) (budget : ℕ) where
  circuit : BoolCircuit m k
  eval_eq (x : α) : evalBool circuit (a x) = b (f x)
  size_le : circuit.size ≤ budget

namespace Checked

variable {α β γ δ : Type} {m k l j u v : ℕ}
variable {a : α → Bits m} {b : β → Bits k} {c : γ → Bits l} {d : δ → Bits j}
variable {f : α → β} {g : β → γ} {h : α → δ}

def seq (x : Checked a b f u) (y : Checked b c g v) :
    Checked a c (fun t => g (f t)) (u + v) :=
  ⟨y.circuit.comp x.circuit, fun t => by
    simp only [evalBool, Circuit.eval_comp]
    change evalBool y.circuit (evalBool x.circuit (a t)) = _
    rw [x.eval_eq, y.eval_eq], Nat.add_le_add x.size_le y.size_le⟩

def pair (x : Checked a b f u) (y : Checked a d h v) :
    Checked a (prodEnc b d) (fun t => (f t, h t)) (u + v) :=
  ⟨x.circuit.append y.circuit, fun t => by
    simp only [evalBool, Circuit.eval_append]
    change Fin.append (evalBool x.circuit (a t)) (evalBool y.circuit (a t)) = _
    rw [x.eval_eq, y.eval_eq]
    rfl, Nat.add_le_add x.size_le y.size_le⟩

def spec {g : α → β} (x : Checked a b f u) (eq : ∀ t, f t = g t) :
    Checked a b g u :=
  ⟨x.circuit, fun t => (x.eval_eq t).trans (congrArg b (eq t)), x.size_le⟩

def cost (x : Checked a b f u) (le : u ≤ v) : Checked a b f v :=
  ⟨x.circuit, x.eval_eq, x.size_le.trans le⟩

def ofBuilt {f : α → β} {g : Bits m → Bits k} (x : Built m k g u)
    (eq : ∀ t, g (a t) = b (f t)) : Checked a b f u :=
  ⟨x.circuit, fun t => (x.eval_eq (a t)).trans (eq t), x.size_le⟩

def idB : Checked a a id 0 :=
  ofBuilt (Built.wire id) fun _ => rfl

def keep (x : Checked a b f u) : Checked a (prodEnc b a) (fun t => (f t, t)) u :=
  x.pair idB

def fst : Checked (prodEnc a b) a Prod.fst 0 :=
  ofBuilt take fun t => left_append (a t.1) (b t.2)

def snd : Checked (prodEnc a b) b Prod.snd 0 :=
  ofBuilt drop fun t => right_append (a t.1) (b t.2)

def const (b : β → Bits k) (y : β) : Checked a b (fun _ => y) k :=
  ofBuilt (constant (b y)) fun _ => rfl

def choose : Checked (prodEnc word (prodEnc a a)) a
    (fun t => if t.1 then t.2.1 else t.2.2) (m * 4) :=
  ofBuilt (mux m) (by
    intro t
    simp only [prodEnc, left_append, right_append, word]
    split <;> rfl)

def select {w : ℕ} {s : α → Bool} {f g : α → β}
    (test : Checked a word s w) (yes : Checked a b f u) (no : Checked a b g v) :
    Checked a b (fun t => if s t then f t else g t) (w + (u + v) + k * 4) :=
  (test.pair (yes.pair no)).seq choose

end Checked

def add {w q : ℕ} [NeZero q] (hq : q < 2 ^ w) :
    Checked (prodEnc (zbits w) (zbits w)) (zbits w) (fun x : ZMod q × ZMod q => x.1 + x.2)
      (addBudget w) :=
  Checked.ofBuilt (modAdd w q) (fun x => addSpec_zbits hq x.1 x.2)

def sub {w q : ℕ} [NeZero q] (hq : q < 2 ^ w) :
    Checked (prodEnc (zbits w) (zbits w)) (zbits w) (fun x : ZMod q × ZMod q => x.1 - x.2)
      (subBudget w) :=
  Checked.ofBuilt (modSub w q) (fun x => subSpec_zbits hq x.1 x.2)

def bitHead {w : ℕ} : Checked (raw (w + 1)) word (fun x => x 0) 0 :=
  Checked.ofBuilt (Built.wire fun (_ : Fin 1) => 0) fun _ => rfl

def bitTail {w : ℕ} : Checked (raw (w + 1)) (raw w) (fun x => x ∘ Fin.succ) 0 :=
  Checked.ofBuilt (Built.wire Fin.succ) fun _ => rfl

def mulBitBudget (w : ℕ) : ℕ := 2 * addBudget w + (w + w * 4)

/-- Horner multiplication traverses the little-endian multiplier from its high end. -/
def mulRaw {w q : ℕ} [NeZero q] (hq : q < 2 ^ w) (r : ℕ) :
    Checked (prodEnc (zbits w) (raw r)) (zbits w)
      (fun x : ZMod q × Bits r => x.1 * (decodeNat x.2 : ZMod q)) (w + r * mulBitBudget w) :=
  match r with
  | 0 => ((Checked.const (zbits (q := q) w) 0).spec (by intro x; simp [decodeNat])).cost (by simp)
  | r + 1 => by
    let recur := (Checked.fst.pair (Checked.snd.seq bitTail)).seq (mulRaw hq r)
    let double := (Checked.idB.pair Checked.idB).seq (add hq)
    let term : Checked (prodEnc (zbits (q := q) w) (raw (r + 1))) (zbits (q := q) w)
        (fun x => if x.2 0 then x.1 else 0) (0 + (0 + w) + w * 4) :=
      Checked.select (Checked.snd.seq (bitHead (w := r))) Checked.fst
        (Checked.const (zbits (q := q) w) 0)
    refine (((recur.seq double).pair term).seq (add hq)).spec ?_ |>.cost ?_
    · intro x
      change (x.1 * (decodeNat (x.2 ∘ Fin.succ) : ZMod q) +
        x.1 * (decodeNat (x.2 ∘ Fin.succ) : ZMod q)) + (if x.2 0 then x.1 else 0) = _
      rw [decode_cons x.2]
      change _ = x.1 * (↑(bn (x.2 0) + 2 * decodeNat (x.2 ∘ Fin.succ)) : ZMod q)
      cases hb : x.2 0 <;> simp [bn] <;> ring
    · simp only [mulBitBudget, Nat.succ_mul]
      omega

def mulBudget (w : ℕ) : ℕ := w + w * mulBitBudget w

def mul {w q : ℕ} [NeZero q] (hq : q < 2 ^ w) :
    Checked (prodEnc (zbits w) (zbits w)) (zbits w) (fun x : ZMod q × ZMod q => x.1 * x.2)
      (mulBudget w) :=
  ⟨(mulRaw hq w).circuit, fun x => by
    have h := (mulRaw hq w).eval_eq (x.1, zbits w x.2)
    simpa only [decode_zbits hq, ZMod.natCast_zmod_val] using (show evalBool (mulRaw hq w).circuit (prodEnc (zbits w) (zbits w) x) = _ from h), (mulRaw hq w).size_le⟩

def powBudget (w fuel : ℕ) : ℕ := w + fuel * (2 * mulBudget w)

/-- Fixed-exponent square-and-multiply. The exponent's bits are decided at circuit construction. -/
def powConst {w q : ℕ} [NeZero q] (hq : q < 2 ^ w) (fuel e : ℕ) (he : e < 2 ^ fuel) :
    Checked (zbits w) (zbits w) (fun x : ZMod q => x ^ e) (powBudget w fuel) :=
  match fuel with
  | 0 => by
    have hz : e = 0 := by simpa using he
    subst e
    exact ((Checked.const (a := zbits (q := q) w) (zbits (q := q) w) 1).spec
      (g := fun x : ZMod q => x ^ 0) (fun x => (pow_zero x).symm)).cost (by simp [powBudget])
  | fuel + 1 => by
    have hhalf : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
    let square := (Checked.idB.pair Checked.idB).seq (mul hq)
    let u := (powConst hq fuel (e / 2) hhalf).seq square
    by_cases hbit : e % 2 = 0
    · refine (u.spec ?_).cost ?_
      · intro x
        change x ^ (e / 2) * x ^ (e / 2) = x ^ e
        rw [← pow_add, show e / 2 + e / 2 = e by omega]
      · simp only [powBudget, Nat.succ_mul]
        omega
    · refine ((u.keep.seq (mul hq)).spec ?_).cost ?_
      · intro x
        change x ^ (e / 2) * x ^ (e / 2) * x = x ^ e
        conv_lhs => rw [← pow_add, ← pow_succ]
        rw [show e / 2 + e / 2 + 1 = e by omega]
      · simp only [powBudget, Nat.succ_mul]
        omega

abbrev Fp := ZMod p
abbrev fpBits : Fp → Bits 256 := zbits 256
abbrev scalarBits : ZMod n → Bits 256 := zbits 256

theorem fpBound : p < 2 ^ 256 := RhoFloor.Secp256k1.p_bit_bounds.2
theorem scalarBound : n < 2 ^ 256 := RhoFloor.Secp256k1.n_bit_bounds.2

theorem fermat_inverse (x : Fp) : x ^ (p - 2) = x⁻¹ := by
  have hp : 2 < p := by decide
  by_cases hx : x = 0
  · simp [hx, show p - 2 ≠ 0 by omega]
  · have h := ZMod.pow_card_sub_one_eq_one hx
    rw [show p - 1 = p - 2 + 1 by omega, pow_succ] at h
    calc x ^ (p - 2) = (x ^ (p - 2) * x) * x⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hx, mul_one]
      _ = x⁻¹ := by rw [h, one_mul]

def invP : Checked fpBits fpBits (fun x => x⁻¹) (powBudget 256 256) :=
  (powConst fpBound 256 (p - 2) ((Nat.sub_le _ _).trans_lt fpBound)).spec fermat_inverse

/-! ## Boolean logic and bit-vector equality circuits -/

def bitNot : Checked word word (fun b => !b) 1 :=
  Checked.ofBuilt (gateNot 0) fun _ => rfl

def bitAnd : Checked (prodEnc word word) word (fun q => q.1 && q.2) 1 :=
  Checked.ofBuilt (gateAnd 0 1) fun q => by
    change word (Fin.append (word q.1) (word q.2) 0 && Fin.append (word q.1) (word q.2) 1) = _
    rw [show (0 : Fin (1 + 1)) = Fin.castAdd 1 (0 : Fin 1) from rfl, Fin.append_left,
      show (1 : Fin (1 + 1)) = Fin.natAdd 1 (0 : Fin 1) from rfl, Fin.append_right]
    rfl

def allTrueSpec (w : ℕ) (x : Bits w) : Bits 1 :=
  word (decide (∀ i : Fin w, x i = true))

def allTrue : (w : ℕ) → Built w 1 (allTrueSpec w) (w + 1)
  | 0 => (bitConst true).spec (by
      intro x
      simp [allTrueSpec])
  | w + 1 =>
    (((Built.wire fun (_ : Fin 1) => (0 : Fin (w + 1))).pair
      ((Built.wire Fin.succ).seq (allTrue w))).seq (gateAnd 0 1)).spec (by
        intro x
        change word (Fin.append (word (x 0)) (allTrueSpec w (x ∘ Fin.succ)) 0 &&
          Fin.append (word (x 0)) (allTrueSpec w (x ∘ Fin.succ)) 1) = allTrueSpec (w + 1) x
        rw [show (0 : Fin (1 + 1)) = Fin.castAdd 1 (0 : Fin 1) from rfl, Fin.append_left,
          show (1 : Fin (1 + 1)) = Fin.natAdd 1 (0 : Fin 1) from rfl, Fin.append_right]
        simp only [allTrueSpec, word, Function.comp_def]
        congr 1
        by_cases h0 : x 0 = true
        · simp only [h0, Bool.true_and]
          by_cases ht : ∀ i : Fin w, x i.succ = true
          · rw [decide_eq_true ht, decide_eq_true (Fin.forall_fin_succ.mpr ⟨h0, ht⟩)]
          · rw [decide_eq_false ht, decide_eq_false (fun h => ht (Fin.forall_fin_succ.mp h).2)]
        · have hf : x 0 = false := Bool.eq_false_iff.mpr h0
          rw [hf, Bool.false_and, decide_eq_false (fun h => h0 (h 0))])
      |>.budget (by omega)

def eqBitsBudget (w : ℕ) : ℕ := w * 5 + (w + 1)

def eqBits (w : ℕ) :
    Built (w + w) 1 (fun x => word (decide (left x = right x))) (eqBitsBudget w) :=
  ((gather 5 w (fun x i => !(left x i ^^ right x i)) fun i =>
    ((gateXor (Fin.castAdd w i) (Fin.natAdd w i)).seq (gateNot 0)).spec (by
      intro x
      rfl)).seq (allTrue w)).spec (by
    intro x
    simp only [allTrueSpec]
    congr 1
    refine decide_eq_decide.mpr ?_
    constructor
    · intro h
      funext i
      have hi := h i
      cases hl : left x i <;> cases hr : right x i <;> simp_all
    · intro h i
      rw [h]
      cases right x i <;> rfl)

def eqOfInj {α : Type} [DecidableEq α] {m : ℕ} {enc : α → Bits m}
    (hinj : Function.Injective enc) :
    Checked (prodEnc enc enc) word (fun q : α × α => decide (q.1 = q.2)) (eqBitsBudget m) :=
  Checked.ofBuilt (eqBits m) fun q => by
    simp only [prodEnc, left_append, right_append]
    congr 1
    exact decide_eq_decide.mpr hinj.eq_iff

def eqFp : Checked (prodEnc fpBits fpBits) word
    (fun q : Fp × Fp => decide (q.1 = q.2)) (eqBitsBudget 256) :=
  eqOfInj (zbits_injective fpBound)

/-! ## Modular `𝔽_p` and `ZMod n` public circuit library -/

def reduceModNBudget : ℕ :=
  1 + (256 + 1 + (1 + (256 + 1) + 12 * (256 + 1)) + 256 * 4)

def reduceModN :
    Checked (raw 256) scalarBits (fun u => (decodeNat u : ZMod n)) reduceModNBudget :=
  Checked.ofBuilt (extend.seq (reduceOnce 256 n)) fun u => by
    apply decode_injective
    have hlt : decodeNat (wide u) < 2 * n := by
      rw [decode_wide]
      have h1 : decodeNat u < 2 ^ 256 := decode_lt u
      have h2 : 2 ^ 255 ≤ n := RhoFloor.Secp256k1.n_bit_bounds.1
      have h3 : 2 ^ 256 = 2 * 2 ^ 255 := by decide
      omega
    simp only [raw, id_eq]
    rw [reduceSpec_correct scalarBound (wide u) hlt, decode_wide, decode_zbits scalarBound,
      ZMod.val_natCast]

/-- Gate upper bound for reducing a 256-bit word modulo `n` and subtracting a constant shift. -/
def subModNBudget : ℕ := reduceModNBudget + 256 + subBudget 256

def subConstModN (r : ZMod n) :
    Checked (raw 256) scalarBits (fun u => (decodeNat u : ZMod n) - r) subModNBudget :=
  (reduceModN.pair (Checked.const scalarBits r)).seq (sub scalarBound)

/-- Gate upper bound for `addModP`. -/
def addModPBudget : ℕ := addBudget 256

/-- Gate upper bound for `subModP`. -/
def subModPBudget : ℕ := subBudget 256

/-- Gate upper bound for `mulModP`. -/
def mulModPBudget : ℕ := mulBudget 256

/-- Gate upper bound for `invModP`. -/
def invModPBudget : ℕ := powBudget 256 256

/-- Verified `𝔽_p` modular addition circuit (`512 → 256`). -/
def addModP : BoolCircuit 512 256 := (add fpBound).circuit

/-- Verified `𝔽_p` modular subtraction circuit (`512 → 256`). -/
def subModP : BoolCircuit 512 256 := (sub fpBound).circuit

/-- Verified `𝔽_p` modular multiplication circuit (`512 → 256`). -/
def mulModP : BoolCircuit 512 256 := (mul fpBound).circuit

/-- Verified `𝔽_p` modular inversion circuit (`256 → 256`, total with `0 ↦ 0`). -/
def invModP : BoolCircuit 256 256 := invP.circuit

/-- Verified circuit reducing an arbitrary 256-bit word modulo `n` and subtracting `r : ZMod n`. -/
def subModN (r : ZMod n) : BoolCircuit 256 256 := (subConstModN r).circuit

theorem addModP_eval (a b : ZMod p) :
    evalBool addModP (Fin.append (encodeNat 256 a.val) (encodeNat 256 b.val)) =
      encodeNat 256 (a + b).val :=
  (add fpBound).eval_eq (a, b)

theorem addModP_size_le : addModP.size ≤ addModPBudget :=
  (add fpBound).size_le

theorem subModP_eval (a b : ZMod p) :
    evalBool subModP (Fin.append (encodeNat 256 a.val) (encodeNat 256 b.val)) =
      encodeNat 256 (a - b).val :=
  (sub fpBound).eval_eq (a, b)

theorem subModP_size_le : subModP.size ≤ subModPBudget :=
  (sub fpBound).size_le

theorem mulModP_eval (a b : ZMod p) :
    evalBool mulModP (Fin.append (encodeNat 256 a.val) (encodeNat 256 b.val)) =
      encodeNat 256 (a * b).val :=
  (mul fpBound).eval_eq (a, b)

theorem mulModP_size_le : mulModP.size ≤ mulModPBudget :=
  (mul fpBound).size_le

theorem invModP_eval (a : ZMod p) :
    evalBool invModP (encodeNat 256 a.val) = encodeNat 256 a⁻¹.val :=
  invP.eval_eq a

theorem invModP_eval_zero :
    evalBool invModP (encodeNat 256 0) = encodeNat 256 0 := by
  simpa only [ZMod.val_zero, inv_zero] using invModP_eval 0

theorem invModP_size_le : invModP.size ≤ invModPBudget :=
  invP.size_le

theorem subModN_eval (r : ZMod n) (u : Fin 256 → Bool) :
    evalBool (subModN r) u = encodeNat 256 (((decodeNat u : ZMod n) - r).val) :=
  (subConstModN r).eval_eq u

theorem subModN_size_le (r : ZMod n) : (subModN r).size ≤ subModNBudget :=
  (subConstModN r).size_le

/-! ## `secp256k1` affine point addition circuit (single shared `invModP`) -/

abbrev PointTri := Bool × (Fp × Fp)
abbrev pointTriEnc : PointTri → Bits 513 := prodEnc word (prodEnc fpBits fpBits)

def pointTriple (P : Secp256k1.Subgroup) : PointTri :=
  match P.1 with
  | 0 => (false, (0, 0))
  | .some x y _ => (true, (x, y))

theorem encodeSecpPoint_eq_prodEnc (P : Secp256k1.Subgroup) :
    encodeSecpPoint P = pointTriEnc (pointTriple P) := by
  funext i
  unfold encodeSecpPoint encodeAffinePoint pointTriple pointTriEnc prodEnc
  cases hP : P.1 with
  | zero =>
    dsimp only
    rcases i with ⟨v, hv⟩
    by_cases h0 : v < 1
    · have hv0 : (⟨v, hv⟩ : Fin (1 + (256 + 256))) = Fin.castAdd (256 + 256) ⟨v, h0⟩ := rfl
      rw [hv0, Fin.append_left]; rfl
    · have h1 : (⟨v, hv⟩ : Fin (1 + (256 + 256))) = Fin.natAdd 1 ⟨v - 1, by omega⟩ := by
        ext; dsimp; omega
      rw [h1, Fin.append_right]
      by_cases h2 : v - 1 < 256
      · have h2' : (⟨v - 1, by omega⟩ : Fin (256 + 256)) = Fin.castAdd 256 ⟨v - 1, h2⟩ := rfl
        rw [h2', Fin.append_left]; simp [fpBits, zbits, encodeNat]
      · have h2' : (⟨v - 1, by omega⟩ : Fin (256 + 256)) =
            Fin.natAdd 256 ⟨v - 1 - 256, by omega⟩ := by
          ext; dsimp; omega
        rw [h2', Fin.append_right]; simp [fpBits, zbits, encodeNat]
  | some x y hns =>
    dsimp only
    rcases i with ⟨v, hv⟩
    by_cases h0 : v < 1
    · have hv0 : v = 0 := by omega
      have hcast : (⟨v, hv⟩ : Fin (1 + (256 + 256))) = Fin.castAdd (256 + 256) ⟨v, h0⟩ := rfl
      rw [hcast, Fin.append_left]
      simp [hv0, word]
    · have hvne : v ≠ 0 := by omega
      have h1 : (⟨v, hv⟩ : Fin (1 + (256 + 256))) = Fin.natAdd 1 ⟨v - 1, by omega⟩ := by
        ext; dsimp; omega
      rw [h1, Fin.append_right]
      by_cases h2 : v - 1 < 256
      · have h2' : (⟨v - 1, by omega⟩ : Fin (256 + 256)) = Fin.castAdd 256 ⟨v - 1, h2⟩ := rfl
        rw [h2', Fin.append_left]
        simp only [Fin.val_natAdd, Fin.val_castAdd, fpBits, zbits, encodeNat]
        have hle1 : 1 + (v - 1) ≤ 256 := by omega
        simp [hle1]
      · have h2' : (⟨v - 1, by omega⟩ : Fin (256 + 256)) =
            Fin.natAdd 256 ⟨v - 1 - 256, by omega⟩ := by
          ext; dsimp; omega
        rw [h2', Fin.append_right]
        simp only [Fin.val_natAdd, fpBits, zbits, encodeNat]
        have hnle1 : ¬ (1 + (256 + (v - 1 - 256)) ≤ 256) := by omega
        simp [hnle1]

def ecAddTriSpec (pq : PointTri × PointTri) : PointTri :=
  let (b₁, (x₁, y₁)) := pq.1
  let (b₂, (x₂, y₂)) := pq.2
  let xEq := decide (x₁ = x₂)
  let ySumZero := decide (y₁ + y₂ = 0)
  let x₁Sq := x₁ * x₁
  let threeX₁Sq := (x₁Sq + x₁Sq) + x₁Sq
  let twoY₁ := y₁ + y₁
  let num := if xEq then threeX₁Sq else y₂ - y₁
  let den := if xEq then twoY₁ else x₂ - x₁
  let lam := num * den⁻¹
  let x₃ := (lam * lam - x₁) - x₂
  let y₃ := lam * (x₁ - x₃) - y₁
  let affRes : PointTri := if xEq && ySumZero then (false, (0, 0)) else (true, (x₃, y₃))
  if !b₁ then pq.2 else if !b₂ then pq.1 else affRes

private theorem affCurve_negY_eq (x y : Fp) : Secp256k1.affCurve.negY x y = -y := by
  rw [WeierstrassCurve.Affine.negY]
  change -y - 0 * x - 0 = -y
  ring

private theorem affCurve_addX_eq (x₁ x₂ ℓ : Fp) :
    Secp256k1.affCurve.addX x₁ x₂ ℓ = (ℓ * ℓ - x₁) - x₂ := by
  rw [WeierstrassCurve.Affine.addX]
  change ℓ ^ 2 + 0 * ℓ - 0 - x₁ - x₂ = (ℓ * ℓ - x₁) - x₂
  ring

private theorem affCurve_addY_eq (x₁ x₂ y₁ ℓ : Fp) :
    Secp256k1.affCurve.addY x₁ x₂ y₁ ℓ = ℓ * (x₁ - ((ℓ * ℓ - x₁) - x₂)) - y₁ := by
  rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, affCurve_negY_eq,
    affCurve_addX_eq]
  ring

theorem ecAddTriSpec_correct (P Q : Secp256k1.Subgroup) :
    ecAddTriSpec (pointTriple P, pointTriple Q) = pointTriple (P + Q) := by
  have hval : (P + Q).1 = P.1 + Q.1 := rfl
  unfold pointTriple
  rw [hval]
  cases hP : P.1 with
  | zero =>
    change ecAddTriSpec _ = match (0 : Secp256k1.affCurve.Point) + Q.1 with
      | 0 => (false, 0, 0)
      | .some x y _ => (true, x, y)
    rw [zero_add]
    simp [ecAddTriSpec]
  | some x₁ y₁ h₁ =>
    cases hQ : Q.1 with
    | zero =>
      change ecAddTriSpec _ = match .some x₁ y₁ h₁ + (0 : Secp256k1.affCurve.Point) with
        | 0 => (false, 0, 0)
        | .some x y _ => (true, x, y)
      rw [add_zero]
      simp [ecAddTriSpec]
    | some x₂ y₂ h₂ =>
      by_cases hx : x₁ = x₂
      · by_cases hy : y₁ + y₂ = 0
        · have hyneg : y₁ = Secp256k1.affCurve.negY x₂ y₂ := by
            rw [affCurve_negY_eq]
            linear_combination hy
          rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hx hyneg]
          simp [ecAddTriSpec, hx, hy]
        · have hy_cases := WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.1 h₂.1 hx
          have hy_eq : y₁ = y₂ := by
            rcases hy_cases with h | h
            · exact h
            · rw [affCurve_negY_eq] at h
              exact absurd (by linear_combination h) hy
          subst hx
          subst hy_eq
          have hyneg : y₁ ≠ Secp256k1.affCurve.negY x₁ y₁ := by
            rw [affCurve_negY_eq]
            intro heq
            exact hy (by linear_combination heq)
          rw [WeierstrassCurve.Affine.Point.add_of_Y_ne hyneg]
          have hsl : Secp256k1.affCurve.slope x₁ x₁ y₁ y₁ =
              ((x₁ * x₁ + x₁ * x₁) + x₁ * x₁) * (y₁ + y₁)⁻¹ := by
            rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyneg, affCurve_negY_eq, div_eq_mul_inv]
            change (3 * x₁ ^ 2 + 2 * 0 * x₁ + 0 - 0 * y₁) * (y₁ - -y₁)⁻¹ = _
            congr 1
            · ring
            · congr 1; ring
          simp only [ecAddTriSpec, ↓reduceIte, decide_true, Bool.not_true, Bool.false_eq_true,
            Bool.true_and, decide_eq_false hy]
          rw [affCurve_addX_eq, affCurve_addY_eq, hsl]
      · have hadd := WeierstrassCurve.Affine.Point.add_some (fun hxy => hx hxy.1)
          (h₁ := h₁) (h₂ := h₂)
        rw [hadd]
        have hsl : Secp256k1.affCurve.slope x₁ x₂ y₁ y₂ = (y₂ - y₁) * (x₂ - x₁)⁻¹ := by
          rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
          have h12 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
          have h21 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
          field_simp [h12, h21]
          ring
        simp only [ecAddTriSpec, decide_eq_false hx, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Bool.not_true]
        rw [affCurve_addX_eq, affCurve_addY_eq, hsl]

def tripleFp : Checked fpBits fpBits (fun z : Fp => (z + z) + z) (2 * addBudget 256) :=
  ((((Checked.idB.pair Checked.idB).seq (add fpBound)).pair Checked.idB).seq (add fpBound)).cost
    (by omega)

def ecAddNumDenBudget : ℕ :=
  (eqBitsBudget 256 + ((mulBudget 256 + 2 * addBudget 256) + subBudget 256) + 256 * 4) +
    (eqBitsBudget 256 + (addBudget 256 + subBudget 256) + 256 * 4)

def ecAddLamBudget : ℕ :=
  ecAddNumDenBudget + powBudget 256 256 + mulBudget 256

def ecAddX3Budget : ℕ :=
  mulBudget 256 + subBudget 256 + subBudget 256

def ecAddFinalBudget : ℕ :=
  ((eqBitsBudget 256 + (addBudget 256 + 256 + eqBitsBudget 256) + 1) +
      (513 + (1 + (subBudget 256 + mulBudget 256 + subBudget 256))) + 513 * 4) +
    (1 + 513 * 4) + (1 + 513 * 4)

/-- Explicit concrete gate upper bound for `ecAddCircuit` (`1026 → 513`), sharing one `invModP`. -/
def ecAddBudget : ℕ := ecAddLamBudget + ecAddX3Budget + ecAddFinalBudget

def ecAddInEnc : PointTri × PointTri → Bits 1026 := prodEnc pointTriEnc pointTriEnc

def ecAddLam :
    Checked ecAddInEnc fpBits
      (fun pq : PointTri × PointTri =>
        let xEq := decide (pq.1.2.1 = pq.2.2.1)
        let x₁Sq := pq.1.2.1 * pq.1.2.1
        let num := if xEq then (x₁Sq + x₁Sq) + x₁Sq else pq.2.2.2 - pq.1.2.2
        let den := if xEq then pq.1.2.2 + pq.1.2.2 else pq.2.2.1 - pq.1.2.1
        num * den⁻¹)
      ecAddLamBudget :=
  let getP : Checked ecAddInEnc pointTriEnc (fun pq : PointTri × PointTri => pq.1) 0 := Checked.fst
  let getQ : Checked ecAddInEnc pointTriEnc (fun pq : PointTri × PointTri => pq.2) 0 := Checked.snd
  let getX1 : Checked ecAddInEnc fpBits (fun pq : PointTri × PointTri => pq.1.2.1) 0 :=
    (getP.seq Checked.snd).seq Checked.fst
  let getY1 : Checked ecAddInEnc fpBits (fun pq : PointTri × PointTri => pq.1.2.2) 0 :=
    (getP.seq Checked.snd).seq Checked.snd
  let getX2 : Checked ecAddInEnc fpBits (fun pq : PointTri × PointTri => pq.2.2.1) 0 :=
    (getQ.seq Checked.snd).seq Checked.fst
  let getY2 : Checked ecAddInEnc fpBits (fun pq : PointTri × PointTri => pq.2.2.2) 0 :=
    (getQ.seq Checked.snd).seq Checked.snd
  let cXEq : Checked ecAddInEnc word (fun pq => decide (pq.1.2.1 = pq.2.2.1)) (eqBitsBudget 256) :=
    (getX1.pair getX2).seq eqFp
  let cThreeX1Sq := ((getX1.pair getX1).seq (mul fpBound)).seq tripleFp
  let cTwoY1 := (getY1.pair getY1).seq (add fpBound)
  let cY2SubY1 := (getY2.pair getY1).seq (sub fpBound)
  let cX2SubX1 := (getX2.pair getX1).seq (sub fpBound)
  let cNum := Checked.select cXEq cThreeX1Sq cY2SubY1
  let cDen := Checked.select cXEq cTwoY1 cX2SubX1
  (((cNum.pair (cDen.seq invP)).seq (mul fpBound)).spec (fun _ => rfl)).cost
    (by unfold ecAddLamBudget ecAddNumDenBudget; omega)

def ecAddX3 :
    Checked (prodEnc fpBits ecAddInEnc) fpBits
      (fun s : Fp × (PointTri × PointTri) => (s.1 * s.1 - s.2.1.2.1) - s.2.2.2.1)
      ecAddX3Budget :=
  let s1Lam : Checked (prodEnc fpBits ecAddInEnc) fpBits
      (fun s : Fp × (PointTri × PointTri) => s.1) 0 := Checked.fst
  let s1In : Checked (prodEnc fpBits ecAddInEnc) ecAddInEnc
      (fun s : Fp × (PointTri × PointTri) => s.2) 0 := Checked.snd
  let s1X1 : Checked (prodEnc fpBits ecAddInEnc) fpBits
      (fun s : Fp × (PointTri × PointTri) => s.2.1.2.1) 0 :=
    ((s1In.seq Checked.fst).seq Checked.snd).seq Checked.fst
  let s1X2 : Checked (prodEnc fpBits ecAddInEnc) fpBits
      (fun s : Fp × (PointTri × PointTri) => s.2.2.2.1) 0 :=
    ((s1In.seq Checked.snd).seq Checked.snd).seq Checked.fst
  (((((s1Lam.pair s1Lam).seq (mul fpBound)).pair s1X1).seq (sub fpBound)
      |>.pair s1X2).seq (sub fpBound)).cost
    (Nat.le_of_eq (by simp only [ecAddX3Budget, Nat.zero_add, Nat.add_zero]))

def ecAddFinal :
    Checked (prodEnc fpBits (prodEnc fpBits ecAddInEnc)) pointTriEnc
      (fun s : Fp × (Fp × (PointTri × PointTri)) =>
        let x₃ := s.1
        let lam := s.2.1
        let pq := s.2.2
        let y₃ := lam * (pq.1.2.1 - x₃) - pq.1.2.2
        let affRes : PointTri :=
          if decide (pq.1.2.1 = pq.2.2.1) && decide (pq.1.2.2 + pq.2.2.2 = 0)
          then (false, (0, 0))
          else (true, (x₃, y₃))
        if !pq.1.1 then pq.2 else if !pq.2.1 then pq.1 else affRes)
      ecAddFinalBudget :=
  let s2Enc := prodEnc fpBits (prodEnc fpBits ecAddInEnc)
  let s2X3 : Checked s2Enc fpBits (fun s : Fp × (Fp × (PointTri × PointTri)) => s.1) 0 :=
    Checked.fst
  let s2Lam : Checked s2Enc fpBits (fun s : Fp × (Fp × (PointTri × PointTri)) => s.2.1) 0 :=
    Checked.snd.seq Checked.fst
  let s2In : Checked s2Enc ecAddInEnc (fun s : Fp × (Fp × (PointTri × PointTri)) => s.2.2) 0 :=
    Checked.snd.seq Checked.snd
  let s2P := s2In.seq Checked.fst
  let s2Q := s2In.seq Checked.snd
  let s2B1 := s2P.seq Checked.fst
  let s2B2 := s2Q.seq Checked.fst
  let s2X1 := (s2P.seq Checked.snd).seq Checked.fst
  let s2Y1 := (s2P.seq Checked.snd).seq Checked.snd
  let s2X2 := (s2Q.seq Checked.snd).seq Checked.fst
  let s2Y2 := (s2Q.seq Checked.snd).seq Checked.snd
  let cY3 :=
    (((s2Lam.pair ((s2X1.pair s2X3).seq (sub fpBound))).seq (mul fpBound)).pair s2Y1).seq
      (sub fpBound)
  let cXEq2 := (s2X1.pair s2X2).seq eqFp
  let cYSumZero :=
    (((s2Y1.pair s2Y2).seq (add fpBound)).pair (Checked.const fpBits 0)).seq eqFp
  let cIsInf := (cXEq2.pair cYSumZero).seq bitAnd
  let cAffPoint : Checked s2Enc pointTriEnc _ _ :=
    (Checked.const word true).pair (s2X3.pair cY3)
  let cAffRes := Checked.select cIsInf (Checked.const pointTriEnc (false, (0, 0))) cAffPoint
  let cNotB2 := Checked.select (s2B2.seq bitNot) s2P cAffRes
  ((Checked.select (s2B1.seq bitNot) s2Q cNotB2).spec (fun _ => rfl)).cost
    (by unfold ecAddFinalBudget; omega)

def ecAddTri :
    Checked ecAddInEnc pointTriEnc ecAddTriSpec ecAddBudget :=
  ((ecAddLam.keep.seq (ecAddX3.keep.seq ecAddFinal)).spec (fun _ => rfl)).cost
    (Nat.le_of_eq (by simp only [ecAddBudget]; ac_rfl))

def ecAdd :
    Checked (prodEnc encodeSecpPoint encodeSecpPoint) encodeSecpPoint
      (fun pq : Secp256k1.Subgroup × Secp256k1.Subgroup => pq.1 + pq.2) ecAddBudget :=
  ⟨ecAddTri.circuit, fun pq => by
    have h1 : prodEnc encodeSecpPoint encodeSecpPoint pq =
        ecAddInEnc (pointTriple pq.1, pointTriple pq.2) := by
      simp only [prodEnc, ecAddInEnc, encodeSecpPoint_eq_prodEnc]
    rw [h1, ecAddTri.eval_eq, ecAddTriSpec_correct, encodeSecpPoint_eq_prodEnc], ecAddTri.size_le⟩

/-- Gate upper bound for adding a hardcoded constant point `R : Secp256k1.Subgroup`. -/
def ecAddConstBudget : ℕ := 513 + ecAddBudget

def ecAddConst (R : Secp256k1.Subgroup) :
    Checked encodeSecpPoint encodeSecpPoint (fun P => P + R) ecAddConstBudget :=
  ((Checked.idB.pair (Checked.const encodeSecpPoint R)).seq ecAdd).cost
    (by simp only [ecAddConstBudget]; omega)

/-- Verified `secp256k1` affine point addition circuit (`1026 → 513`). -/
def ecAddCircuit : BoolCircuit 1026 513 := ecAdd.circuit

/-- Verified `secp256k1` constant-shift point addition circuit (`513 → 513`). -/
def ecAddConstCircuit (R : Secp256k1.Subgroup) : BoolCircuit 513 513 := (ecAddConst R).circuit

theorem ecAddCircuit_eval (P Q : Secp256k1.Subgroup) :
    evalBool ecAddCircuit (Fin.append (encodeSecpPoint P) (encodeSecpPoint Q)) =
      encodeSecpPoint (P + Q) :=
  ecAdd.eval_eq (P, Q)

theorem ecAddCircuit_size_le : ecAddCircuit.size ≤ ecAddBudget :=
  ecAdd.size_le

theorem ecAddConstCircuit_eval (R P : Secp256k1.Subgroup) :
    evalBool (ecAddConstCircuit R) (encodeSecpPoint P) = encodeSecpPoint (P + R) :=
  (ecAddConst R).eval_eq P

theorem ecAddConstCircuit_size_le (R : Secp256k1.Subgroup) :
    (ecAddConstCircuit R).size ≤ ecAddConstBudget :=
  (ecAddConst R).size_le

/-! ## Fixed-base scalar multiplication circuit (`256 → 513`) -/

theorem zmod_natCast_smul (k : ℕ) (P : Secp256k1.Subgroup) :
    (k : ZMod n) • P = k • P := by
  rw [Secp256k1.zmod_smul_def, ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod k n]
  rw [add_nsmul, mul_nsmul', Secp256k1.n_nsmul_subgroup, zero_add]

def condAddConstBudget : ℕ := ecAddConstBudget + 513 * 4

def condAddConst (P : Secp256k1.Subgroup) :
    Checked (prodEnc word encodeSecpPoint) encodeSecpPoint
      (fun x => if x.1 then x.2 + P else x.2) condAddConstBudget :=
  (Checked.select Checked.fst (Checked.snd.seq (ecAddConst P)) Checked.snd).cost
    (by unfold condAddConstBudget; omega)

def scalarMulBudget (r : ℕ) : ℕ := 513 + r * condAddConstBudget

noncomputable def scalarMulGRaw (r : ℕ) (P : Secp256k1.Subgroup) :
    Checked (raw r) encodeSecpPoint (fun bits : Bits r => decodeNat bits • P)
      (scalarMulBudget r) :=
  match r with
  | 0 =>
    ((Checked.const (a := raw 0) encodeSecpPoint 0).spec
      (g := fun bits : Bits 0 => decodeNat bits • P) (fun bits => by
        simp [decodeNat])).cost (by simp [scalarMulBudget])
  | r + 1 =>
    let recur := (bitTail (w := r)).seq (scalarMulGRaw r (P + P))
    (((bitHead (w := r)).pair recur).seq (condAddConst P)).spec (fun bits => by
      change (if bits 0 then decodeNat (bits ∘ Fin.succ) • (P + P) + P
        else decodeNat (bits ∘ Fin.succ) • (P + P)) = decodeNat bits • P
      rw [decode_cons bits]
      change _ = (bn (bits 0) + 2 * decodeNat (bits ∘ Fin.succ)) • P
      rw [add_nsmul, mul_nsmul', two_nsmul]
      cases bits 0
      · simp [bn]
      · simp [bn, add_comm])
    |>.cost (by simp only [scalarMulBudget, Nat.succ_mul]; omega)

/-- Explicit concrete gate upper bound for `scalarMulGCircuit` (`256 → 513`). -/
def scalarMulGBudget : ℕ := scalarMulBudget 256

noncomputable def scalarMulG :
    Checked (raw 256) encodeSecpPoint
      (fun bits : Bits 256 => (decodeNat bits : ZMod n) • gen) scalarMulGBudget :=
  (scalarMulGRaw 256 gen).spec fun bits => (zmod_natCast_smul (decodeNat bits) gen).symm

/-- Verified fixed-base scalar multiplication circuit (`256 → 513`), using 256 conditional
`ecAddConst (2^b • gen)` steps in `CircuitDefs.encodeNat` bit order. -/
noncomputable def scalarMulGCircuit : BoolCircuit 256 513 := scalarMulG.circuit

theorem scalarMulGCircuit_eval (bits : Fin 256 → Bool) :
    evalBool scalarMulGCircuit bits = encodeSecpPoint ((decodeNat bits : ZMod n) • gen) :=
  scalarMulG.eval_eq bits

theorem scalarMulGCircuit_size_le : scalarMulGCircuit.size ≤ scalarMulGBudget :=
  scalarMulG.size_le

/-! ## Discrete-log verification circuit (`769 → 1`) -/

/-- Explicit concrete gate upper bound for `secpVerifyCircuit` (`769 → 1`). -/
def secpVerifyBudget : ℕ := scalarMulGBudget + eqBitsBudget 513

noncomputable def scalarMulGBuilt :
    Built 256 513 (fun bits : Bits 256 => encodeSecpPoint ((decodeNat bits : ZMod n) • gen))
      scalarMulGBudget :=
  ⟨scalarMulGCircuit, scalarMulGCircuit_eval, scalarMulGCircuit_size_le⟩

noncomputable def secpVerifyBuilt :
    Built (513 + 256) 1
      (fun x : Bits (513 + 256) =>
        word (decide (encodeSecpPoint ((decodeNat (right x) : ZMod n) • gen) = left x)))
      secpVerifyBudget :=
  ((((drop (a := 513) (b := 256)).seq scalarMulGBuilt).pair (take (a := 513) (b := 256))).seq
    (eqBits 513)).spec (fun x => by
      simp only [left_append, right_append])
    |>.budget (by unfold secpVerifyBudget; omega)

/-- Verified discrete-log checker circuit (`769 → 1`) checking
`encodeSecpPoint ((decodeNat kBits : ZMod n) • gen) = qBits`. -/
noncomputable def secpVerifyCircuit : BoolCircuit 769 1 := secpVerifyBuilt.circuit

theorem secpVerifyCircuit_eval_bits (qBits : Fin 513 → Bool) (kBits : Fin 256 → Bool) :
    evalBool secpVerifyCircuit (Fin.append qBits kBits) 0 =
      decide (encodeSecpPoint ((decodeNat kBits : ZMod n) • gen) = qBits) := by
  have h := congrFun (secpVerifyBuilt.eval_eq (Fin.append qBits kBits)) 0
  simpa only [secpVerifyCircuit, left_append, right_append, word] using h

theorem secpVerifyCircuit_eval (Q : Secp256k1.Subgroup) (kBits : Fin 256 → Bool) :
    evalBool secpVerifyCircuit (Fin.append (encodeSecpPoint Q) kBits) 0 =
      decide ((decodeNat kBits : ZMod n) • gen = Q) := by
  rw [secpVerifyCircuit_eval_bits]
  exact decide_eq_decide.mpr encodeSecpPoint_injective.eq_iff

theorem secpVerifyCircuit_size_le : secpVerifyCircuit.size ≤ secpVerifyBudget :=
  secpVerifyBuilt.size_le

noncomputable def secpVerify :
    Checked (prodEnc encodeSecpPoint scalarBits) word
      (fun x : Secp256k1.Subgroup × ZMod n => decide (x.2 • gen = x.1)) secpVerifyBudget :=
  ⟨secpVerifyCircuit, fun x => by
    funext i
    fin_cases i
    change evalBool secpVerifyCircuit (Fin.append (encodeSecpPoint x.1) (scalarBits x.2)) 0 =
      decide (x.2 • gen = x.1)
    rw [secpVerifyCircuit_eval, decode_zbits scalarBound, ZMod.natCast_zmod_val],
    secpVerifyCircuit_size_le⟩

/-! ## Constructive `k`-shift & `256`-shift Adleman derandomization circuits -/

def oracleChecked (C : BoolCircuit 513 256) :
    Checked encodeSecpPoint (raw 256)
      (fun Q : Secp256k1.Subgroup => evalBool C (encodeSecpPoint Q)) C.size :=
  ⟨C, fun _ => rfl, Nat.le_refl _⟩

noncomputable def shiftedCand (C : BoolCircuit 513 256) (r : ZMod n) :
    Checked encodeSecpPoint scalarBits (fun Q => shiftedSolve C Q r)
      (C.size + (ecAddConstBudget + subModNBudget)) :=
  (((ecAddConst (r • gen)).seq (oracleChecked C)).seq (subConstModN r)).spec
    (fun _ => rfl) |>.cost (by omega)

def singleBranchOverhead : ℕ := ecAddConstBudget + subModNBudget + secpVerifyBudget

noncomputable def shiftedBranch (C : BoolCircuit 513 256) (r : ZMod n) :
    Checked encodeSecpPoint (prodEnc word scalarBits)
      (fun Q => (decide (shiftedSolve C Q r • gen = Q), shiftedSolve C Q r))
      (C.size + singleBranchOverhead) :=
  ((shiftedCand C r).keep.seq
    ((((Checked.snd (a := scalarBits) (b := encodeSecpPoint)).pair Checked.fst).seq secpVerify).pair
      Checked.fst)).cost (by simp only [singleBranchOverhead]; omega)

def mergeBranchBudget : ℕ := 257 * 4

def mergeBranch :
    Checked (prodEnc (prodEnc word scalarBits) (prodEnc word scalarBits))
      (prodEnc word scalarBits)
      (fun q => if q.1.1 then q.1 else q.2) mergeBranchBudget :=
  (((Checked.fst.seq Checked.fst).pair (Checked.fst.pair Checked.snd)).seq
    (Checked.choose (a := prodEnc word scalarBits))).cost
    (by simp only [mergeBranchBudget]; omega)

/-- Per-shift additive gate overhead (constant shift add, `subModN`, verification, and mux). -/
def branchOverhead : ℕ := singleBranchOverhead + mergeBranchBudget

/-- Base additive gate overhead for the empty fallback register (`false, 0`). -/
def muxOverhead : ℕ := 257

/-- Total concrete additive gate overhead for the `256`-shift Adleman exact circuit. -/
def adlemanOverhead : ℕ := 256 * branchOverhead + muxOverhead

def adlemanLoopSpec (C : BoolCircuit 513 256) :
    (k : ℕ) → (Fin k → ZMod n) → Secp256k1.Subgroup → Bool × ZMod n
  | 0, _, _ => (false, 0)
  | k + 1, rs, Q =>
    let cand := shiftedSolve C Q (rs 0)
    if decide (cand • gen = Q) then (true, cand)
    else adlemanLoopSpec C k (rs ∘ Fin.succ) Q

noncomputable def adlemanLoop (C : BoolCircuit 513 256) :
    (k : ℕ) → (rs : Fin k → ZMod n) →
    Checked encodeSecpPoint (prodEnc word scalarBits) (adlemanLoopSpec C k rs)
      (k * C.size + k * branchOverhead + muxOverhead)
  | 0, _ =>
    (Checked.const (a := encodeSecpPoint) (prodEnc word scalarBits) (false, (0 : ZMod n))).cost
      (by simp [muxOverhead])
  | k + 1, rs =>
    (((shiftedBranch C (rs 0)).pair (adlemanLoop C k (rs ∘ Fin.succ))).seq mergeBranch).spec
      (fun Q => by
        simp only [adlemanLoopSpec]
        by_cases h : shiftedSolve C Q (rs 0) • gen = Q
        · simp [h]
        · simp [h])
      |>.cost (by
        simp only [branchOverhead, Nat.succ_mul]
        omega)

/-- Constructive `k`-shift verified Adleman derandomization circuit (`513 → 256`). -/
noncomputable def adlemanKCircuit (C : BoolCircuit 513 256) (k : ℕ) (rs : Fin k → ZMod n) :
    BoolCircuit 513 256 :=
  ((adlemanLoop C k rs).seq Checked.snd).circuit

/-- Constructive `256`-shift verified Adleman derandomization circuit (`513 → 256`). -/
noncomputable def adlemanExactCircuit (C : BoolCircuit 513 256) (rs : Fin 256 → ZMod n) :
    BoolCircuit 513 256 :=
  adlemanKCircuit C 256 rs

/-! ## Explicit concrete gate-count evaluations & power-of-2 upper bounds -/

theorem addModPBudget_eq : addModPBudget = 7696 := by decide
theorem subModPBudget_eq : subModPBudget = 11281 := by decide
theorem mulModPBudget_eq : mulModPBudget = 4268288 := by decide
theorem invModPBudget_eq : invModPBudget = 2185363712 := by decide
theorem subModNBudget_eq : subModNBudget = 16161 := by decide

theorem ecAddBudget_eq : ecAddBudget = 2202550459 := by decide
theorem ecAddBudget_lt : ecAddBudget < 2 ^ 32 := by decide

theorem scalarMulGBudget_eq : scalarMulGBudget = 563853574657 := by decide
theorem scalarMulGBudget_lt : scalarMulGBudget < 2 ^ 40 := by decide

theorem secpVerifyBudget_eq : secpVerifyBudget = 563853577736 := by decide
theorem secpVerifyBudget_lt : secpVerifyBudget < 2 ^ 40 := by decide

theorem branchOverhead_eq : branchOverhead = 566056145897 := by decide
theorem branchOverhead_lt : branchOverhead < 2 ^ 40 := by decide

theorem muxOverhead_eq : muxOverhead = 257 := rfl

theorem adlemanOverhead_eq : adlemanOverhead = 144910373349889 := by decide
theorem adlemanOverhead_lt : adlemanOverhead < 2 ^ 48 := by decide

theorem ecAddCircuit_size_lt : ecAddCircuit.size < 2 ^ 32 :=
  lt_of_le_of_lt ecAddCircuit_size_le ecAddBudget_lt

theorem scalarMulGCircuit_size_lt : scalarMulGCircuit.size < 2 ^ 40 :=
  lt_of_le_of_lt scalarMulGCircuit_size_le scalarMulGBudget_lt

theorem secpVerifyCircuit_size_lt : secpVerifyCircuit.size < 2 ^ 40 :=
  lt_of_le_of_lt secpVerifyCircuit_size_le secpVerifyBudget_lt

/-! ## Main headline theorems: constructive `50% → 100%` Adleman derandomization -/

theorem adlemanKCircuit_size_le (C : BoolCircuit 513 256) (k : ℕ) (rs : Fin k → ZMod n) :
    (adlemanKCircuit C k rs).size ≤ k * C.size + k * branchOverhead + muxOverhead :=
  ((adlemanLoop C k rs).seq Checked.snd).size_le

theorem adlemanExactCircuit_size_le (C : BoolCircuit 513 256) (rs : Fin 256 → ZMod n) :
    (adlemanExactCircuit C rs).size ≤ 256 * C.size + adlemanOverhead := by
  simpa only [adlemanExactCircuit, adlemanOverhead, Nat.add_assoc] using
    adlemanKCircuit_size_le C 256 rs

private theorem adlemanLoopSpec_sound (C : BoolCircuit 513 256) :
    ∀ (k : ℕ) (rs : Fin k → ZMod n) (Q : Secp256k1.Subgroup),
      (adlemanLoopSpec C k rs Q).1 = true → (adlemanLoopSpec C k rs Q).2 • gen = Q
  | 0, _, _, h => by simp [adlemanLoopSpec] at h
  | k + 1, rs, Q, h => by
    simp only [adlemanLoopSpec] at h ⊢
    by_cases h0 : shiftedSolve C Q (rs 0) • gen = Q
    · simp [h0]
    · simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact adlemanLoopSpec_sound C k (rs ∘ Fin.succ) Q h

private theorem adlemanLoopSpec_complete (C : BoolCircuit 513 256) :
    ∀ (k : ℕ) (rs : Fin k → ZMod n) (Q : Secp256k1.Subgroup),
      (∃ i : Fin k, shiftedSolve C Q (rs i) • gen = Q) →
        (adlemanLoopSpec C k rs Q).1 = true
  | 0, _, _, ⟨i, _⟩ => i.elim0
  | k + 1, rs, Q, ⟨i, hi⟩ => by
    simp only [adlemanLoopSpec]
    by_cases h0 : shiftedSolve C Q (rs 0) • gen = Q
    · simp [h0]
    · simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte]
      refine Fin.cases ?_ (fun j => ?_) i hi
      · intro hzero
        exact absurd hzero h0
      · intro hj
        exact adlemanLoopSpec_complete C k (rs ∘ Fin.succ) Q ⟨j, hj⟩

/-- Whenever `rs : Fin k → ZMod n` covers every key `x : ZMod n`, `adlemanKCircuit C k rs`
solves `secp256k1` ECDLP on **100%** of keys. -/
theorem adlemanKCircuit_solves_of_covering (C : BoolCircuit 513 256) (k : ℕ) (rs : Fin k → ZMod n)
    (hcov : ∀ x : ZMod n, ∃ i : Fin k, shiftedSolve C (x • gen) (rs i) = x) :
    SolvesSecpExact (adlemanKCircuit C k rs) := by
  intro x
  unfold solvesSecpAt
  have heval : evalBool (adlemanKCircuit C k rs) (encodeSecpPoint (x • gen)) =
      scalarBits (adlemanLoopSpec C k rs (x • gen)).2 :=
    ((adlemanLoop C k rs).seq Checked.snd).eval_eq (x • gen)
  rw [heval, decode_zbits scalarBound, ZMod.natCast_zmod_val]
  obtain ⟨i, hi⟩ := hcov x
  have hok : (adlemanLoopSpec C k rs (x • gen)).1 = true :=
    adlemanLoopSpec_complete C k rs (x • gen) ⟨i, by rw [hi]⟩
  have hsmul : (adlemanLoopSpec C k rs (x • gen)).2 • gen = x • gen :=
    adlemanLoopSpec_sound C k rs (x • gen) hok
  exact Secp256k1.smul_gen_bijective.1 hsmul

theorem adlemanExactCircuit_solves (C : BoolCircuit 513 256) (rs : Fin 256 → ZMod n)
    (hcov : ∀ x : ZMod n, ∃ i : Fin 256, shiftedSolve C (x • gen) (rs i) = x) :
    SolvesSecpExact (adlemanExactCircuit C rs) :=
  adlemanKCircuit_solves_of_covering C 256 rs hcov

/-- **Constructive `50% → 100%` Adleman Derandomization on `Cslib` `BoolCircuit`:**
Any `50%`-accurate `secp256k1` solver `C : BoolCircuit 513 256` compiles constructively into an
exact (`100%`-accurate) `BoolCircuit 513 256` of size at most `256 * C.size + adlemanOverhead`
(with `adlemanOverhead = 144,910,373,349,889 < 2^48`). -/
theorem secp256k1_adleman_exact_circuit (C : BoolCircuit 513 256)
    (h : SolvesSecpWithProb C 1 2) :
    ∃ C' : BoolCircuit 513 256, SolvesSecpExact C' ∧ C'.size ≤ 256 * C.size + adlemanOverhead := by
  obtain ⟨rs, hrs⟩ := secp256k1_adleman_derandomization C h
  exact ⟨adlemanExactCircuit C rs, adlemanExactCircuit_solves C rs hrs,
    adlemanExactCircuit_size_le C rs⟩

/-- **Threshold-Parameterized Constructive Adleman Circuit:**
Whenever `k` shifts drive the per-key failure count below `n ^ k / n`, `C` compiles into an
exact `BoolCircuit 513 256` of size at most `k * C.size + k * branchOverhead + muxOverhead`. -/
theorem secp256k1_adleman_exact_circuit_of_threshold (C : BoolCircuit 513 256) (k : ℕ)
    (hthresh : n * (n - secpSuccessCount C) ^ k < n ^ k) :
    ∃ C' : BoolCircuit 513 256,
      SolvesSecpExact C' ∧ C'.size ≤ k * C.size + k * branchOverhead + muxOverhead := by
  obtain ⟨rs, hrs⟩ := secp256k1_adleman_of_threshold C k hthresh
  exact ⟨adlemanKCircuit C k rs, adlemanKCircuit_solves_of_covering C k rs hrs,
    adlemanKCircuit_size_le C k rs⟩

/-- **General-Probability Constructive Adleman Circuit:**
For any `SolvesSecpWithProb C pNum pDen` with `0 < pNum` and any shift count `k` satisfying
`n * (pDen - pNum) ^ k < pDen ^ k`, there exists an exact `BoolCircuit 513 256` of size at most
`k * C.size + k * branchOverhead + muxOverhead`. -/
theorem secp256k1_adleman_exact_circuit_of_prob (C : BoolCircuit 513 256)
    (pNum pDen k : ℕ) (hp : 0 < pNum)
    (hC : SolvesSecpWithProb C pNum pDen)
    (hk : n * (pDen - pNum) ^ k < pDen ^ k) :
    ∃ C' : BoolCircuit 513 256,
      SolvesSecpExact C' ∧ C'.size ≤ k * C.size + k * branchOverhead + muxOverhead := by
  apply secp256k1_adleman_exact_circuit_of_threshold C k
  have hs_le : secpSuccessCount C ≤ n := by
    unfold secpSuccessCount
    calc (secpSuccessSet C).card ≤ (Finset.univ : Finset (ZMod n)).card := Finset.card_le_univ _
      _ = n := by rw [Finset.card_univ, ZMod.card]
  have hmul_le : pDen * (n - secpSuccessCount C) ≤ (pDen - pNum) * n := by
    unfold SolvesSecpWithProb at hC
    have hp_le : pNum ≤ pDen := by
      by_contra hlt
      have hgt : pDen < pNum := Nat.lt_of_not_ge hlt
      have hn_pos : 0 < n := Secp256k1.n_prime.pos
      have _ := hp
      have h1 : pDen * secpSuccessCount C ≤ pDen * n := Nat.mul_le_mul_left pDen hs_le
      have h2 : pDen * n < pNum * n := Nat.mul_lt_mul_of_pos_right hgt hn_pos
      omega
    have hsub1 : pDen * (n - secpSuccessCount C) = pDen * n - pDen * secpSuccessCount C :=
      Nat.mul_sub_left_distrib pDen n (secpSuccessCount C)
    have hsub2 : (pDen - pNum) * n = pDen * n - pNum * n :=
      Nat.mul_sub_right_distrib pDen pNum n
    rw [hsub1, hsub2]
    exact Nat.sub_le_sub_left hC (pDen * n)
  have hpow : pDen ^ k * (n - secpSuccessCount C) ^ k ≤ (pDen - pNum) ^ k * n ^ k := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left hmul_le k
  have hn_pow_pos : 0 < n ^ k := Nat.pow_pos Secp256k1.n_prime.pos
  have hstrict : pDen ^ k * (n * (n - secpSuccessCount C) ^ k) < pDen ^ k * n ^ k := by
    calc pDen ^ k * (n * (n - secpSuccessCount C) ^ k)
        = n * (pDen ^ k * (n - secpSuccessCount C) ^ k) := by ring
      _ ≤ n * ((pDen - pNum) ^ k * n ^ k) := Nat.mul_le_mul_left n hpow
      _ = (n * (pDen - pNum) ^ k) * n ^ k := by ring
      _ < pDen ^ k * n ^ k := Nat.mul_lt_mul_of_pos_right hk hn_pow_pos
  exact Nat.lt_of_mul_lt_mul_left hstrict

private theorem pow_succ_ge_linear (m : ℕ) :
    ∀ k : ℕ, 1 ≤ k → m ^ k + k * m ^ (k - 1) ≤ (m + 1) ^ k
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := pow_succ_ge_linear m (k + 1) (by omega)
    have h1 : (m + 1) * (m ^ (k + 1) + (k + 1) * m ^ k) ≤ (m + 1) * (m + 1) ^ (k + 1) :=
      Nat.mul_le_mul_left (m + 1) ih
    have hexp : (m + 1) * (m ^ (k + 1) + (k + 1) * m ^ k) =
        m ^ (k + 2) + (k + 2) * m ^ (k + 1) + (k + 1) * m ^ k := by
      ring
    calc m ^ (k + 2) + (k + 2) * m ^ (k + 1)
        ≤ (m + 1) * (m ^ (k + 1) + (k + 1) * m ^ k) := by omega
      _ ≤ (m + 1) * (m + 1) ^ (k + 1) := h1
      _ = (m + 1) ^ (k + 2) := by ring

private theorem two_mul_pred_pow_le (d : ℕ) (hd : 1 ≤ d) : 2 * (d - 1) ^ d ≤ d ^ d := by
  rcases d with _ | m
  · omega
  · cases m with
    | zero => decide
    | succ m =>
      have hlin := pow_succ_ge_linear (m + 1) (m + 1) (by omega)
      have h2m : 2 * (m + 1) ^ (m + 1) ≤ (m + 2) ^ (m + 1) := by
        have heq : (m + 1) ^ (m + 1) + (m + 1) * (m + 1) ^ m = 2 * (m + 1) ^ (m + 1) := by
          ring
        simpa only [Nat.add_sub_cancel, heq] using hlin
      calc 2 * (m + 1) ^ (m + 2)
          = (m + 1) * (2 * (m + 1) ^ (m + 1)) := by ring
        _ ≤ (m + 2) * (2 * (m + 1) ^ (m + 1)) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ (m + 2) * (m + 2) ^ (m + 1) := Nat.mul_le_mul_left _ h2m
        _ = (m + 2) ^ (m + 2) := by ring

/-- **Automatic-`k` General-Probability Adleman Circuit:**
Any circuit solving `secp256k1` with any positive probability `pNum / pDen` (`0 < pNum`)
derandomizes constructively in `k = 256 * pDen` shifts into a `100%`-exact circuit. -/
theorem secp256k1_adleman_exact_circuit_of_any_prob (C : BoolCircuit 513 256)
    (pNum pDen : ℕ) (hp : 0 < pNum) (hC : SolvesSecpWithProb C pNum pDen) :
    ∃ C' : BoolCircuit 513 256,
      SolvesSecpExact C' ∧
        C'.size ≤ (256 * pDen) * C.size + (256 * pDen) * branchOverhead + muxOverhead := by
  have hpDen : 1 ≤ pDen := by
    unfold SolvesSecpWithProb at hC
    have hn_pos : 0 < n := Secp256k1.n_prime.pos
    have hpos : 0 < pNum * n := Nat.mul_pos hp hn_pos
    rcases pDen with _ | d
    · simp at hC; omega
    · omega
  apply secp256k1_adleman_exact_circuit_of_prob C pNum pDen (256 * pDen) hp hC
  by_cases h0 : pDen - pNum = 0
  · rw [h0, zero_pow (by omega), mul_zero]
    exact Nat.pow_pos (by omega)
  · have hpow : 2 ^ 256 * (pDen - pNum) ^ (256 * pDen) ≤ pDen ^ (256 * pDen) := by
      calc 2 ^ 256 * (pDen - pNum) ^ (256 * pDen)
          ≤ 2 ^ 256 * (pDen - 1) ^ (256 * pDen) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ = 2 ^ 256 * ((pDen - 1) ^ pDen) ^ 256 := by rw [mul_comm 256 pDen, pow_mul]
        _ = (2 * (pDen - 1) ^ pDen) ^ 256 := (mul_pow 2 _ 256).symm
        _ ≤ (pDen ^ pDen) ^ 256 := Nat.pow_le_pow_left (two_mul_pred_pow_le pDen hpDen) 256
        _ = pDen ^ (256 * pDen) := by rw [← pow_mul, mul_comm pDen 256]
    exact lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right scalarBound (Nat.pow_pos (by omega))) hpow

/-! ## Contrapositive circuit-floor transfers (`100%` exact floor `→` `50%` / `pNum/pDen` floor) -/

/-- Exact worst-case `secp256k1` non-uniform circuit floor: every exact (`100%`) De Morgan
Boolean circuit solving `secp256k1` ECDLP has at least `B` gates. -/
def ConcreteSecp256k1ExactCircuitFloor (B : ℕ) : Prop :=
  ∀ C : BoolCircuit 513 256, SolvesSecpExact C → B ≤ C.size

/-- **Contrapositive Exact-to-Average Floor Transfer:**
Any exact circuit lower bound of `256 * S + adlemanOverhead` automatically establishes
`ConcreteSecp256k1CircuitFloor S` (ruling out every `50%`-accurate `BoolCircuit 513 256` of size `< S`). -/
theorem exactFloor_implies_halfFloor (S : ℕ)
    (hFloor : ConcreteSecp256k1ExactCircuitFloor (256 * S + adlemanOverhead)) :
    ConcreteSecp256k1CircuitFloor S := by
  intro C hC
  obtain ⟨C', hExact, hSize⟩ := secp256k1_adleman_exact_circuit C hC
  have hge := hFloor C' hExact
  omega

theorem exactFloor_rules_out_small_half (S : ℕ)
    (hFloor : ConcreteSecp256k1ExactCircuitFloor (256 * S + adlemanOverhead))
    (C : BoolCircuit 513 256) (hC : SolvesSecpWithProb C 1 2) :
    ¬ C.size < S :=
  Nat.not_lt.mpr (exactFloor_implies_halfFloor S hFloor C hC)

/-- **Contrapositive `ConcreteSecp256k1CircuitFloor` Corollary:**
Any `ConcreteSecp256k1CircuitFloor (256 * S + adlemanOverhead)` in particular implies the exact
floor of size `256 * S + adlemanOverhead` and hence rules out every `50%`-accurate
`BoolCircuit 513 256` of size `< S`. (The stronger, non-trivial direction is
`exactFloor_implies_halfFloor`, transferring an exact `100%` floor to a `50%` floor.) -/
theorem concreteFloor_adleman_rules_out_small_half (S : ℕ)
    (hFloor : ConcreteSecp256k1CircuitFloor (256 * S + adlemanOverhead))
    (C : BoolCircuit 513 256) (hC : SolvesSecpWithProb C 1 2) :
    ¬ C.size < S :=
  exactFloor_rules_out_small_half S (fun C' hExact => hFloor C' hExact.withHalfProb) C hC

/-- **General-Probability Contrapositive Floor Transfer:**
Any exact floor of `k * S + k * branchOverhead + muxOverhead` (with `n * (pDen - pNum) ^ k < pDen ^ k`
and `0 < pNum`) rules out every `(pNum / pDen)`-accurate `BoolCircuit 513 256` of size `< S`. -/
theorem exactFloor_rules_out_small_prob (S pNum pDen k : ℕ) (hp : 0 < pNum) (hkpos : 0 < k)
    (hk : n * (pDen - pNum) ^ k < pDen ^ k)
    (hFloor : ConcreteSecp256k1ExactCircuitFloor (k * S + k * branchOverhead + muxOverhead))
    (C : BoolCircuit 513 256) (hC : SolvesSecpWithProb C pNum pDen) :
    ¬ C.size < S := by
  obtain ⟨C', hExact, hSize⟩ := secp256k1_adleman_exact_circuit_of_prob C pNum pDen k hp hC hk
  have hge := hFloor C' hExact
  have hmul : k * S ≤ k * C.size := by omega
  exact Nat.not_lt.mpr (Nat.le_of_mul_le_mul_left hmul hkpos)

end RhoFloor.RandomSelfRedCircuit

