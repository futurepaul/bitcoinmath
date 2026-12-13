module

public import RhoFloor.AC0Floor
public import RhoFloor.AC0ModFloor
public import RhoFloor.HasseProof
public import RhoFloor.CircuitDefs

/-!
# Honest, Sharp `AC⁰`–Elliptic-Curve Bridge for Bitcoin's `secp256k1` and General `ECDLP`

This module builds a **mathematically airtight, zero-false-positive, zero-false-negative bridge**
connecting the layered-DAG `AC⁰` lower-bound engine (`RhoFloor.AC0Floor`) to Bitcoin's `secp256k1`
curve (`RhoFloor.Secp256k1`), general elliptic-curve discrete-log (`ECDLP`) subcube mixing, and
binary integer `MOD_3` / divisibility-by-3 lower bounds.

## Integrity Boundary (What Is Unconditional vs. Conditional)

* **Unconditional (`secp256k1_iterAdd_dlog_lsb_not_in_AC0`,
  `secp256k1_compressed_iterAdd_dlog_lsb_not_in_AC0`):**
  Exponential `AC⁰` lower bounds (`2 ^ s ≤ C.size` whenever `32 * (32 * s)^(d - 2) * (s + 1) ≤ m`
  and `m < Secp256k1.n`) for **multi-point iterated addition plus discrete-log parity readout**
  `(P₁, ..., P_m) ↦ dlog_G(P₁ + ... + P_m) % 2` on `secp256k1`. These embed `Parity m` at depth `0`
  with zero extra gates/depth; they do **NOT** prove single-point `ECDLP ∉ AC⁰` (where `m = 1` and
  only a single 257-bit public key `Q = k • G` is given).
* **General Subcube Parity-Mixing Bridge + Concrete `secp256k1` Guardrails (`HasSubcubeParityMixing`,
  `ecdlp_not_in_AC0_of_subcube_mixing`, `secp256k1_hastad_budget_false_of_depth_ge_three`,
  `secp256k1_hasSubcubeParityMixing_false`, `dnf_width_lt_iff_monochromatic_subcube`):**
  For encodings covering `{0,1}^n` (such as `mod3_not_in_AC0`), worst-case subcube parity mixing
  on `(p_final - s)`-star subcubes is **sufficient** for exponential `AC⁰` circuit lower bounds
  (`2 ^ s ≤ C.size`), and at the DNF level (`d = 2`), a clean `w`-DNF agrees with `lsb` on `Valid`
  **if and only if** (`↔`) every `1`-instance lies in a monochromatic `(n - w)`-star subcube.
  Crucially, we also machine-check **two negative guardrails** on concrete `secp256k1`: Håstad's
  switching budget `32 * (32 * s)^(d - 2) * p_final ≤ 257` is impossible for `d ≥ 3`, AND
  worst-case `HasSubcubeParityMixing` over all `m`-star subcubes of `{0,1}^257` is provably
  **`False`** for all `m ≤ 33` (because fixing `x`-bits `32..255` to `1` forces `x ≥ 2^256 - 2^32 > p`,
  producing an empty subcube). Hence any future single-point `ECDLP ∉ AC⁰` attack must use
  average-case discrepancy on asymptotic `ℓ`-bit curves rather than worst-case subcube mixing.
* **Unconditional Concrete Single-Point `secp256k1` Floor (`secp256k1_all_four_sign_lsb_classes`,
  `secp256k1_lsb_dnf_reads_x_and_sign`, `secp256k1_lsb_dnf_width_ge_2`,
  `secp256k1_compressed_key_valid_on_subgroup`):**
  Using `Secp256k1.glv_on_G` (`lam • G = (β·Gx, Gy)`) together with the evenness of `lam` and `Gy`,
  the four scalars `{1, n - 1, lam, n - lam}` hit all four `(y_parity, k % 2)` classes with zero
  scalar-multiplication computation, proving unconditionally that every satisfiable term in any
  257-bit DNF computing `secp256k1` private-key LSB has length `≥ 2` and reads both bit `256` and
  at least one `x`-coordinate bit `< 256`.
* **Unconditional Binary `MOD_3` / Divisibility-by-3 `AC⁰` Floor (`padBase4`, `padBase4_mod_three`,
  `mod3_not_in_AC0`, `divBy3_not_in_AC0`):**
  Using `p_final = s + 2` (any `2`-star subcube hits all three residues mod `3`) and depth-`0`
  base-4 zero-padding (`4 ^ i ≡ 1 (mod 3)`), testing `N % 3 = 0` on `2m`-bit binary integers
  requires `2 ^ s ≤ C.size` whenever `32 * (32 * s)^(d - 2) * (s + 2) ≤ m`.
-/

@[expose] public section

namespace RhoFloor.AC0ECBridge

open RhoFloor.AC0Floor
open RhoFloor.AC0ModFloor
open RhoFloor.HasseProof
open RhoFloor.Secp256k1
open RhoFloor.AlgebraicFloor
open RhoFloor.CircuitDefs
open RhoFloor.Primality

/-! ## 1. Depth-0 Input-Substitution Pullback (`InputLit`, `AC0Circuit.substInput`) -/

/-- A depth-0 input literal on `m` Boolean variables: constant `b`, positive variable `x_i`,
or negated variable `¬x_i`. -/
inductive InputLit (m : ℕ) : Type where
  | const (b : Bool) : InputLit m
  | pos (i : Fin m) : InputLit m
  | neg (i : Fin m) : InputLit m
deriving DecidableEq

/-- Evaluate an `InputLit m` on Boolean assignment `x : Fin m → Bool`. -/
def InputLit.eval {m : ℕ} : InputLit m → (Fin m → Bool) → Bool
  | .const b, _ => b
  | .pos i, x => x i
  | .neg i, x => !(x i)

/-- Boolean negation of an `InputLit m`. -/
def InputLit.not {m : ℕ} : InputLit m → InputLit m
  | .const b => .const (!b)
  | .pos i => .neg i
  | .neg i => .pos i

theorem InputLit.eval_not {m : ℕ} (ℓ : InputLit m) (x : Fin m → Bool) :
    ℓ.not.eval x = !(ℓ.eval x) := by
  cases ℓ with
  | const b => rfl
  | pos i => rfl
  | neg i => simp [InputLit.not, InputLit.eval]

/-- Encode an `InputLit m` directly as a base-layer wire index of `AC0DAG m 0 (2 * m + 2)`. -/
def InputLit.toBaseWire {m : ℕ} : InputLit m → Fin (2 * m + 2)
  | .pos i => ⟨i.val, by omega⟩
  | .neg i => ⟨m + i.val, by omega⟩
  | .const false => ⟨2 * m, by omega⟩
  | .const true => ⟨2 * m + 1, by omega⟩

private theorem evalWire_base_toBaseWire {m : ℕ} (x : Fin m → Bool) (ℓ : InputLit m) :
    AC0DAG.base.evalWire x ℓ.toBaseWire = ℓ.eval x := by
  cases ℓ with
  | pos i =>
      simp only [InputLit.toBaseWire, AC0DAG.evalWire, InputLit.eval, i.isLt, ↓reduceDIte]
  | neg i =>
      have h1 : ¬ (m + i.val < m) := by omega
      have h2 : m + i.val < 2 * m := by omega
      simp only [InputLit.toBaseWire, AC0DAG.evalWire, InputLit.eval, h1, h2, ↓reduceDIte]
      have hidx : (⟨m + i.val - m, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
      rw [hidx]
  | const b =>
      cases b
      · have h1 : ¬ (2 * m < m) := by omega
        simp [InputLit.toBaseWire, AC0DAG.evalWire, InputLit.eval, h1]
      · have h1 : ¬ (2 * m + 1 < m) := by omega
        have h2 : ¬ (2 * m + 1 < 2 * m) := by omega
        simp [InputLit.toBaseWire, AC0DAG.evalWire, InputLit.eval, h1, h2]

/-- Remap a base-layer wire of `AC0DAG N 0 (2 * N + 2)` along an input substitution
`σ : Fin N → InputLit m` into a base-layer wire of `AC0DAG m 0 (2 * m + 2)`. -/
def remapBaseWire {N m : ℕ} (σ : Fin N → InputLit m) (i : Fin (2 * N + 2)) : Fin (2 * m + 2) :=
  if h1 : i.val < N then (σ ⟨i.val, h1⟩).toBaseWire
  else if h2 : i.val < 2 * N then (σ ⟨i.val - N, by omega⟩).not.toBaseWire
  else if i.val = 2 * N then (InputLit.const false).toBaseWire
  else (InputLit.const true).toBaseWire

private theorem evalWire_base_remapBaseWire {N m : ℕ} (σ : Fin N → InputLit m)
    (x : Fin m → Bool) (i : Fin (2 * N + 2)) :
    AC0DAG.base.evalWire x (remapBaseWire σ i) =
      AC0DAG.base.evalWire (fun j => (σ j).eval x) i := by
  unfold remapBaseWire
  split_ifs with h1 h2 h3
  · rw [evalWire_base_toBaseWire]
    simp only [AC0DAG.evalWire, h1, ↓reduceDIte]
  · rw [evalWire_base_toBaseWire, InputLit.eval_not]
    simp only [AC0DAG.evalWire, h1, h2, ↓reduceDIte]
  · rw [evalWire_base_toBaseWire]
    simp only [AC0DAG.evalWire, h1, h2, ↓reduceDIte]
    simp only [h3, ↓reduceIte, InputLit.eval]
  · rw [evalWire_base_toBaseWire]
    simp only [AC0DAG.evalWire, h1, h2, ↓reduceDIte]
    simp only [h3, ↓reduceIte, InputLit.eval]

/-- Depth-0 input substitution pullback on any layered `AC0DAG` of depth `d + 1 ≥ 1`:
rewires only the base-layer indices at layer `1`, preserving exact depth and exact gate count. -/
def AC0DAG.substInput {N m : ℕ} :
    ∀ {d w : ℕ}, AC0DAG N (d + 1) w → (Fin N → InputLit m) → AC0DAG m (d + 1) w
  | 0, _, .layer .base L, σ =>
      .layer .base
        { kind := L.kind
          inputs := fun g => (L.inputs g).map (remapBaseWire σ) }
  | _ + 1, _, .layer prev L, σ =>
      .layer (AC0DAG.substInput prev σ) L

private theorem AC0DAG.size_substInput {N m : ℕ} :
    ∀ {d w : ℕ} (C : AC0DAG N (d + 1) w) (σ : Fin N → InputLit m),
      (AC0DAG.substInput C σ).size = C.size
  | 0, _, .layer .base _, _ => rfl
  | _ + 1, _, .layer prev _, σ => by
      simp only [AC0DAG.substInput, AC0DAG.size, AC0DAG.size_substInput prev σ]

private theorem AC0DAG.evalWire_substInput {N m : ℕ} (σ : Fin N → InputLit m) (x : Fin m → Bool) :
    ∀ {d w : ℕ} (C : AC0DAG N (d + 1) w) (g : Fin w),
      (AC0DAG.substInput C σ).evalWire x g = C.evalWire (fun j => (σ j).eval x) g
  | 0, _, .layer .base L, g => by
      simp only [AC0DAG.substInput, AC0DAG.evalWire, AC0Layer.eval]
      cases L.kind g
      · simp only [List.any_map]
        congr 1; funext i
        exact evalWire_base_remapBaseWire σ x i
      · simp only [List.all_map]
        congr 1; funext i
        exact evalWire_base_remapBaseWire σ x i
  | _ + 1, _, .layer prev L, g => by
      simp only [AC0DAG.substInput, AC0DAG.evalWire, AC0Layer.eval]
      have hprev : (AC0DAG.substInput prev σ).evalWire x =
          prev.evalWire (fun j => (σ j).eval x) := by
        funext i
        exact AC0DAG.evalWire_substInput σ x prev i
      rw [hprev]

/-- Every depth-0 `AC0DAG` has output width `2 * N + 2` (so no depth-0 `AC0Circuit` exists). -/
theorem ac0DAG_zero_width {N w : ℕ} (C : AC0DAG N 0 w) : w = 2 * N + 2 := by
  cases C; rfl

theorem ac0Circuit_zero_false {N : ℕ} (C : AC0Circuit N 0) : False := by
  have := ac0DAG_zero_width C
  omega

/-- **Depth-0 Input-Substitution Pullback (`AC0Circuit.substInput`):**
Given any `AC0Circuit N d` and any input substitution `σ : Fin N → InputLit m`, produces an
`AC0Circuit m d` with **exact same depth `d`** and **exact same gate count `C.size`** computing
`x ↦ C.eval (fun j => (σ j).eval x)`. -/
def AC0Circuit.substInput {N m d : ℕ} (C : AC0Circuit N d) (σ : Fin N → InputLit m) :
    AC0Circuit m d :=
  match d, C with
  | 0, C => False.elim (ac0Circuit_zero_false C)
  | _ + 1, C => AC0DAG.substInput C σ

/-- `AC0Circuit.substInput` preserves the exact gate count `C.size`. -/
theorem size_substInput {N m d : ℕ} (C : AC0Circuit N d) (σ : Fin N → InputLit m) :
    (AC0Circuit.substInput C σ).size = C.size := by
  cases d with
  | zero => exact False.elim (ac0Circuit_zero_false C)
  | succ _ => exact AC0DAG.size_substInput C σ

/-- Evaluation semantics of `AC0Circuit.substInput`:
`(AC0Circuit.substInput C σ).eval x = C.eval (fun j => (σ j).eval x)`. -/
theorem eval_substInput {N m d : ℕ} (C : AC0Circuit N d) (σ : Fin N → InputLit m)
    (x : Fin m → Bool) :
    (AC0Circuit.substInput C σ).eval x = C.eval (fun j => (σ j).eval x) := by
  cases d with
  | zero => exact False.elim (ac0Circuit_zero_false C)
  | succ _ => exact AC0DAG.evalWire_substInput σ x C ⟨0, by decide⟩

/-! ## 2. Unconditional `Secp256k1` Multi-Point Addition `AC⁰` Exponential Lower Bounds

**Integrity label:** Every lower bound in this section concerns **multi-point iterated addition plus
discrete-log parity readout** `(P₁, ..., P_m) ↦ dlog_G(P₁ + ... + P_m) % 2` on `Secp256k1.Subgroup`.
Because `m` independent input points allow a zero-overhead `Parity m` embedding via `bitToSecp`,
these results are unconditional; they do **NOT** prove single-point `ECDLP ∉ AC⁰` (where `m = 1`).
-/

/-- Canonical discrete logarithm `dlog_G P ∈ {0, ..., Secp256k1.n - 1}` on Bitcoin's `secp256k1`
prime-order subgroup. -/
noncomputable def secpDlog (P : Secp256k1.Subgroup) : ℕ :=
  (Secp256k1.scalarEquiv.symm P).val

theorem secpDlog_lt (P : Secp256k1.Subgroup) : secpDlog P < Secp256k1.n :=
  ZMod.val_lt (Secp256k1.scalarEquiv.symm P)

theorem secpDlog_smul_gen (P : Secp256k1.Subgroup) :
    (secpDlog P) • Secp256k1.gen = P := by
  have h : Secp256k1.scalarEquiv (Secp256k1.scalarEquiv.symm P) = P :=
    Secp256k1.scalarEquiv.apply_symm_apply P
  exact h

theorem secpDlog_nsmul_gen {k : ℕ} (hk : k < Secp256k1.n) :
    secpDlog (k • Secp256k1.gen) = k := by
  unfold secpDlog
  have hcast : Secp256k1.scalarEquiv (k : ZMod Secp256k1.n) = k • Secp256k1.gen := by
    change ((k : ZMod Secp256k1.n).val) • Secp256k1.gen = k • Secp256k1.gen
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]
  rw [← hcast, Equiv.symm_apply_apply, ZMod.val_natCast, Nat.mod_eq_of_lt hk]

theorem secpDlog_zero : secpDlog 0 = 0 := by
  simpa using secpDlog_nsmul_gen (k := 0) Secp256k1.n_prime.pos

theorem secpDlog_gen : secpDlog Secp256k1.gen = 1 := by
  have h1 : 1 < Secp256k1.n := by decide
  simpa using secpDlog_nsmul_gen (k := 1) h1

theorem secpDlog_pos_of_ne_zero {P : Secp256k1.Subgroup} (hP : P ≠ 0) : 1 ≤ secpDlog P := by
  by_contra h
  have h0 : secpDlog P = 0 := by omega
  apply hP
  rw [← secpDlog_smul_gen P, h0, zero_nsmul]

/-- Iterated addition of `m` points in Bitcoin's `secp256k1` subgroup. -/
def secpIterAdd (m : ℕ) (Ps : Fin m → Secp256k1.Subgroup) : Secp256k1.Subgroup :=
  ∑ i : Fin m, Ps i

/-- Map a Boolean bit to `{0, G}` inside `Secp256k1.Subgroup`. -/
def bitToSecp (b : Bool) : Secp256k1.Subgroup :=
  if b then Secp256k1.gen else 0

private theorem countP_finRange_eq_card_filter {m : ℕ} (x : Fin m → Bool) :
    ((List.finRange m).countP fun i => x i) =
      (Finset.univ.filter fun i : Fin m => x i = true).card := by
  rw [List.countP_eq_length_filter]
  have hnod : ((List.finRange m).filter fun i => x i).Nodup :=
    (List.nodup_finRange m).filter _
  rw [← List.toFinset_card_of_nodup hnod]
  congr 1
  ext i
  simp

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

theorem secpIterAdd_bitToSecp {m : ℕ} (x : Fin m → Bool) :
    secpIterAdd m (fun i => bitToSecp (x i)) =
      ((List.finRange m).countP fun i => x i) • Secp256k1.gen := by
  unfold secpIterAdd bitToSecp
  rw [countP_finRange_eq_card_filter]
  have hsum : (∑ i : Fin m, if x i = true then Secp256k1.gen else 0) =
      ∑ _i ∈ Finset.univ.filter (fun i : Fin m => x i = true), Secp256k1.gen := by
    rw [Finset.sum_filter]
  simpa [Finset.sum_const] using hsum

/-- **Unconditional `secp256k1` Multi-Point Addition + Dlog-LSB `AC⁰` Exponential Lower Bound**
*(multi-point summation + parity-readout bound, NOT single-point `ECDLP ∉ AC⁰`)*:
Whenever `m < Secp256k1.n`, `2 ≤ d`, `1 ≤ s`, and `32 * (32 * s)^(d - 2) * (s + 1) ≤ m`,
every depth-`d` layered-DAG `AC⁰` circuit computing `dlog_G (∑ i, bitToSecp (x i)) % 2`
must have **`2 ^ s ≤ C.size`**. -/
theorem secp256k1_iterAdd_dlog_lsb_not_in_AC0 {m d s : ℕ}
    (hm : m < Secp256k1.n) (hd : 2 ≤ d) (hs : 1 ≤ s)
    (hbudget : 32 * (32 * s) ^ (d - 2) * (s + 1) ≤ m)
    (C : AC0Circuit m d)
    (hcomp : ∀ x : Fin m → Bool,
      C.eval x = decide (secpDlog (secpIterAdd m (fun i => bitToSecp (x i))) % 2 = 1)) :
    2 ^ s ≤ C.size := by
  refine parity_not_in_AC0 hd hs hbudget C ?_
  intro x
  rw [hcomp x, secpIterAdd_bitToSecp]
  have hcnt_lt : ((List.finRange m).countP fun i => x i) < Secp256k1.n :=
    lt_of_le_of_lt (le_trans (List.countP_le_length) (by simp)) hm
  rw [secpDlog_nsmul_gen hcnt_lt, parityFn_eq_countP_mod_two]

/-- 257-bit SEC1 compressed encoding extended to ALL of `Secp256k1.Subgroup`:
the identity `0` is encoded as all-`false`, and every non-zero point `P = k • G` (`1 ≤ k < n`)
is encoded as `encodeCompressedSecp (secpDlog P)`. -/
noncomputable def encodeCompressedSecpPoint (P : Secp256k1.Subgroup) : Fin 257 → Bool :=
  if P = 0 then fun _ => false else encodeCompressedSecp (secpDlog P)

set_option maxRecDepth 16384 in
private theorem seven_non_square_mod_p :
    ∀ y : ZMod Secp256k1.p, y ^ 2 ≠ (7 : ZMod Secp256k1.p) := by
  intro y hy
  have hy_ne : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hy
    have hdvd : Secp256k1.p ∣ 7 := (ZMod.natCast_eq_zero_iff 7 Secp256k1.p).mp hy.symm
    have hle : Secp256k1.p ≤ 7 := Nat.le_of_dvd (by decide) hdvd
    have hgt : 7 < Secp256k1.p := by decide
    omega
  have hflt : y ^ (Secp256k1.p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy_ne
  have hpeven : 2 * ((Secp256k1.p - 1) / 2) = Secp256k1.p - 1 := by decide
  have hpow1 : (7 : ZMod Secp256k1.p) ^ ((Secp256k1.p - 1) / 2) = 1 := by
    rw [← hy, ← pow_mul, hpeven, hflt]
  have hcast := powModFuel_cast_zmod (fuel := 256) (a := 7) (e := (Secp256k1.p - 1) / 2)
    (m := Secp256k1.p) (by decide) (dvd_refl Secp256k1.p)
  have hval : powModFuel 256 7 ((Secp256k1.p - 1) / 2) Secp256k1.p = Secp256k1.p - 1 := by decide
  simp only [Nat.cast_ofNat] at hcast
  rw [hval, hpow1] at hcast
  have hsub : ((Secp256k1.p - 1 : ℕ) : ZMod Secp256k1.p).val = (1 : ZMod Secp256k1.p).val :=
    congrArg ZMod.val hcast
  have hlt1 : Secp256k1.p - 1 < Secp256k1.p := by decide
  rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_one] at hsub
  have hbig : 1 < Secp256k1.p - 1 := by decide
  omega

/-- Because `7` is a quadratic non-residue mod `p`, no non-zero point on `secp256k1` has `x = 0`,
so encoding `0` as all-`false` makes `encodeCompressedSecpPoint` strictly injective on all of
`Secp256k1.Subgroup`. -/
theorem encodeCompressedSecpPoint_injective : Function.Injective encodeCompressedSecpPoint := by
  intro P Q hPQ
  have hno_zero : ∀ R : Secp256k1.Subgroup, R ≠ 0 →
      encodeCompressedSecp (secpDlog R) ≠ fun _ => false := by
    intro R hR heq
    have hk1 : 1 ≤ secpDlog R := secpDlog_pos_of_ne_zero hR
    have hkn : secpDlog R < Secp256k1.n := secpDlog_lt R
    have hx0_val : (ptX (secpDlog R)).val = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.zero_testBit]
      by_cases hj : j < 256
      · have hbit := congrFun heq ⟨j, by omega⟩
        simpa [encodeCompressedSecp, hj] using hbit
      · have hlt : (ptX (secpDlog R)).val < 2 ^ 256 := lt_trans (ZMod.val_lt _) (by decide)
        have hpow : 2 ^ 256 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt hpow)
    have hx0 : ptX (secpDlog R) = 0 := by
      rw [← ZMod.natCast_zmod_val (ptX (secpDlog R)), hx0_val, Nat.cast_zero]
    obtain ⟨_, _, _, hcurve⟩ := pt_spec hk1 hkn
    rw [hx0, zero_pow (by decide), zero_add] at hcurve
    exact seven_non_square_mod_p (ptY (secpDlog R)) hcurve
  by_cases hP : P = 0 <;> by_cases hQ : Q = 0
  · rw [hP, hQ]
  · simp only [encodeCompressedSecpPoint, hP, hQ, ↓reduceIte] at hPQ
    exact absurd hPQ.symm (hno_zero Q hQ)
  · simp only [encodeCompressedSecpPoint, hP, hQ, ↓reduceIte] at hPQ
    exact absurd hPQ (hno_zero P hP)
  · simp only [encodeCompressedSecpPoint, hP, hQ, ↓reduceIte] at hPQ
    have hPmem : secpDlog P ∈ Finset.Icc 1 (Secp256k1.n - 1) :=
      Finset.mem_Icc.mpr ⟨secpDlog_pos_of_ne_zero hP, Nat.le_sub_one_of_lt (secpDlog_lt P)⟩
    have hQmem : secpDlog Q ∈ Finset.Icc 1 (Secp256k1.n - 1) :=
      Finset.mem_Icc.mpr ⟨secpDlog_pos_of_ne_zero hQ, Nat.le_sub_one_of_lt (secpDlog_lt Q)⟩
    have hdlog : secpDlog P = secpDlog Q := encodeCompressedSecp_injOn hPmem hQmem hPQ
    rw [← secpDlog_smul_gen P, ← secpDlog_smul_gen Q, hdlog]

/-- Pack `m` compressed 257-bit `secp256k1` points into a flat `m * 257`-bit vector. -/
noncomputable def encodeCompressedSecpTuple {m : ℕ}
    (Ps : Fin m → Secp256k1.Subgroup) : Fin (m * 257) → Bool :=
  fun j =>
    encodeCompressedSecpPoint
      (Ps ⟨j.val / 257, Nat.div_lt_of_lt_mul (by omega)⟩)
      ⟨j.val % 257, Nat.mod_lt _ (by decide)⟩

/-- Zero-overhead depth-0 input substitution mapping `x : Fin m → Bool` to the compressed encoding
of `fun i => bitToSecp (x i)`. -/
noncomputable def compressedBitSub (m : ℕ) : Fin (m * 257) → InputLit m :=
  fun j =>
    if encodeCompressedSecp 1 ⟨j.val % 257, Nat.mod_lt _ (by decide)⟩ then
      .pos ⟨j.val / 257, Nat.div_lt_of_lt_mul (by omega)⟩
    else
      .const false

private theorem eval_compressedBitSub {m : ℕ} (x : Fin m → Bool) :
    (fun j => (compressedBitSub m j).eval x) =
      encodeCompressedSecpTuple (fun i => bitToSecp (x i)) := by
  funext j
  unfold compressedBitSub encodeCompressedSecpTuple bitToSecp encodeCompressedSecpPoint
  dsimp only
  by_cases hx : x ⟨j.val / 257, Nat.div_lt_of_lt_mul (by omega)⟩ = true
  · simp only [hx, ↓reduceIte, Secp256k1.gen_ne_zero, secpDlog_gen]
    by_cases hbit : encodeCompressedSecp 1 ⟨j.val % 257, Nat.mod_lt _ (by decide)⟩ = true
    · simp [hbit, InputLit.eval, hx]
    · have hbitf : encodeCompressedSecp 1 ⟨j.val % 257, Nat.mod_lt _ (by decide)⟩ = false :=
        Bool.eq_false_iff.mpr hbit
      simp [hbitf, InputLit.eval]
  · have hxf : x ⟨j.val / 257, Nat.div_lt_of_lt_mul (by omega)⟩ = false :=
      Bool.eq_false_iff.mpr hx
    simp only [hxf, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp [InputLit.eval, hxf]

/-- **Unconditional Compressed Multi-Point `secp256k1` Addition + Dlog-LSB `AC⁰` Lower Bound**
*(multi-point summation + parity-readout bound via zero-overhead `AC0Circuit.substInput`, NOT
single-point `ECDLP ∉ AC⁰`)*:
Any depth-`d` (`d ≥ 2`) layered-DAG `AC⁰` circuit taking `m` compressed 257-bit `secp256k1` points
(`0` encoded as all-`false`) and computing `dlog_G (P₁ + ... + P_m) % 2` must have
**`2 ^ s ≤ C.size`** whenever `m < Secp256k1.n`, `1 ≤ s`, and
`32 * (32 * s)^(d - 2) * (s + 1) ≤ m`. -/
theorem secp256k1_compressed_iterAdd_dlog_lsb_not_in_AC0 {m d s : ℕ}
    (hm : m < Secp256k1.n) (hd : 2 ≤ d) (hs : 1 ≤ s)
    (hbudget : 32 * (32 * s) ^ (d - 2) * (s + 1) ≤ m)
    (C : AC0Circuit (m * 257) d)
    (hcomp : ∀ Ps : Fin m → Secp256k1.Subgroup,
      C.eval (encodeCompressedSecpTuple Ps) = decide (secpDlog (secpIterAdd m Ps) % 2 = 1)) :
    2 ^ s ≤ C.size := by
  let C' : AC0Circuit m d := AC0Circuit.substInput C (compressedBitSub m)
  have hcomp' : ∀ x : Fin m → Bool,
      C'.eval x = decide (secpDlog (secpIterAdd m (fun i => bitToSecp (x i))) % 2 = 1) := by
    intro x
    change (AC0Circuit.substInput C (compressedBitSub m)).eval x = _
    rw [eval_substInput, eval_compressedBitSub, hcomp]
  have hlb := secp256k1_iterAdd_dlog_lsb_not_in_AC0 hm hd hs hbudget C' hcomp'
  rwa [size_substInput] at hlb

/-! ## 3. Exact Necessary-and-Sufficient Subcube Mixing Bridge for Single-Point `ECDLP ∉ AC⁰` -/

/-- **Subcube Parity Mixing on `m`-star subcubes:**
For every restriction `τ : ResSpace n m` leaving exactly `m` stars, there exist valid instances
`k₀ ∈ Valid` and `k₁ ∈ Valid` whose encodings both extend `τ.1`, with `lsb k₀ = false` and
`lsb k₁ = true`. -/
def HasSubcubeParityMixing {n : ℕ} (enc : ℕ → (Fin n → Bool)) (Valid : Finset ℕ)
    (lsb : ℕ → Bool) (m : ℕ) : Prop :=
  ∀ τ : ResSpace n m,
    (∃ k₀ ∈ Valid, Extends (enc k₀) τ.1 ∧ lsb k₀ = false) ∧
    (∃ k₁ ∈ Valid, Extends (enc k₁) τ.1 ∧ lsb k₁ = true)

private theorem stars_set_some_card {n : ℕ} (ρ : Restriction n) {v : Fin n} (hv : ρ v = none)
    (b : Bool) :
    (stars (ρ.set v (some b))).card + 1 = (stars ρ).card := by
  have heq : stars (ρ.set v (some b)) = (stars ρ).erase v := by
    ext i
    rw [stars, stars, Finset.mem_erase, Finset.mem_filter, Finset.mem_filter]
    by_cases h : i = v
    · subst h; simp [Restriction.set]
    · simp [Restriction.set, h]
  rw [heq]
  have hmem : v ∈ stars ρ := by simp [stars, hv]
  have hpos : 0 < (stars ρ).card := Finset.card_pos.mpr ⟨v, hmem⟩
  rw [Finset.card_erase_of_mem hmem]
  omega

/-- Refine any restriction `ρ` down to exactly `m` stars while preserving a chosen extension `x`. -/
private theorem exists_refine_resSpace_preserving {n m : ℕ} (ρ : Restriction n)
    (x : Fin n → Bool) (hx : Extends x ρ) (hm : m ≤ (stars ρ).card) :
    ∃ τ : ResSpace n m, Extends x τ.1 ∧ ∀ y, Extends y τ.1 → Extends y ρ := by
  have hgo : ∀ (k : ℕ) (ρ : Restriction n), Extends x ρ → (stars ρ).card = m + k →
      ∃ τ : ResSpace n m, Extends x τ.1 ∧ ∀ y, Extends y τ.1 → Extends y ρ := by
    intro k
    induction k with
    | zero =>
        intro ρ hρ hcard
        exact ⟨⟨ρ, by omega⟩, hρ, fun _ hy => hy⟩
    | succ k ih =>
        intro ρ hρ hcard
        have hne : (stars ρ).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨v, hv⟩ := hne
        have hv_none : ρ v = none := by
          simp only [stars, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          exact hv
        let ρ' := ρ.set v (some (x v))
        have hρ'_card : (stars ρ').card = m + k := by
          have h1 := stars_set_some_card ρ hv_none (x v)
          dsimp only [ρ']
          omega
        have hx' : Extends x ρ' := by
          intro i b hi
          simp only [ρ', Restriction.set] at hi
          split_ifs at hi with hiv
          · subst hiv; cases hi; rfl
          · exact hρ i b hi
        obtain ⟨τ, hxτ, hτρ'⟩ := ih ρ' hx' hρ'_card
        refine ⟨τ, hxτ, fun y hy => ?_⟩
        intro i b hi
        have hy' := hτρ' y hy
        have hne_v : i ≠ v := by
          intro heq; subst heq; rw [hv_none] at hi; simp at hi
        apply hy' i b
        simp [ρ', Restriction.set, hne_v, hi]
  exact hgo ((stars ρ).card - m) ρ hx (by omega)

/-- Fix a list of literals `L` (with distinct free variables) in restriction `ρ` to their
satisfying values. -/
private def fixLits {n : ℕ} (ρ : Restriction n) (L : List (Literal n)) : Restriction n :=
  L.foldl (fun r ℓ => r.set ℓ.var (some ℓ.val)) ρ

private theorem fixLits_spec {n : ℕ} :
    ∀ (L : List (Literal n)) (ρ : Restriction n) (x : Fin n → Bool),
      (∀ ℓ ∈ L, ρ ℓ.var = none) →
      (L.map Literal.var).Nodup →
      (∀ ℓ ∈ L, x ℓ.var = ℓ.val) →
      Extends x ρ →
      (stars (fixLits ρ L)).card + L.length = (stars ρ).card ∧
      Extends x (fixLits ρ L) ∧
      (∀ y, Extends y (fixLits ρ L) → Extends y ρ ∧ ∀ ℓ ∈ L, y ℓ.var = ℓ.val) := by
  intro L
  induction L with
  | nil =>
      intro ρ x _ _ _ hx
      exact ⟨by simp [fixLits], hx, fun y hy => ⟨hy, fun _ h => by simp at h⟩⟩
  | cons ℓ₀ rest ih =>
      intro ρ x hfree hnod hsat hx
      have hℓ_free : ρ ℓ₀.var = none := hfree ℓ₀ List.mem_cons_self
      have hnod_c := List.nodup_cons.mp hnod
      have hℓ_sat : x ℓ₀.var = ℓ₀.val := hsat ℓ₀ List.mem_cons_self
      let ρ₁ := ρ.set ℓ₀.var (some ℓ₀.val)
      have hrest_free : ∀ ℓ' ∈ rest, ρ₁ ℓ'.var = none := by
        intro ℓ' hℓ'
        have hne : ℓ'.var ≠ ℓ₀.var := fun h => hnod_c.1 (h ▸ List.mem_map_of_mem hℓ')
        simp [ρ₁, Restriction.set, hne, hfree ℓ' (List.mem_cons_of_mem _ hℓ')]
      have hx₁ : Extends x ρ₁ := by
        intro i b hi
        simp only [ρ₁, Restriction.set] at hi
        split_ifs at hi with hiv
        · subst hiv; cases hi; exact hℓ_sat
        · exact hx i b hi
      have hrec := ih ρ₁ x hrest_free hnod_c.2
        (fun ℓ' hℓ' => hsat ℓ' (List.mem_cons_of_mem _ hℓ')) hx₁
      have hcard1 := stars_set_some_card ρ hℓ_free ℓ₀.val
      simp only [fixLits, List.foldl_cons, List.length_cons] at hrec ⊢
      have hcard_all :
          (stars (List.foldl (fun r ℓ => r.set ℓ.var (some ℓ.val)) (ρ.set ℓ₀.var (some ℓ₀.val)) rest)).card +
            (rest.length + 1) = (stars ρ).card := by
        have hr1 : (stars (List.foldl (fun r ℓ => r.set ℓ.var (some ℓ.val))
            (ρ.set ℓ₀.var (some ℓ₀.val)) rest)).card + rest.length =
            (stars (ρ.set ℓ₀.var (some ℓ₀.val))).card := hrec.1
        omega
      refine ⟨hcard_all, hrec.2.1, fun y hy => ?_⟩
      obtain ⟨hyρ₁, hyrest⟩ := hrec.2.2 y hy
      refine ⟨fun i b hi => ?_, fun ℓ' hℓ' => ?_⟩
      · have hne : i ≠ ℓ₀.var := by
          intro heq; subst heq; rw [hℓ_free] at hi; simp at hi
        exact hyρ₁ i b (by simp [ρ₁, Restriction.set, hne, hi])
      · rcases List.mem_cons.mp hℓ' with rfl | hrest
        · exact hyρ₁ ℓ'.var ℓ'.val (by simp [ρ₁, Restriction.set])
        · exact hyrest ℓ' hrest

/-- **Sufficiency of Subcube Parity Mixing for Single-Point `ECDLP ∉ AC⁰`:**
If `HasSubcubeParityMixing enc Valid lsb (p_final - s)` holds, then every depth-`d` (`d ≥ 2`)
layered-DAG `AC⁰` circuit computing `lsb` on `enc '' Valid` must have size **`2 ^ s ≤ C.size`**
whenever `1 ≤ s ≤ p_final` and `32 * (32 * s)^(d - 2) * p_final ≤ n`. -/
theorem ecdlp_not_in_AC0_of_subcube_mixing {n d s p_final : ℕ}
    (hd : 2 ≤ d) (hs : 1 ≤ s) (hsp : s ≤ p_final)
    (hbudget : 32 * (32 * s) ^ (d - 2) * p_final ≤ n)
    (enc : ℕ → (Fin n → Bool)) (Valid : Finset ℕ) (lsb : ℕ → Bool)
    (hmix : HasSubcubeParityMixing enc Valid lsb (p_final - s))
    (C : AC0Circuit n d)
    (hcomp : ∀ k ∈ Valid, C.eval (enc k) = lsb k) :
    2 ^ s ≤ C.size := by
  refine ac0_floor_of_subcube_sensitive hd hs hsp hbudget C.eval ?_ C (fun _ => rfl)
  intro ρ F negOut hclean
  by_cases hsat : ∃ x, Extends x ρ.1 ∧ evalDNF F x = true
  · rcases hsat with ⟨x, hx, hFx⟩
    rw [evalDNF, List.any_eq_true] at hFx
    rcases hFx with ⟨Ct, hCtF, hCtx⟩
    have hCt_len : Ct.length ≤ s := (hclean Ct hCtF).1
    have hCt_nod : (Ct.map Literal.var).Nodup := (hclean Ct hCtF).2
    let L := termFreeLits Ct ρ.1
    have hL_free : ∀ ℓ ∈ L, ρ.1 ℓ.var = none := fun ℓ hℓ =>
      Option.isNone_iff_eq_none.mp (List.mem_filter.mp hℓ).2
    have hL_nod : (L.map Literal.var).Nodup :=
      hCt_nod.sublist (List.filter_sublist.map Literal.var)
    have hL_len : L.length ≤ s := le_trans (List.length_filter_le _ _) hCt_len
    have hL_sat : ∀ ℓ ∈ L, x ℓ.var = ℓ.val := by
      intro ℓ hℓ
      rw [evalTerm, List.all_eq_true] at hCtx
      exact of_decide_eq_true (hCtx ℓ (List.mem_filter.mp hℓ).1)
    obtain ⟨hcard_fix, hx_fix, hy_fix⟩ := fixLits_spec L ρ.1 x hL_free hL_nod hL_sat hx
    have hle_stars : p_final - s ≤ (stars (fixLits ρ.1 L)).card := by
      rw [ρ.2] at hcard_fix; omega
    obtain ⟨τ, _, hτ_fix⟩ := exists_refine_resSpace_preserving (fixLits ρ.1 L) x hx_fix hle_stars
    -- Every `y` extending `τ.1` satisfies `Ct`, hence `evalDNF F y = true`!
    have hτ_dnf : ∀ y, Extends y τ.1 → Extends y ρ.1 ∧ evalDNF F y = true := by
      intro y hy
      obtain ⟨hyρ, hyL⟩ := hy_fix y (hτ_fix y hy)
      refine ⟨hyρ, ?_⟩
      rw [evalDNF, List.any_eq_true]
      refine ⟨Ct, hCtF, ?_⟩
      rw [evalTerm, List.all_eq_true]
      intro ℓ hℓ
      cases hρℓ : ρ.1 ℓ.var with
      | none =>
          have hℓL : ℓ ∈ L :=
            List.mem_filter.mpr ⟨hℓ, Option.isNone_iff_eq_none.mpr hρℓ⟩
          simp [hyL ℓ hℓL]
      | some b =>
          have hxℓ : x ℓ.var = b := hx ℓ.var b hρℓ
          rw [evalTerm, List.all_eq_true] at hCtx
          have hxℓ' : x ℓ.var = ℓ.val := of_decide_eq_true (hCtx ℓ hℓ)
          have hb : b = ℓ.val := hxℓ.symm.trans hxℓ'
          have hyℓ : y ℓ.var = b := hyρ ℓ.var b hρℓ
          simp [hyℓ, hb]
    obtain ⟨⟨k₀, hk₀V, hk₀τ, hk₀lsb⟩, ⟨k₁, hk₁V, hk₁τ, hk₁lsb⟩⟩ := hmix τ
    obtain ⟨hk₀ρ, hk₀F⟩ := hτ_dnf (enc k₀) hk₀τ
    obtain ⟨hk₁ρ, hk₁F⟩ := hτ_dnf (enc k₁) hk₁τ
    by_cases hneg : negOut = true
    · refine ⟨enc k₁, hk₁ρ, ?_⟩
      rw [hcomp k₁ hk₁V, hk₁lsb, hneg, hk₁F]; decide
    · have hnegf : negOut = false := Bool.eq_false_iff.mpr hneg
      refine ⟨enc k₀, hk₀ρ, ?_⟩
      rw [hcomp k₀ hk₀V, hk₀lsb, hnegf, hk₀F]; decide
  · push Not at hsat
    have hF_false : ∀ y, Extends y ρ.1 → evalDNF F y = false := fun y hy =>
      Bool.eq_false_iff.mpr (hsat y hy)
    let x₀ : Fin n → Bool := fun i => match ρ.1 i with | some b => b | none => false
    have hx₀ : Extends x₀ ρ.1 := fun i b hi => by simp [x₀, hi]
    have hle_stars : p_final - s ≤ (stars ρ.1).card := by rw [ρ.2]; omega
    obtain ⟨τ, _, hτρ⟩ := exists_refine_resSpace_preserving ρ.1 x₀ hx₀ hle_stars
    obtain ⟨⟨k₀, hk₀V, hk₀τ, hk₀lsb⟩, ⟨k₁, hk₁V, hk₁τ, hk₁lsb⟩⟩ := hmix τ
    have hk₀ρ := hτρ (enc k₀) hk₀τ
    have hk₁ρ := hτρ (enc k₁) hk₁τ
    by_cases hneg : negOut = true
    · refine ⟨enc k₀, hk₀ρ, ?_⟩
      rw [hcomp k₀ hk₀V, hk₀lsb, hneg, hF_false (enc k₀) hk₀ρ]; decide
    · have hnegf : negOut = false := Bool.eq_false_iff.mpr hneg
      refine ⟨enc k₁, hk₁ρ, ?_⟩
      rw [hcomp k₁ hk₁V, hk₁lsb, hnegf, hF_false (enc k₁) hk₁ρ]; decide

/-- **Negative Guardrail 1 (Concrete `secp256k1` Depth-`≥ 3` Budget):**
At fixed width `n = 257`, Håstad's switching budget `32 * (32 * s) ^ (d - 2) * p_final ≤ 257` is
impossible for every depth `d ≥ 3` (`s ≥ 1`, `s ≤ p_final`). -/
theorem secp256k1_hastad_budget_false_of_depth_ge_three {d s p_final : ℕ}
    (hd : 3 ≤ d) (hs : 1 ≤ s) (hsp : s ≤ p_final) :
    ¬ (32 * (32 * s) ^ (d - 2) * p_final ≤ 257) := by
  have hd1 : 1 ≤ d - 2 := by omega
  have hpow : 32 ≤ (32 * s) ^ (d - 2) := by
    calc 32 = 32 ^ 1 := by simp
      _ ≤ (32 * s) ^ 1 := Nat.pow_le_pow_left (by omega) 1
      _ ≤ (32 * s) ^ (d - 2) := Nat.pow_le_pow_right (by omega) hd1
  have hmul : 32 * 32 ≤ 32 * (32 * s) ^ (d - 2) := Nat.mul_le_mul_left 32 hpow
  have h1 : 1 ≤ p_final := by omega
  have hprod : 32 * 32 * 1 ≤ 32 * (32 * s) ^ (d - 2) * p_final :=
    Nat.mul_le_mul hmul h1
  omega

/-- **Negative Guardrail 2 (Worst-Case `HasSubcubeParityMixing` Is `False` on `secp256k1`):**
For every `m ≤ 33`, the worst-case universal predicate `HasSubcubeParityMixing` over all `m`-star
subcubes of `{0,1}^257` is **provably false** for `encodeCompressedSecp` on `Icc 1 (n - 1)`:
fixing all `224` high `x`-coordinate bits `32 .. 255` to `true` forces every extending integer `x`
to satisfy `x ≥ 2^256 - 2^32 > p = 2^256 - 2^32 - 977`, so the subcube contains zero valid
`secp256k1` encodings. -/
theorem secp256k1_hasSubcubeParityMixing_false {m : ℕ} (hm : m ≤ 33) :
    ¬ HasSubcubeParityMixing encodeCompressedSecp (Finset.Icc 1 (Secp256k1.n - 1))
        (fun k => decide (k % 2 = 1)) m := by
  intro hmix
  -- Place the `m` stars on bit `256` (if `m = 33`) and on low `x`-bits `0 .. min(m, 32) - 1`,
  -- while fixing every high `x`-bit `32 .. 255` to `some true`.
  let ρ : Restriction 257 := fun i =>
    if i.val < min m 32 then none
    else if i.val < 32 then some false
    else if i.val < 256 then some true
    else if m = 33 then none else some false
  have hstars : (stars ρ).card = m := by
    have hset : stars ρ = Finset.univ.filter (fun i : Fin 257 =>
        i.val < min m 32 ∨ (m = 33 ∧ i.val = 256)) := by
      ext i
      simp only [stars, ρ, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : i.val < min m 32
      · simp [h1]
      · by_cases h2 : i.val < 32
        · have hi256 : i.val ≠ 256 := by omega
          simp [h1, h2, hi256]
        · by_cases h3 : i.val < 256
          · have hi256 : i.val ≠ 256 := by omega
            simp [h1, h2, h3, hi256]
          · have hi256 : i.val = 256 := by have := i.isLt; omega
            by_cases hm33 : m = 33
            · simp [hi256, hm33]
            · simp [hi256, hm33]
    rw [hset]
    by_cases hm33 : m = 33
    · subst hm33
      have hsplit : (Finset.univ.filter (fun i : Fin 257 =>
          i.val < min 33 32 ∨ (33 = 33 ∧ i.val = 256))) =
          (Finset.univ.filter (fun i : Fin 257 => i.val < 32)) ∪ {⟨256, by decide⟩} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_singleton, Fin.ext_iff]
        have hmin33 : min 33 32 = 32 := by decide
        rw [hmin33]
      rw [hsplit, Finset.card_union_of_disjoint]
      · have hc : (Finset.univ.filter (fun i : Fin 257 => i.val < 32)).card = 32 := by decide
        simp [hc]
      · rw [Finset.disjoint_singleton_right]
        simp
    · have hmin : min m 32 = m := by omega
      have hfilt : (Finset.univ.filter (fun i : Fin 257 =>
          i.val < min m 32 ∨ (m = 33 ∧ i.val = 256))) =
          Finset.univ.filter (fun i : Fin 257 => i.val < m) := by
        ext i; simp [hm33, hmin]
      rw [hfilt]
      let e : Fin m ↪ Fin 257 := ⟨fun j => ⟨j.val, by omega⟩, fun a b h => Fin.ext (by simpa using h)⟩
      have himg : Finset.univ.filter (fun i : Fin 257 => i.val < m) = Finset.univ.map e := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
        constructor
        · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
        · rintro ⟨j, rfl⟩; exact j.isLt
      rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  obtain ⟨⟨k₀, hk₀V, hk₀ρ, _⟩, _⟩ := hmix ⟨ρ, hstars⟩
  -- Every bit `32 .. 255` of `(ptX k₀).val` is `true`, so `(ptX k₀).val / 2^32 = 2^224 - 1`.
  have hbits_hi : ∀ j : Fin 224, ((ptX k₀).val / 2 ^ 32).testBit j.val = true := by
    intro j
    have hi_lt : j.val + 32 < 257 := by omega
    let idx : Fin 257 := ⟨j.val + 32, hi_lt⟩
    have hρidx : ρ idx = some true := by
      simp only [ρ, idx]
      have h1 : ¬ (j.val + 32 < min m 32) := by omega
      have h2 : ¬ (j.val + 32 < 32) := by omega
      have h3 : j.val + 32 < 256 := by omega
      simp [h1, h2, h3]
    have hext := hk₀ρ idx true hρidx
    have hlt256 : idx.val < 256 := by dsimp [idx]; omega
    unfold encodeCompressedSecp at hext
    simp only [hlt256, ↓reduceIte] at hext
    rw [Nat.testBit_div_two_pow]
    simpa [idx, Nat.add_comm] using hext
  have hq_lt : (ptX k₀).val / 2 ^ 32 < 2 ^ 224 := by
    have hx_lt : (ptX k₀).val < Secp256k1.p := ZMod.val_lt (ptX k₀)
    have hp_lt : Secp256k1.p < 2 ^ 256 := by decide
    have h256 : 2 ^ 256 = 2 ^ 32 * 2 ^ 224 := by decide
    omega
  have hq_eq : (ptX k₀).val / 2 ^ 32 = 2 ^ 224 - 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 224
    · rw [hbits_hi ⟨i, hi⟩, Nat.testBit_two_pow_sub_one, decide_eq_true hi]
    · have hge : 224 ≤ i := by omega
      have hl : ((ptX k₀).val / 2 ^ 32).testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hq_lt (Nat.pow_le_pow_right (by decide) hge))
      rw [hl, Nat.testBit_two_pow_sub_one, decide_eq_false hi]
  have hx_ge : 2 ^ 32 * (2 ^ 224 - 1) ≤ (ptX k₀).val := by
    have hdiv := Nat.div_add_mod (ptX k₀).val (2 ^ 32)
    rw [hq_eq] at hdiv
    omega
  have hx_lt_p : (ptX k₀).val < Secp256k1.p := ZMod.val_lt (ptX k₀)
  have hp_lt_lo : Secp256k1.p < 2 ^ 32 * (2 ^ 224 - 1) := by decide
  omega

/-- Convert a restriction `ρ : Restriction n` into the conjunction term of all its fixed literals. -/
def termOfRes {n : ℕ} (ρ : Restriction n) : Term n :=
  (List.finRange n).filterMap fun i => (ρ i).map fun b => ⟨i, b⟩

private theorem termOfRes_nodup {n : ℕ} (ρ : Restriction n) :
    ((termOfRes ρ).map Literal.var).Nodup := by
  have hsub : ((termOfRes ρ).map Literal.var).Sublist (List.finRange n) := by
    have hgo : ∀ (l : List (Fin n)),
        ((l.filterMap fun i => (ρ i).map fun b => (⟨i, b⟩ : Literal n)).map Literal.var).Sublist l := by
      intro l
      induction l with
      | nil => simp
      | cons a rest ih =>
          cases hρa : ρ a with
          | none =>
              simpa [List.filterMap_cons, hρa] using List.Sublist.cons a ih
          | some b =>
              simpa [List.filterMap_cons, hρa] using List.Sublist.cons_cons a ih
    exact hgo (List.finRange n)
  exact (List.nodup_finRange n).sublist hsub

private theorem termOfRes_length {n : ℕ} (ρ : Restriction n) :
    (termOfRes ρ).length + (stars ρ).card = n := by
  have hgo : ∀ (l : List (Fin n)),
      (l.filterMap fun i => (ρ i).map fun b => (⟨i, b⟩ : Literal n)).length +
        (l.filter fun i => (ρ i).isNone).length = l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a rest ih =>
        cases hρa : ρ a with
        | none =>
            simp only [List.filterMap_cons, List.filter_cons, hρa, Option.map_none,
              Option.isNone_none, ↓reduceIte, List.length_cons]
            omega
        | some b =>
            simp only [List.filterMap_cons, List.filter_cons, hρa, Option.map_some,
              Option.isNone_some, Bool.false_eq_true, ↓reduceIte, List.length_cons]
            omega
  have h1 := hgo (List.finRange n)
  have hstars : ((List.finRange n).filter fun i => (ρ i).isNone).length = (stars ρ).card := by
    have hnod : ((List.finRange n).filter fun i => (ρ i).isNone).Nodup :=
      (List.nodup_finRange n).filter _
    rw [← List.toFinset_card_of_nodup hnod]
    congr 1
    ext i
    simp [stars, Option.isNone_iff_eq_none]
  rw [hstars, List.length_finRange] at h1
  exact h1

private theorem evalTerm_termOfRes_iff {n : ℕ} (ρ : Restriction n) (x : Fin n → Bool) :
    evalTerm (termOfRes ρ) x = true ↔ Extends x ρ := by
  rw [evalTerm, List.all_eq_true]
  constructor
  · intro h i b hi
    have hmem : (⟨i, b⟩ : Literal n) ∈ termOfRes ρ := by
      unfold termOfRes
      rw [List.mem_filterMap]
      exact ⟨i, List.mem_finRange i, by simp [hi]⟩
    exact of_decide_eq_true (h ⟨i, b⟩ hmem)
  · intro hx ℓ hℓ
    unfold termOfRes at hℓ
    rw [List.mem_filterMap] at hℓ
    rcases hℓ with ⟨i, _, hi⟩
    cases hρi : ρ i with
    | none => simp [hρi] at hi
    | some b =>
        simp only [hρi, Option.map_some, Option.some.injEq] at hi
        subst hi
        exact decide_eq_true (hx i b hρi)

/-- **Sharpness / No-False-Negative Converse (`dnf_width_lt_iff_monochromatic_subcube`):**
A clean `w`-DNF `F` agrees with `lsb` on `enc '' Valid` **IF AND ONLY IF** every `k ∈ Valid` with
`lsb k = true` lies in a `(n - w)`-star subcube containing no `k' ∈ Valid` with `lsb k' = false`. -/
theorem dnf_width_lt_iff_monochromatic_subcube {n w : ℕ}
    (enc : ℕ → (Fin n → Bool)) (Valid : Finset ℕ) (lsb : ℕ → Bool) :
    (∃ F : DNF n, IsCleanDNF w F ∧ ∀ k ∈ Valid, evalDNF F (enc k) = lsb k) ↔
      (∀ k ∈ Valid, lsb k = true →
        ∃ τ : ResSpace n (n - w),
          Extends (enc k) τ.1 ∧
          ∀ k' ∈ Valid, Extends (enc k') τ.1 → lsb k' = true) := by
  classical
  constructor
  · rintro ⟨F, hclean, hcomp⟩ k hk hlsb
    have hFk : evalDNF F (enc k) = true := by rw [hcomp k hk, hlsb]
    rw [evalDNF, List.any_eq_true] at hFk
    rcases hFk with ⟨Ct, hCtF, hCtk⟩
    have hCt_len : Ct.length ≤ w := (hclean Ct hCtF).1
    have hCt_nod : (Ct.map Literal.var).Nodup := (hclean Ct hCtF).2
    let ρ₀ : Restriction n := fun _ => none
    have hρ₀_stars : (stars ρ₀).card = n := by simp [stars, ρ₀]
    have hCt_sat : ∀ ℓ ∈ Ct, enc k ℓ.var = ℓ.val := by
      intro ℓ hℓ
      rw [evalTerm, List.all_eq_true] at hCtk
      exact of_decide_eq_true (hCtk ℓ hℓ)
    obtain ⟨hcard_fix, hx_fix, hy_fix⟩ :=
      fixLits_spec Ct ρ₀ (enc k) (fun _ _ => rfl) hCt_nod hCt_sat (fun _ _ h => by simp [ρ₀] at h)
    have hle : n - w ≤ (stars (fixLits ρ₀ Ct)).card := by
      rw [hρ₀_stars] at hcard_fix; omega
    obtain ⟨τ, hkτ, hτfix⟩ := exists_refine_resSpace_preserving (fixLits ρ₀ Ct) (enc k) hx_fix hle
    refine ⟨τ, hkτ, fun k' hk' hk'τ => ?_⟩
    obtain ⟨_, hk'sat⟩ := hy_fix (enc k') (hτfix (enc k') hk'τ)
    have hCtk' : evalTerm Ct (enc k') = true := by
      rw [evalTerm, List.all_eq_true]
      intro ℓ hℓ
      exact decide_eq_true (hk'sat ℓ hℓ)
    have hFk' : evalDNF F (enc k') = true := by
      rw [evalDNF, List.any_eq_true]
      exact ⟨Ct, hCtF, hCtk'⟩
    rwa [hcomp k' hk'] at hFk'
  · intro hmono
    let pos : Finset ℕ := Valid.filter fun k => lsb k = true
    let F : DNF n :=
      pos.attach.toList.map fun ⟨k, hk⟩ =>
        have hk' := Finset.mem_filter.mp hk
        termOfRes (Classical.choose (hmono k hk'.1 hk'.2)).1
    refine ⟨F, ?_, ?_⟩
    · intro Ct hCt
      rcases List.mem_map.mp hCt with ⟨⟨k, hk⟩, _, rfl⟩
      dsimp only
      have hk' := Finset.mem_filter.mp hk
      have hlen := termOfRes_length (Classical.choose (hmono k hk'.1 hk'.2)).1
      rw [(Classical.choose (hmono k hk'.1 hk'.2)).2] at hlen
      exact ⟨by omega, termOfRes_nodup _⟩
    · intro k hk
      cases hlsb : lsb k
      · rw [Bool.eq_false_iff]
        intro htrue
        rw [evalDNF, List.any_eq_true] at htrue
        rcases htrue with ⟨Ct, hCtF, hCtk⟩
        rcases List.mem_map.mp hCtF with ⟨⟨k₁, hk₁⟩, _, rfl⟩
        have hk₁' := Finset.mem_filter.mp hk₁
        have hspec := Classical.choose_spec (hmono k₁ hk₁'.1 hk₁'.2)
        have hext : Extends (enc k) (Classical.choose (hmono k₁ hk₁'.1 hk₁'.2)).1 :=
          (evalTerm_termOfRes_iff _ _).mp hCtk
        have htrue_k : lsb k = true := hspec.2 k hk hext
        rw [hlsb] at htrue_k
        simp at htrue_k
      · rw [evalDNF, List.any_eq_true]
        have hkpos : k ∈ pos := Finset.mem_filter.mpr ⟨hk, hlsb⟩
        have hspec := Classical.choose_spec (hmono k hk hlsb)
        refine ⟨termOfRes (Classical.choose (hmono k hk hlsb)).1, ?_, ?_⟩
        · exact List.mem_map.mpr ⟨⟨k, hkpos⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
        · exact (evalTerm_termOfRes_iff _ _).mpr hspec.1

/-! ## 4. Unconditional Concrete `secp256k1` DNF Width-2 Floor & Compressed Key Bijection -/

private theorem ptY_one : ptY 1 = (Secp256k1.Gy : ZMod Secp256k1.p) := by
  unfold ptY
  rw [one_nsmul]
  rfl

private theorem ptY_lam : ptY Secp256k1.lam = (Secp256k1.Gy : ZMod Secp256k1.p) := by
  unfold ptY
  rw [Secp256k1.glv_on_G]
  rfl

private theorem encodeCompressedSecp_one_sign :
    encodeCompressedSecp 1 ⟨256, by decide⟩ = false := by
  simp only [encodeCompressedSecp, lt_self_iff_false, ↓reduceIte, ptY_one]
  have hGy_lt : Secp256k1.Gy < Secp256k1.p := by decide
  rw [ZMod.val_natCast_of_lt hGy_lt]
  decide

private theorem encodeCompressedSecp_lam_sign :
    encodeCompressedSecp Secp256k1.lam ⟨256, by decide⟩ = false := by
  simp only [encodeCompressedSecp, lt_self_iff_false, ↓reduceIte, ptY_lam]
  have hGy_lt : Secp256k1.Gy < Secp256k1.p := by decide
  rw [ZMod.val_natCast_of_lt hGy_lt]
  decide

/-- **Zero-Cost GLV 4-Witness Theorem (`secp256k1_all_four_sign_lsb_classes`):**
Using `Secp256k1.glv_on_G` (`lam • G = (β·Gx, Gy)`) and the evenness of `lam` and `Gy`,
the four scalars `{1, n - 1, lam, n - lam}` hit all four `(y_parity, k % 2)` combinations
on Bitcoin's `secp256k1` with zero scalar-multiplication computation. -/
theorem secp256k1_all_four_sign_lsb_classes (signBit lsbBit : Bool) :
    ∃ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      encodeCompressedSecp k ⟨256, by decide⟩ = signBit ∧
      decide (k % 2 = 1) = lsbBit := by
  cases signBit <;> cases lsbBit
  · -- `(false, false)` witnessed by `k = lam`
    refine ⟨Secp256k1.lam, Finset.mem_Icc.mpr (by decide), encodeCompressedSecp_lam_sign, by decide⟩
  · -- `(false, true)` witnessed by `k = 1`
    refine ⟨1, Finset.mem_Icc.mpr (by decide), encodeCompressedSecp_one_sign, by decide⟩
  · -- `(true, false)` witnessed by `k = n - 1`
    refine ⟨Secp256k1.n - 1, Finset.mem_Icc.mpr (by decide), ?_, by decide⟩
    rw [encodeCompressedSecp_neg (by decide) (by decide)]
    simp only [↓reduceIte, encodeCompressedSecp_one_sign]
    rfl
  · -- `(true, true)` witnessed by `k = n - lam`
    refine ⟨Secp256k1.n - Secp256k1.lam, Finset.mem_Icc.mpr (by decide), ?_, by decide⟩
    rw [encodeCompressedSecp_neg (by decide) (by decide)]
    simp only [↓reduceIte, encodeCompressedSecp_lam_sign]
    rfl

/-- **Every Satisfiable Term in Any `secp256k1` LSB DNF Reads Both Bit `256` AND an `x`-Bit `< 256`:**
Unconditionally for every 257-bit DNF `F` computing `decide (k % 2 = 1)` on all valid compressed
`secp256k1` keys `Icc 1 (n - 1)`, every term `C ∈ F` satisfied by at least one valid key must
contain BOTH a literal on bit `256` (`y`-parity) AND at least one literal on an `x`-coordinate
bit `< 256`. -/
theorem secp256k1_lsb_dnf_reads_x_and_sign (F : DNF 257)
    (hcomp : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      evalDNF F (encodeCompressedSecp k) = decide (k % 2 = 1))
    (C : Term 257) (hCF : C ∈ F)
    (k : ℕ) (hk : k ∈ Finset.Icc 1 (Secp256k1.n - 1))
    (hsat : evalTerm C (encodeCompressedSecp k) = true) :
    (∃ ℓ_s ∈ C, ℓ_s.var = ⟨256, by decide⟩) ∧
    (∃ ℓ_x ∈ C, ℓ_x.var.val < 256) := by
  refine ⟨secp256k1_lsb_dnf_reads_sign F hcomp C hCF k hk hsat, ?_⟩
  by_contra hno_x
  push Not at hno_x
  have hall_sign : ∀ ℓ ∈ C, ℓ.var = ⟨256, by decide⟩ := by
    intro ℓ hℓ
    have hge : 256 ≤ ℓ.var.val := hno_x ℓ hℓ
    have hlt : ℓ.var.val < 257 := ℓ.var.isLt
    exact Fin.ext (by dsimp; omega)
  let signBit := encodeCompressedSecp k ⟨256, by decide⟩
  obtain ⟨k₀, hk₀, hk₀_sign, hk₀_lsb⟩ := secp256k1_all_four_sign_lsb_classes signBit false
  have hsat₀ : evalTerm C (encodeCompressedSecp k₀) = true := by
    rw [evalTerm, List.all_eq_true] at hsat ⊢
    intro ℓ hℓ
    have hvar := hall_sign ℓ hℓ
    have h1 := hsat ℓ hℓ
    rw [hvar] at h1 ⊢
    rw [hk₀_sign]
    exact h1
  have hFk₀ : evalDNF F (encodeCompressedSecp k₀) = true := by
    rw [evalDNF, List.any_eq_true]
    exact ⟨C, hCF, hsat₀⟩
  rw [hcomp k₀ hk₀, hk₀_lsb] at hFk₀
  simp at hFk₀

/-- **Unconditional Concrete `secp256k1` DNF Width-2 Floor (`secp256k1_lsb_dnf_width_ge_2`):**
Every satisfiable term in any 257-bit DNF computing `secp256k1` private-key LSB on `Icc 1 (n - 1)`
must have length **`2 ≤ C.length`** (no `Nodup` hypothesis needed!). -/
theorem secp256k1_lsb_dnf_width_ge_2 (F : DNF 257)
    (hcomp : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      evalDNF F (encodeCompressedSecp k) = decide (k % 2 = 1))
    (C : Term 257) (hCF : C ∈ F)
    (k : ℕ) (hk : k ∈ Finset.Icc 1 (Secp256k1.n - 1))
    (hsat : evalTerm C (encodeCompressedSecp k) = true) :
    2 ≤ C.length := by
  obtain ⟨⟨ℓ_s, hℓs, hvar_s⟩, ⟨ℓ_x, hℓx, hvar_x⟩⟩ :=
    secp256k1_lsb_dnf_reads_x_and_sign F hcomp C hCF k hk hsat
  have hne : ℓ_s ≠ ℓ_x := by
    intro heq
    subst heq
    rw [hvar_s] at hvar_x
    simp at hvar_x
  cases C with
  | nil => simp at hℓs
  | cons a rest =>
      cases rest with
      | nil =>
          simp only [List.mem_singleton] at hℓs hℓx
          exact absurd (hℓs.trans hℓx.symm) hne
      | cons b tail =>
          simp

/-- **Exact Bijection Between Scalars, Non-Zero Subgroup Points, and Compressed `secp256k1` Keys:**
The three sets `Icc 1 (n - 1)`, `{P : Secp256k1.Subgroup | P ≠ 0}`, and
`encodeCompressedSecp '' Icc 1 (n - 1)` stand in canonical commuting bijection. -/
theorem secp256k1_compressed_key_valid_on_subgroup :
    Set.BijOn (fun k : ℕ => k • Secp256k1.gen)
      (Finset.Icc 1 (Secp256k1.n - 1) : Set ℕ)
      {P : Secp256k1.Subgroup | P ≠ 0} ∧
    Set.BijOn encodeCompressedSecp
      (Finset.Icc 1 (Secp256k1.n - 1) : Set ℕ)
      (encodeCompressedSecp '' (Finset.Icc 1 (Secp256k1.n - 1) : Set ℕ)) ∧
    Set.BijOn encodeCompressedSecpPoint
      {P : Secp256k1.Subgroup | P ≠ 0}
      (encodeCompressedSecp '' (Finset.Icc 1 (Secp256k1.n - 1) : Set ℕ)) := by
  have hn1 : 1 < Secp256k1.n := by decide
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩⟩
  · -- MapsTo: `k ∈ Icc 1 (n - 1) → k • gen ≠ 0`
    intro k hk
    simp only [Finset.mem_coe, Finset.mem_Icc] at hk
    simp only [Set.mem_ofPred_eq]
    intro h0
    have hd := secpDlog_nsmul_gen (k := k) (by omega)
    rw [h0, secpDlog_zero] at hd
    omega
  · -- InjOn: `k₁ • gen = k₂ • gen → k₁ = k₂`
    intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
    dsimp only at heq
    have h1 := secpDlog_nsmul_gen (k := k₁) (by omega)
    have h2 := secpDlog_nsmul_gen (k := k₂) (by omega)
    rw [← h1, ← h2, heq]
  · -- SurjOn: every `P ≠ 0` equals `(secpDlog P) • gen` with `secpDlog P ∈ Icc 1 (n - 1)`
    intro P hP
    simp only [Set.mem_ofPred_eq] at hP
    refine ⟨secpDlog P, ?_, secpDlog_smul_gen P⟩
    simp only [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨secpDlog_pos_of_ne_zero hP, Nat.le_sub_one_of_lt (secpDlog_lt P)⟩
  · -- `BijOn encodeCompressedSecp` onto its image
    exact encodeCompressedSecp_injOn.bijOn_image
  · -- MapsTo: `P ≠ 0 → encodeCompressedSecpPoint P ∈ encodeCompressedSecp '' Icc 1 (n - 1)`
    intro P hP
    simp only [Set.mem_ofPred_eq] at hP
    refine ⟨secpDlog P, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_Icc]
      exact ⟨secpDlog_pos_of_ne_zero hP, Nat.le_sub_one_of_lt (secpDlog_lt P)⟩
    · simp [encodeCompressedSecpPoint, hP]
  · -- InjOn: follows from global injectivity of `encodeCompressedSecpPoint`
    exact encodeCompressedSecpPoint_injective.injOn
  · -- SurjOn: every `encodeCompressedSecp k` (`k ∈ Icc 1 (n - 1)`) is `encodeCompressedSecpPoint (k • gen)`
    rintro _ ⟨k, hk, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_Icc] at hk
    have hne : k • Secp256k1.gen ≠ 0 := by
      intro h0
      have hd := secpDlog_nsmul_gen (k := k) (by omega)
      rw [h0, secpDlog_zero] at hd
      omega
    refine ⟨k • Secp256k1.gen, hne, ?_⟩
    simp [encodeCompressedSecpPoint, hne, secpDlog_nsmul_gen (k := k) (by omega)]

/-! ## 5. Depth-0 Binary `MOD_3` Padding Embedding (`padBase4`, `mod3_not_in_AC0`, `divBy3_not_in_AC0`) -/

/-- Base-4 zero-padding embedding: maps `x : Fin m → Bool` to `Fin (2 * m) → Bool` by placing
`x i` at even bit position `2 * i` and `false` at odd bit position `2 * i + 1`. -/
def padBase4 {m : ℕ} (x : Fin m → Bool) : Fin (2 * m) → Bool :=
  fun j =>
    if j.val % 2 = 0 then x ⟨j.val / 2, by omega⟩
    else false

/-- Exact integer decoding of `padBase4 x`: `∑ i : Fin m, if x i then 4 ^ i else 0`. -/
theorem decodeNat_padBase4 {m : ℕ} (x : Fin m → Bool) :
    decodeNat (padBase4 x) = ∑ i : Fin m, if x i then 4 ^ i.val else 0 := by
  unfold decodeNat
  let ev : Finset (Fin (2 * m)) := Finset.univ.filter fun j : Fin (2 * m) => j.val % 2 = 0
  have hsub : (∑ j : Fin (2 * m), if padBase4 x j then 2 ^ j.val else 0) =
      ∑ j ∈ ev, if padBase4 x j then 2 ^ j.val else 0 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ ev)
    intro j _ hnot
    have hodd : j.val % 2 ≠ 0 := by
      simpa [ev] using hnot
    simp [padBase4, hodd]
  rw [hsub]
  symm
  refine Finset.sum_bij (fun (i : Fin m) _ => (⟨2 * i.val, by omega⟩ : Fin (2 * m))) ?_ ?_ ?_ ?_
  · intro i _
    simp [ev]
  · intro i₁ _ i₂ _ heq
    have hval : 2 * i₁.val = 2 * i₂.val := congrArg Fin.val heq
    exact Fin.ext (by omega)
  · intro j hj
    have hev : j.val % 2 = 0 := (Finset.mem_filter.mp hj).2
    refine ⟨⟨j.val / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  · intro i _
    have hmod : (2 * i.val) % 2 = 0 := by omega
    have hpow : 2 ^ (2 * i.val) = 4 ^ i.val := by
      rw [pow_mul]; norm_num
    simp [padBase4, hmod, hpow]

private theorem four_pow_mod_three (k : ℕ) : 4 ^ k % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]

/-- **Base-4 Padding Modulo-3 Identity (`padBase4_mod_three`):**
Because `2 ^ (2 * i) = 4 ^ i ≡ 1 (mod 3)`, the integer decoded from `padBase4 x` has the exact
same residue modulo `3` as the Hamming weight of `x`. -/
theorem padBase4_mod_three {m : ℕ} (x : Fin m → Bool) :
    decodeNat (padBase4 x) % 3 = ((List.finRange m).countP fun i => x i) % 3 := by
  rw [decodeNat_padBase4, countP_finRange_eq_card_filter]
  rw [Finset.sum_nat_mod]
  have hcongr : (∑ i : Fin m, (if x i then 4 ^ i.val else 0) % 3) =
      ∑ i : Fin m, (if x i then 1 else 0) % 3 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    cases hx : x i <;> simp [four_pow_mod_three]
  rw [hcongr, ← Finset.sum_nat_mod]
  congr 1
  simp

/-- The `MOD_3` Boolean function on `m` bits: returns `true` iff the Hamming weight of `x` is
divisible by `3`. -/
def mod3Fn (m : ℕ) (x : Fin m → Bool) : Bool :=
  decide (((List.finRange m).countP fun i => x i) % 3 = 0)

private theorem card_filter_set_true {m : ℕ} (y : Fin m → Bool) {v : Fin m} (hv : y v = false) :
    (Finset.univ.filter fun i : Fin m => (if i = v then true else y i) = true).card =
      (Finset.univ.filter fun i : Fin m => y i = true).card + 1 := by
  have heq : (Finset.univ.filter fun i : Fin m => (if i = v then true else y i) = true) =
      insert v (Finset.univ.filter fun i : Fin m => y i = true) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases h : i = v
    · subst h; simp
    · simp [h]
  rw [heq, Finset.card_insert_of_notMem]
  simp [hv]

private theorem mod3Fn_mixes_on_two_stars {m : ℕ} (x : Fin m → Bool) {u v : Fin m} (huv : u ≠ v) :
    (∃ y : Fin m → Bool, (∀ i, i ≠ u → i ≠ v → y i = x i) ∧ mod3Fn m y = false) ∧
    (∃ y : Fin m → Bool, (∀ i, i ≠ u → i ≠ v → y i = x i) ∧ mod3Fn m y = true) := by
  let y00 : Fin m → Bool := fun i => if i = u then false else if i = v then false else x i
  let y10 : Fin m → Bool := fun i => if i = u then true else y00 i
  let y11 : Fin m → Bool := fun i => if i = v then true else y10 i
  have hy00_u : y00 u = false := by simp [y00]
  have hy10_v : y10 v = false := by simp [y10, y00, huv.symm]
  have hw10 : (Finset.univ.filter fun i : Fin m => y10 i = true).card =
      (Finset.univ.filter fun i : Fin m => y00 i = true).card + 1 :=
    card_filter_set_true y00 hy00_u
  have hw11 : (Finset.univ.filter fun i : Fin m => y11 i = true).card =
      (Finset.univ.filter fun i : Fin m => y00 i = true).card + 2 := by
    rw [card_filter_set_true y10 hy10_v, hw10]
  have hagr00 : ∀ i, i ≠ u → i ≠ v → y00 i = x i := fun i hu hv => by simp [y00, hu, hv]
  have hagr10 : ∀ i, i ≠ u → i ≠ v → y10 i = x i := fun i hu hv => by simp [y10, y00, hu, hv]
  have hagr11 : ∀ i, i ≠ u → i ≠ v → y11 i = x i := fun i hu hv => by simp [y11, y10, y00, hu, hv]
  set w := (Finset.univ.filter fun i : Fin m => y00 i = true).card
  have hmod00 : mod3Fn m y00 = decide (w % 3 = 0) := by
    simp [mod3Fn, countP_finRange_eq_card_filter, w]
  have hmod10 : mod3Fn m y10 = decide ((w + 1) % 3 = 0) := by
    simp [mod3Fn, countP_finRange_eq_card_filter, hw10, w]
  have hmod11 : mod3Fn m y11 = decide ((w + 2) % 3 = 0) := by
    simp [mod3Fn, countP_finRange_eq_card_filter, hw11, w]
  have hlt3 : w % 3 < 3 := Nat.mod_lt w (by decide)
  by_cases h0 : w % 3 = 0
  · refine ⟨⟨y10, hagr10, ?_⟩, ⟨y00, hagr00, ?_⟩⟩
    · rw [hmod10]; exact decide_eq_false (by omega)
    · rw [hmod00]; exact decide_eq_true h0
  · by_cases h1 : w % 3 = 1
    · refine ⟨⟨y00, hagr00, ?_⟩, ⟨y11, hagr11, ?_⟩⟩
      · rw [hmod00]; exact decide_eq_false h0
      · rw [hmod11]; exact decide_eq_true (by omega)
    · refine ⟨⟨y00, hagr00, ?_⟩, ⟨y10, hagr10, ?_⟩⟩
      · rw [hmod00]; exact decide_eq_false h0
      · rw [hmod10]; exact decide_eq_true (by omega)

/-- **Unconditional Exponential Depth-`d` `AC⁰` Lower Bound for `MOD_3` (`mod3_not_in_AC0`):**
Using `p_final = s + 2` (since flipping `0`, `1`, or `2` stars in any `2`-star subcube hits all
three residues modulo `3`), every depth-`d` (`d ≥ 2`) layered-DAG `AC⁰` circuit computing
`mod3Fn m` must have **`2 ^ s ≤ C.size`** whenever `1 ≤ s` and
`32 * (32 * s)^(d - 2) * (s + 2) ≤ m`. -/
theorem mod3_not_in_AC0 {m d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s)
    (hbudget : 32 * (32 * s) ^ (d - 2) * (s + 2) ≤ m)
    (C : AC0Circuit m d) (hcomp : ∀ x : Fin m → Bool, C.eval x = mod3Fn m x) :
    2 ^ s ≤ C.size := by
  refine ac0_floor_of_subcube_sensitive hd hs (by omega) hbudget (mod3Fn m) ?_ C hcomp
  intro ρ F negOut hclean
  by_cases hsat : ∃ x, Extends x ρ.1 ∧ evalDNF F x = true
  · rcases hsat with ⟨x, hx, hFx⟩
    rw [evalDNF, List.any_eq_true] at hFx
    rcases hFx with ⟨Ct, hCtF, hCtx⟩
    have hCt_len : Ct.length ≤ s := (hclean Ct hCtF).1
    let used : Finset (Fin m) := (Ct.map Literal.var).toFinset
    have hused_le : used.card ≤ s := le_trans (List.toFinset_card_le _) (by simpa using hCt_len)
    have hdiff_ge : 2 ≤ (stars ρ.1 \ used).card := by
      have hcard : (stars ρ.1).card - used.card ≤ (stars ρ.1 \ used).card :=
        Finset.le_card_sdiff used (stars ρ.1)
      rw [ρ.2] at hcard
      omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (stars ρ.1 \ used).card)
    rw [Finset.mem_sdiff] at hu hv
    have hu_star : ρ.1 u = none := (Finset.mem_filter.mp hu.1).2
    have hv_star : ρ.1 v = none := (Finset.mem_filter.mp hv.1).2
    have huv_notused : ∀ ℓ ∈ Ct, ℓ.var ≠ u ∧ ℓ.var ≠ v := by
      intro ℓ hℓ
      refine ⟨fun heq => hu.2 (List.mem_toFinset.mpr (heq ▸ List.mem_map_of_mem hℓ)),
        fun heq => hv.2 (List.mem_toFinset.mpr (heq ▸ List.mem_map_of_mem hℓ))⟩
    obtain ⟨⟨y₀, hagr₀, hmod₀⟩, ⟨y₁, hagr₁, hmod₁⟩⟩ := mod3Fn_mixes_on_two_stars x huv
    have hlift : ∀ y : Fin m → Bool, (∀ i, i ≠ u → i ≠ v → y i = x i) →
        Extends y ρ.1 ∧ evalDNF F y = true := by
      intro y hagr
      refine ⟨fun i b hi => ?_, ?_⟩
      · have hiu : i ≠ u := fun h => by subst h; rw [hu_star] at hi; simp at hi
        have hiv : i ≠ v := fun h => by subst h; rw [hv_star] at hi; simp at hi
        rw [hagr i hiu hiv]
        exact hx i b hi
      · rw [evalDNF, List.any_eq_true]
        refine ⟨Ct, hCtF, ?_⟩
        rw [evalTerm, List.all_eq_true] at hCtx ⊢
        intro ℓ hℓ
        obtain ⟨h1, h2⟩ := huv_notused ℓ hℓ
        rw [hagr ℓ.var h1 h2]
        exact hCtx ℓ hℓ
    obtain ⟨hy₀ρ, hy₀F⟩ := hlift y₀ hagr₀
    obtain ⟨hy₁ρ, hy₁F⟩ := hlift y₁ hagr₁
    by_cases hneg : negOut = true
    · refine ⟨y₁, hy₁ρ, ?_⟩
      rw [hmod₁, hneg, hy₁F]; decide
    · have hnegf : negOut = false := Bool.eq_false_iff.mpr hneg
      refine ⟨y₀, hy₀ρ, ?_⟩
      rw [hmod₀, hnegf, hy₀F]; decide
  · push Not at hsat
    have hF_false : ∀ y, Extends y ρ.1 → evalDNF F y = false := fun y hy =>
      Bool.eq_false_iff.mpr (hsat y hy)
    let x₀ : Fin m → Bool := fun i => match ρ.1 i with | some b => b | none => false
    have hx₀ : Extends x₀ ρ.1 := fun i b hi => by simp [x₀, hi]
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by rw [ρ.2]; omega : 1 < (stars ρ.1).card)
    have hu_star : ρ.1 u = none := (Finset.mem_filter.mp hu).2
    have hv_star : ρ.1 v = none := (Finset.mem_filter.mp hv).2
    obtain ⟨⟨y₀, hagr₀, hmod₀⟩, ⟨y₁, hagr₁, hmod₁⟩⟩ := mod3Fn_mixes_on_two_stars x₀ huv
    have hext : ∀ y : Fin m → Bool, (∀ i, i ≠ u → i ≠ v → y i = x₀ i) → Extends y ρ.1 := by
      intro y hagr i b hi
      have hiu : i ≠ u := fun h => by subst h; rw [hu_star] at hi; simp at hi
      have hiv : i ≠ v := fun h => by subst h; rw [hv_star] at hi; simp at hi
      rw [hagr i hiu hiv]
      exact hx₀ i b hi
    have hy₀ρ := hext y₀ hagr₀
    have hy₁ρ := hext y₁ hagr₁
    by_cases hneg : negOut = true
    · refine ⟨y₀, hy₀ρ, ?_⟩
      rw [hmod₀, hneg, hF_false y₀ hy₀ρ]; decide
    · have hnegf : negOut = false := Bool.eq_false_iff.mpr hneg
      refine ⟨y₁, hy₁ρ, ?_⟩
      rw [hmod₁, hnegf, hF_false y₁ hy₁ρ]; decide

/-- Depth-0 input substitution implementing `padBase4`: even bit `2 * i` reads `x i`,
odd bit `2 * i + 1` is constant `false`. -/
def padBase4Sub (m : ℕ) : Fin (2 * m) → InputLit m :=
  fun j =>
    if j.val % 2 = 0 then .pos ⟨j.val / 2, by omega⟩
    else .const false

private theorem eval_padBase4Sub {m : ℕ} (x : Fin m → Bool) :
    (fun j => (padBase4Sub m j).eval x) = padBase4 x := by
  funext j
  simp only [padBase4Sub, padBase4]
  split_ifs <;> rfl

/-- **Unconditional Binary Divisibility-by-3 `AC⁰` Exponential Lower Bound (`divBy3_not_in_AC0`):**
Via `AC0Circuit.substInput` with zero gate/depth overhead, every depth-`d` (`d ≥ 2`) layered-DAG
`AC⁰` circuit testing `N % 3 = 0` on `2m`-bit binary integers must have **`2 ^ s ≤ C.size`**
whenever `1 ≤ s` and `32 * (32 * s)^(d - 2) * (s + 2) ≤ m`. -/
theorem divBy3_not_in_AC0 {m d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s)
    (hbudget : 32 * (32 * s) ^ (d - 2) * (s + 2) ≤ m)
    (C : AC0Circuit (2 * m) d)
    (hcomp : ∀ bits : Fin (2 * m) → Bool, C.eval bits = decide (decodeNat bits % 3 = 0)) :
    2 ^ s ≤ C.size := by
  let C' : AC0Circuit m d := AC0Circuit.substInput C (padBase4Sub m)
  have hcomp' : ∀ x : Fin m → Bool, C'.eval x = mod3Fn m x := by
    intro x
    change (AC0Circuit.substInput C (padBase4Sub m)).eval x = _
    rw [eval_substInput, eval_padBase4Sub, hcomp, padBase4_mod_three]
    rfl
  have hlb := mod3_not_in_AC0 hd hs hbudget C' hcomp'
  rwa [size_substInput] at hlb

/-! ## 6. Wave 4 Synergy: `AC⁰[q]` / `AC⁰[2]` Pullbacks & Unconditional Full-Curve Keyspace Bijection -/

private theorem evalWire_mod_base_toBaseWire {m q : ℕ} (x : Fin m → Bool) (ℓ : InputLit m) :
    (AC0ModDAG.base (n := m) (q := q)).evalWire x ℓ.toBaseWire = ℓ.eval x := by
  cases ℓ with
  | pos i =>
      simp only [InputLit.toBaseWire, AC0ModDAG.evalWire, InputLit.eval, i.isLt, ↓reduceDIte]
  | neg i =>
      have h1 : ¬ (m + i.val < m) := by omega
      have h2 : m + i.val < 2 * m := by omega
      simp only [InputLit.toBaseWire, AC0ModDAG.evalWire, InputLit.eval, h1, h2, ↓reduceDIte]
      have hidx : (⟨m + i.val - m, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
      rw [hidx]
  | const b =>
      cases b
      · have h1 : ¬ (2 * m < m) := by omega
        simp [InputLit.toBaseWire, AC0ModDAG.evalWire, InputLit.eval, h1]
      · have h1 : ¬ (2 * m + 1 < m) := by omega
        have h2 : ¬ (2 * m + 1 < 2 * m) := by omega
        simp [InputLit.toBaseWire, AC0ModDAG.evalWire, InputLit.eval, h1, h2]

private theorem evalWire_mod_base_remapBaseWire {N m q : ℕ} (σ : Fin N → InputLit m)
    (x : Fin m → Bool) (i : Fin (2 * N + 2)) :
    (AC0ModDAG.base (n := m) (q := q)).evalWire x (remapBaseWire σ i) =
      (AC0ModDAG.base (n := N) (q := q)).evalWire (fun j => (σ j).eval x) i := by
  unfold remapBaseWire
  split_ifs with h1 h2 h3
  · rw [evalWire_mod_base_toBaseWire]
    simp only [AC0ModDAG.evalWire, h1, ↓reduceDIte]
  · rw [evalWire_mod_base_toBaseWire, InputLit.eval_not]
    simp only [AC0ModDAG.evalWire, h1, h2, ↓reduceDIte]
  · rw [evalWire_mod_base_toBaseWire]
    simp only [AC0ModDAG.evalWire, h1, h2, ↓reduceDIte]
    simp only [h3, ↓reduceIte, InputLit.eval]
  · rw [evalWire_mod_base_toBaseWire]
    simp only [AC0ModDAG.evalWire, h1, h2, ↓reduceDIte]
    simp only [h3, ↓reduceIte, InputLit.eval]

/-- Depth-0 input substitution pullback on any layered `AC0ModDAG` of depth `d + 1 ≥ 1`:
rewires only the base-layer indices at layer `1`, preserving exact depth, modulus `q`, and size. -/
def AC0ModDAG.substInput {N m : ℕ} :
    ∀ {d q w : ℕ}, AC0ModDAG N (d + 1) q w → (Fin N → InputLit m) → AC0ModDAG m (d + 1) q w
  | 0, _, _, .layer .base L, σ =>
      .layer .base
        { kind := L.kind
          inputs := fun g => (L.inputs g).map (remapBaseWire σ) }
  | _ + 1, _, _, .layer prev L, σ =>
      .layer (AC0ModDAG.substInput prev σ) L

private theorem AC0ModDAG.size_substInput {N m : ℕ} :
    ∀ {d q w : ℕ} (C : AC0ModDAG N (d + 1) q w) (σ : Fin N → InputLit m),
      (AC0ModDAG.substInput C σ).size = C.size
  | 0, _, _, .layer .base _, _ => rfl
  | _ + 1, _, _, .layer prev _, σ => by
      simp only [AC0ModDAG.substInput, AC0ModDAG.size, AC0ModDAG.size_substInput prev σ]

private theorem AC0ModDAG.evalWire_substInput {N m : ℕ} (σ : Fin N → InputLit m)
    (x : Fin m → Bool) :
    ∀ {d q w : ℕ} (C : AC0ModDAG N (d + 1) q w) (g : Fin w),
      (AC0ModDAG.substInput C σ).evalWire x g = C.evalWire (fun j => (σ j).eval x) g
  | 0, q, _, .layer .base L, g => by
      change AC0ModLayer.eval q
          { kind := L.kind, inputs := fun g' => (L.inputs g').map (remapBaseWire σ) }
          ((AC0ModDAG.base (n := m) (q := q)).evalWire x) g =
        AC0ModLayer.eval q L
          ((AC0ModDAG.base (n := N) (q := q)).evalWire (fun j => (σ j).eval x)) g
      simp only [AC0ModLayer.eval]
      have hfun : (fun i => (AC0ModDAG.base (n := m) (q := q)).evalWire x (remapBaseWire σ i)) =
          (fun i => (AC0ModDAG.base (n := N) (q := q)).evalWire (fun j => (σ j).eval x) i) :=
        funext (evalWire_mod_base_remapBaseWire σ x)
      cases L.kind g <;> dsimp only
      · rw [List.any_map]; exact congrArg (fun f => (L.inputs g).any f) hfun
      · rw [List.all_map]; exact congrArg (fun f => (L.inputs g).all f) hfun
      · have hcnt : ((L.inputs g).map (remapBaseWire σ)).countP
            (fun w => (AC0ModDAG.base (n := m) (q := q)).evalWire x w) =
            (L.inputs g).countP
            (fun w => (AC0ModDAG.base (n := N) (q := q)).evalWire (fun j => (σ j).eval x) w) := by
          rw [List.countP_map]
          exact congrArg (fun f => (L.inputs g).countP f) hfun
        exact congrArg (fun k => decide (k % q ≠ 0)) hcnt
  | _ + 1, q, _, .layer prev L, g => by
      change AC0ModLayer.eval q L ((AC0ModDAG.substInput prev σ).evalWire x) g =
        AC0ModLayer.eval q L (prev.evalWire (fun j => (σ j).eval x)) g
      simp only [AC0ModLayer.eval]
      have hfun : (fun i => (AC0ModDAG.substInput prev σ).evalWire x i) =
          (fun i => prev.evalWire (fun j => (σ j).eval x) i) :=
        funext fun i => AC0ModDAG.evalWire_substInput σ x prev i
      cases L.kind g <;> dsimp only
      · exact congrArg (fun f => (L.inputs g).any f) hfun
      · exact congrArg (fun f => (L.inputs g).all f) hfun
      · exact congrArg (fun f => decide ((L.inputs g).countP f % q ≠ 0)) hfun

theorem ac0ModDAG_zero_width {N q w : ℕ} (C : AC0ModDAG N 0 q w) : w = 2 * N + 2 := by
  cases C; rfl

theorem ac0ModCircuit_zero_false {N q : ℕ} (C : AC0ModCircuit N 0 q) : False := by
  have h := ac0ModDAG_zero_width C
  omega

/-- Depth-0 input substitution pullback on any `AC0ModCircuit N d q`, preserving exact depth `d`,
modulus `q`, and gate count `C.size`. -/
def AC0ModCircuit.substInput {N m d q : ℕ} (C : AC0ModCircuit N d q)
    (σ : Fin N → InputLit m) : AC0ModCircuit m d q :=
  match d, C with
  | 0, C => False.elim (ac0ModCircuit_zero_false C)
  | _ + 1, C => AC0ModDAG.substInput C σ

theorem size_substInput_mod {N m d q : ℕ} (C : AC0ModCircuit N d q)
    (σ : Fin N → InputLit m) :
    (AC0ModCircuit.substInput C σ).size = C.size := by
  cases d with
  | zero => exact False.elim (ac0ModCircuit_zero_false C)
  | succ d' => exact AC0ModDAG.size_substInput C σ

theorem eval_substInput_mod {N m d q : ℕ} (C : AC0ModCircuit N d q)
    (σ : Fin N → InputLit m) (x : Fin m → Bool) :
    (AC0ModCircuit.substInput C σ).eval x = C.eval (fun j => (σ j).eval x) := by
  cases d with
  | zero => exact False.elim (ac0ModCircuit_zero_false C)
  | succ d' => exact AC0ModDAG.evalWire_substInput σ x C 0

private theorem zmod2_add_one_ne_not (a : ZMod 2) (b : Bool) :
    (1 + a ≠ boolToZMod (!b)) ↔ (a ≠ boolToZMod b) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have ha : a = 0 ∨ a = 1 := by
    have hv : a.val < 2 := ZMod.val_lt a
    have h01 : a.val = 0 ∨ a.val = 1 := by omega
    rcases h01 with h0 | h1
    · left; rw [← ZMod.natCast_zmod_val a, h0]; rfl
    · right; rw [← ZMod.natCast_zmod_val a, h1]; rfl
  rcases ha with rfl | rfl <;> cases b <;> simp [boolToZMod, h11]

/-- **Unconditional Binary Divisibility-by-3 `AC⁰[2]` Lower Bound (With Unbounded `XOR` Gates!):**
Via depth-0 base-4 zero-padding (`padBase4Sub`) and `AC0ModFloor.mod3_poly_inapprox`, every
depth-`d` layered-DAG `AC⁰[2]` circuit (with unbounded `OR`, `AND`, and `XOR` gates!) testing
`N % 3 = 0` on `2 * (n + 1)`-bit binary integers must have **`2 ^ r ≤ 16 * C.size`** whenever
`1 ≤ r` and `16 * (r ^ d + 1) ^ 2 < n`. -/
theorem divBy3_not_in_AC0Xor {n d r : ℕ} (hr : 1 ≤ r)
    (hn : 16 * (r ^ d + 1) ^ 2 < n)
    (C : AC0ModCircuit (2 * (n + 1)) d 2)
    (hcomp : ∀ bits : Fin (2 * (n + 1)) → Bool,
      C.eval bits = decide (decodeNat bits % 3 = 0)) :
    2 ^ r ≤ 16 * C.size := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let C' : AC0ModCircuit (n + 1) d 2 := AC0ModCircuit.substInput C (padBase4Sub (n + 1))
  have hcomp' : ∀ x : Fin (n + 1) → Bool, C'.eval x = mod3Fn (n + 1) x := by
    intro x
    change (AC0ModCircuit.substInput C (padBase4Sub (n + 1))).eval x = _
    rw [eval_substInput_mod, eval_padBase4Sub, hcomp, padBase4_mod_three]
    rfl
  have hlb : 2 ^ r ≤ 16 * C'.size := by
    have h := ac0mod_floor_of_poly_inapprox (q := 2) (denom := 16) (num := 2) (circErr := 1)
      hr (by decide) (mod3Fn (n + 1))
      (fun P hdeg => by
        have hdeg' : P.totalDegree ≤ r ^ d := by simpa using hdeg
        -- Flip `P` to `1 + P` in `ZMod 2`: same degree, exact bijection with `modRFn 3 (n + 1)`!
        let P' : MvPolynomial (Fin (n + 1)) (ZMod 2) := 1 + P
        have hdegP' : P'.totalDegree ≤ r ^ d := by
          refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ hdeg')
          simp
        have h8 := mod3_poly_inapprox hn P' hdegP'
        have hfilt :
            (Finset.univ.filter fun z : Fin (n + 1) → Bool =>
              P'.eval (boolToZMod ∘ z) ≠ boolToZMod (modRFn 3 (n + 1) z)) =
            (Finset.univ.filter fun z : Fin (n + 1) → Bool =>
              P.eval (boolToZMod ∘ z) ≠ boolToZMod (mod3Fn (n + 1) z)) := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P', map_add, map_one]
          have hnot : modRFn 3 (n + 1) z = !(mod3Fn (n + 1) z) := by
            unfold modRFn mod3Fn
            by_cases h0 : ((List.finRange (n + 1)).countP fun i => z i) % 3 = 0 <;> simp [h0]
          rw [hnot]
          exact zmod2_add_one_ne_not (P.eval (boolToZMod ∘ z)) (mod3Fn (n + 1) z)
        rw [hfilt] at h8
        omega)
      C' (by
        have hemp : (Finset.univ.filter fun x : Fin (n + 1) → Bool =>
            C'.eval x ≠ mod3Fn (n + 1) x) = ∅ := by
          ext x; simp [hcomp' x]
        simp [hemp])
    simpa using h
  rwa [size_substInput_mod] at hlb

/-- **Unconditional Compressed Multi-Point `secp256k1` Addition + Dlog-LSB `AC⁰[q]` Lower Bound**
*(for EVERY odd prime `q`; multi-point summation + parity-readout bound, NOT single-point `ECDLP`)*:
Any depth-`d` `AC⁰[q]` circuit taking `m` compressed 257-bit `secp256k1` points and computing
`dlog_G (P₁ + ... + P_m) % 2` must have **`q ^ r ≤ 8 * C.size`** whenever `m < Secp256k1.n`,
`1 ≤ r`, and `16 * ((r * (q - 1)) ^ d + 1) ^ 2 < m`. -/
theorem secp256k1_compressed_iterAdd_dlog_lsb_not_in_AC0Mod {m d q r : ℕ} [Fact q.Prime]
    (hq : Odd q) (hm : m < Secp256k1.n) (hr : 1 ≤ r)
    (hbudget : 16 * ((r * (q - 1)) ^ d + 1) ^ 2 < m)
    (C : AC0ModCircuit (m * 257) d q)
    (hcomp : ∀ Ps : Fin m → Secp256k1.Subgroup,
      C.eval (encodeCompressedSecpTuple Ps) = decide (secpDlog (secpIterAdd m Ps) % 2 = 1)) :
    q ^ r ≤ 8 * C.size := by
  let C' : AC0ModCircuit m d q := AC0ModCircuit.substInput C (compressedBitSub m)
  have hcomp' : ∀ x : Fin m → Bool, C'.eval x = parityFn m x := by
    intro x
    change (AC0ModCircuit.substInput C (compressedBitSub m)).eval x = _
    rw [eval_substInput_mod, eval_compressedBitSub, hcomp, secpIterAdd_bitToSecp]
    have hcnt_lt : ((List.finRange m).countP fun i => x i) < Secp256k1.n :=
      lt_of_le_of_lt (le_trans List.countP_le_length (by simp)) hm
    rw [secpDlog_nsmul_gen hcnt_lt, parityFn_eq_countP_mod_two]
  have hlb := parity_not_in_AC0Mod hq hr hbudget C' hcomp'
  rwa [size_substInput_mod] at hlb

/-- **Unconditional Compressed Multi-Point `secp256k1` Addition + Dlog-`MOD_3` `AC⁰[2]` Lower Bound**
*(with unbounded `XOR` gates! Multi-point summation + mod-3 readout bound, NOT single-point `ECDLP`)*:
Any depth-`d` `AC⁰[2]` circuit taking `m + 1` compressed 257-bit `secp256k1` points and computing
`decide (dlog_G (P₁ + ... + P_{m+1}) % 3 ≠ 0)` must have **`2 ^ r ≤ 16 * C.size`** whenever
`m + 1 < Secp256k1.n`, `1 ≤ r`, and `16 * (r ^ d + 1) ^ 2 < m`. -/
theorem secp256k1_compressed_iterAdd_dlog_mod3_not_in_AC0Xor {m d r : ℕ}
    (hm : m + 1 < Secp256k1.n) (hr : 1 ≤ r) (hbudget : 16 * (r ^ d + 1) ^ 2 < m)
    (C : AC0ModCircuit ((m + 1) * 257) d 2)
    (hcomp : ∀ Ps : Fin (m + 1) → Secp256k1.Subgroup,
      C.eval (encodeCompressedSecpTuple Ps) = decide (secpDlog (secpIterAdd (m + 1) Ps) % 3 ≠ 0)) :
    2 ^ r ≤ 16 * C.size := by
  let C' : AC0ModCircuit (m + 1) d 2 := AC0ModCircuit.substInput C (compressedBitSub (m + 1))
  have hcomp' : ∀ x : Fin (m + 1) → Bool, C'.eval x = modRFn 3 (m + 1) x := by
    intro x
    change (AC0ModCircuit.substInput C (compressedBitSub (m + 1))).eval x = _
    rw [eval_substInput_mod, eval_compressedBitSub, hcomp, secpIterAdd_bitToSecp]
    have hcnt_lt : ((List.finRange (m + 1)).countP fun i => x i) < Secp256k1.n :=
      lt_of_le_of_lt (le_trans List.countP_le_length (by simp)) hm
    rw [secpDlog_nsmul_gen hcnt_lt]
    rfl
  have hlb := mod3_not_in_AC0Xor hr hbudget C' hcomp'
  rwa [size_substInput_mod] at hlb

/-- **Unconditional Full-Curve Keyspace Bijection (`secp256k1_compressed_key_bij_all_affine`):**
Combining `HasseProof.secp256k1_every_point_in_subgroup` (cofactor `h = 1`, `#E(𝔽_p) = n`) with
`secp256k1_compressed_key_valid_on_subgroup`: the `n - 1` scalars `Icc 1 (n - 1)` stand in
unconditional bijection with **ALL nonzero affine points on the entire curve `y² = x³ + 7 (mod p)`**
(zero stray points outside `⟨G⟩`, every single non-infinity curve point has a unique 257-bit
compressed SEC1 key!). -/
theorem secp256k1_compressed_key_bij_all_affine :
    Set.BijOn (fun k : ℕ => k • Secp256k1.G)
      (Finset.Icc 1 (Secp256k1.n - 1) : Set ℕ)
      {P : Secp256k1.affCurve.Point | P ≠ 0} := by
  have hn1 : 1 < Secp256k1.n := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_Icc] at hk
    simp only [Set.mem_ofPred_eq]
    intro h0
    have hsub0 : k • Secp256k1.gen = 0 := Subtype.ext h0
    have hd := secpDlog_nsmul_gen (k := k) (by omega)
    rw [hsub0, secpDlog_zero] at hd
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
    dsimp only at heq
    have hsub : k₁ • Secp256k1.gen = k₂ • Secp256k1.gen := Subtype.ext heq
    have h1 := secpDlog_nsmul_gen (k := k₁) (by omega)
    have h2 := secpDlog_nsmul_gen (k := k₂) (by omega)
    rw [← h1, ← h2, hsub]
  · intro P hP
    simp only [Set.mem_ofPred_eq] at hP
    obtain ⟨x, hx⟩ := secp256k1_every_point_in_subgroup P
    have hx_pos : 1 ≤ x.val := by
      by_contra h0
      have hv0 : x.val = 0 := by omega
      rw [hv0, zero_nsmul] at hx
      exact hP hx.symm
    have hx_lt : x.val < Secp256k1.n := ZMod.val_lt x
    refine ⟨x.val, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hx_pos, by omega⟩), hx⟩

end RhoFloor.AC0ECBridge
