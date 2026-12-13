module

public import RhoFloor.CommunicationFloor
public import RhoFloor.Compression
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Data.Nat.Log

/-!
# Streaming Algorithms & Sketching: `p`-Pass Reduction, `INDEX` Rate-Distortion, AMS `F₂` & `secp256k1` Floors

This module formalizes four foundational streaming and sketching theorems and wires them onto
Bitcoin's `secp256k1` curve:

1. **Part 1 — General `p`-Pass Streaming Algorithms & Exact Streaming-to-Communication Reduction:**
   - Defines deterministic `S`-bit streaming algorithms `StreamingAlgo Γ S O` (state space
     `Fin (2 ^ S)`), multi-pass execution `runPass` / `runPasses`, one-way protocols
     `OneWayProtocol X Y O S`, and randomized streaming families `RandStreamingAlgo Ω Γ S O`.
   - Compiles every `p`-pass (`1 ≤ p`) `S`-bit streaming algorithm on any split stream
     `streamA x ++ streamB y` into a `CommunicationFloor.CommProtocol X Y (Fin (2 ^ S))` of exact
     depth `≤ (2 * p - 1) * S` (`streaming_pPass_to_commProtocol`), together with direct
     Bob-local-output fooling-set, log-rank, and Lindsey-discrepancy lower bounds that preserve
     the exact `(2 * p - 1) * S` bit budget with zero `+1` loss (plus the Boolean-leaf variant
     `streaming_pPass_to_boolCommProtocol` of depth `≤ (2 * p - 1) * S + 1` and the 1-pass
     one-way reduction `streaming_1Pass_to_oneWay`).
   - Proves Yao-style seed averaging (`exists_min_seed`, `exists_max_int_seed`).

2. **Part 2 — `INDEX_N` 1-Way Randomized Space Floor (via `Compression`) & `F_∞` Lower Bounds:**
   - Exact deterministic floor: `N ≤ S` (`index_oneWay_exact_space_ge`,
     `index_1Pass_exact_space_ge`) via `Compression.lossless_incompressibility`.
   - Distributional & randomized 1-way `INDEX_N` space floors (`index_oneWay_dist_space_lower`,
     `index_oneWay_rand_space_lower`) via Markov's inequality and
     `Compression.rate_distortion_lower_bound`, yielding explicit linear floors
     `3 * N ≤ 8 * (S + 1)` (`N / 4 ≤ S` for all `N`) at error rate `ε ≤ 1/16` and
     `3 * N ≤ 16 * (S + 1)` at `ε ≤ 1/8`.
   - Deduces exact and randomized `Ω(m)` 1-pass space floors for `F_∞` / duplicate detection
     (`stream_maxFreq_1Pass_space_ge`, `stream_maxFreq_1Pass_exact_space_ge`,
     `stream_maxFreq_1Pass_rand_space_ge`).

3. **Part 3 — Alon–Matias–Szegedy (`AMS` 1999) `F₂` Tug-of-War Sketch with Explicit 4-Wise
   Independent Hash Family:**
   - Defines exact stream frequencies `freq`, second frequency moment `F2`, and 4-wise
     independent uniform `±1` hash families `IsFourWiseIndepSign` (proving exact joint uniformity
     `IsFourWiseIndepSign.joint_uniform` on all `d ≤ 4` distinct keys).
   - Constructs an **explicit** 4-wise independent `±1` hash family `fourWiseHash` over
     `GaloisField 2 k` (`4 * k` random bits for any universe `U ≤ 2 ^ k`, `k ≥ 1`) via degree-`≤ 3`
     polynomials and Lagrange interpolation (`fourWiseHash_isFourWiseIndepSign`).
   - Proves the landmark AMS (1999) theorems: unbiasedness `ams_f2_unbiased`, exact variance
     `ams_f2_variance_eq`, upper bound `ams_f2_variance_le` (`Var ≤ 2 * F₂²`), and Chebyshev
     concentration of `t`-copy averaging `ams_f2_averaged_chebyshev` (`(1 ± ε)` with probability
     `≥ 1 - δ` for `t ≥ 2 / (ε² * δ)`).
   - Realizes each AMS copy as an explicit `StreamingAlgo` using `Nat.clog 2 (2 * m + 1)` bits
     (`amsSingleStreamingAlgo_exact`, `ams_explicit_streaming_chebyshev`), witnessing the
     exponential `O(log m)` vs `Ω(m)` separation between `F₂` and `F_∞`.

4. **Part 4 — Concrete Bitcoin `secp256k1` Public-Key & Split-Key Streaming Space Floors:**
   - 1-pass duplicate compressed `secp256k1` public-key detection (`m ≤ 2^240` nonzero points
     `(i + 1) • gen` in exact length-`(m + 1)` streams): `m ≤ S` deterministic
     (`secp256k1_stream_duplicate_exact_space_ge`) and `Ω(m)` randomized
     (`secp256k1_stream_duplicate_rand_space_ge`).
   - Multi-pass (`p ≥ 1`) exact `secp256k1` public-key equality and split-key point-sum LSB:
     `256 ≤ (2 * p - 1) * S` (`secp256k1_split_key_eq_pPass_streaming_ge`,
     `secp256k1_split_key_sum_lsb_pPass_streaming_ge`).
   - Multi-pass (`p ≥ 1`) distributional and randomized `secp256k1` split-key Goldreich–Levin
     inner product on `ShortKeys` (`255`-bit scalars): `64`, `126`, and `255 ≤ (2 * p - 1) * S`
     at accuracy `1/2 + 2⁻⁶⁴`, `3/4`, and exact (`secp256k1_split_key_inner_prod_pPass_streaming_ge`,
     `secp256k1_split_key_inner_prod_pPass_rand_streaming_ge`).
-/

@[expose] public section

namespace RhoFloor.StreamingSketchFloor

open RhoFloor.CommunicationFloor
open RhoFloor.Compression
open RhoFloor.FormulaHittingFloor
open RhoFloor.CircuitDefs
open RhoFloor.GoldreichLevin
open RhoFloor.AC0Floor
open RhoFloor.AC0ECBridge
open scoped Matrix

/-! ## Part 1 — General `p`-Pass Streaming Algorithms & Exact Streaming-to-Communication Reduction -/

/-- A deterministic `S`-bit streaming algorithm over item alphabet `Γ` with output type `O`.
The working memory is `Fin (2 ^ S)`, representing `S` bits of state. -/
structure StreamingAlgo (Γ : Type*) (S : ℕ) (O : Type*) where
  init : Fin (2 ^ S)
  step : Fin (2 ^ S) → Γ → Fin (2 ^ S)
  out : Fin (2 ^ S) → O

namespace StreamingAlgo

variable {Γ O : Type*} {S : ℕ}

/-- Run one left-to-right pass over `stream` starting from state `q`. -/
def runPass (A : StreamingAlgo Γ S O) (q : Fin (2 ^ S)) (stream : List Γ) : Fin (2 ^ S) :=
  stream.foldl A.step q

@[simp] theorem runPass_nil (A : StreamingAlgo Γ S O) (q : Fin (2 ^ S)) :
    A.runPass q [] = q := rfl

@[simp] theorem runPass_cons (A : StreamingAlgo Γ S O) (q : Fin (2 ^ S)) (a : Γ) (s : List Γ) :
    A.runPass q (a :: s) = A.runPass (A.step q a) s := rfl

theorem runPass_append (A : StreamingAlgo Γ S O) (q : Fin (2 ^ S)) (s₁ s₂ : List Γ) :
    A.runPass q (s₁ ++ s₂) = A.runPass (A.runPass q s₁) s₂ :=
  List.foldl_append

/-- State reached after `p` sequential passes over `stream`, starting from state `q`. -/
def runPassesStateFrom (A : StreamingAlgo Γ S O) (q : Fin (2 ^ S)) (p : ℕ) (stream : List Γ) :
    Fin (2 ^ S) :=
  (fun s => A.runPass s stream)^[p] q

@[simp] theorem runPassesStateFrom_zero (A : StreamingAlgo Γ S O) (q : Fin (2 ^ S))
    (stream : List Γ) :
    A.runPassesStateFrom q 0 stream = q := rfl

theorem runPassesStateFrom_succ (A : StreamingAlgo Γ S O) (q : Fin (2 ^ S)) (p : ℕ)
    (stream : List Γ) :
    A.runPassesStateFrom q (p + 1) stream =
      A.runPassesStateFrom (A.runPass q stream) p stream :=
  Function.iterate_succ_apply _ p q

theorem runPassesStateFrom_succ' (A : StreamingAlgo Γ S O) (q : Fin (2 ^ S)) (p : ℕ)
    (stream : List Γ) :
    A.runPassesStateFrom q (p + 1) stream =
      A.runPass (A.runPassesStateFrom q p stream) stream :=
  Function.iterate_succ_apply' _ p q

/-- Output produced after `p` sequential passes over `stream` starting from `A.init`. -/
def runPasses (A : StreamingAlgo Γ S O) (p : ℕ) (stream : List Γ) : O :=
  A.out (A.runPassesStateFrom A.init p stream)

@[simp] theorem runPasses_one (A : StreamingAlgo Γ S O) (stream : List Γ) :
    A.runPasses 1 stream = A.out (A.runPass A.init stream) := rfl

end StreamingAlgo

/-- A deterministic 1-way `S`-bit communication protocol: Alice maps `x` to an `S`-bit message
`msg x : Fin (2 ^ S)`, and Bob outputs `dec (msg x) y : O`. -/
structure OneWayProtocol (X Y O : Type*) (S : ℕ) where
  msg : X → Fin (2 ^ S)
  dec : Fin (2 ^ S) → Y → O

/-- Evaluation of a 1-way protocol on inputs `(x, y)`. -/
def OneWayProtocol.eval {X Y O : Type*} {S : ℕ} (P : OneWayProtocol X Y O S) (x : X) (y : Y) :
    O :=
  P.dec (P.msg x) y

/-- A randomized (public/private-coin) `S`-bit streaming algorithm indexed by a finite seed
space `Ω`. -/
abbrev RandStreamingAlgo (Ω Γ : Type*) (S : ℕ) (O : Type*) :=
  Ω → StreamingAlgo Γ S O

/-- Any 1-pass `S`-bit streaming algorithm on a split stream `streamA x ++ streamB y` compiles
directly into a deterministic 1-way `S`-bit protocol. -/
def streaming_1Pass_to_oneWay {Γ O X Y : Type*} {S : ℕ}
    (A : StreamingAlgo Γ S O) (streamA : X → List Γ) (streamB : Y → List Γ) :
    OneWayProtocol X Y O S where
  msg x := A.runPass A.init (streamA x)
  dec q y := A.out (A.runPass q (streamB y))

@[simp] theorem streaming_1Pass_to_oneWay_eval {Γ O X Y : Type*} {S : ℕ}
    (A : StreamingAlgo Γ S O) (streamA : X → List Γ) (streamB : Y → List Γ) (x : X) (y : Y) :
    (streaming_1Pass_to_oneWay A streamA streamB).eval x y =
      A.runPasses 1 (streamA x ++ streamB y) := by
  simp [streaming_1Pass_to_oneWay, OneWayProtocol.eval, StreamingAlgo.runPasses_one,
    StreamingAlgo.runPass_append]

/-! ### Bit-by-bit state transmission in `CommunicationFloor.CommProtocol` -/

/-- Alice transmits `k` low bits of `f x : ℕ` (LSB first) and passes the reconstructed value to
`cont`. -/
private def sendAliceBits {X Y Z : Type*} :
    (k : ℕ) → (X → ℕ) → (ℕ → CommProtocol X Y Z) → CommProtocol X Y Z
  | 0, _, cont => cont 0
  | k + 1, f, cont =>
    .alice (fun x => decide (f x % 2 = 1))
      (sendAliceBits k (fun x => f x / 2) (fun hi => cont (2 * hi + 1)))
      (sendAliceBits k (fun x => f x / 2) (fun hi => cont (2 * hi)))

/-- Bob transmits `k` low bits of `g y : ℕ` (LSB first) and passes the reconstructed value to
`cont`. -/
private def sendBobBits {X Y Z : Type*} :
    (k : ℕ) → (Y → ℕ) → (ℕ → CommProtocol X Y Z) → CommProtocol X Y Z
  | 0, _, cont => cont 0
  | k + 1, g, cont =>
    .bob (fun y => decide (g y % 2 = 1))
      (sendBobBits k (fun y => g y / 2) (fun hi => cont (2 * hi + 1)))
      (sendBobBits k (fun y => g y / 2) (fun hi => cont (2 * hi)))

private theorem sendAliceBits_eval {X Y Z : Type*} :
    ∀ (k : ℕ) (f : X → ℕ) (cont : ℕ → CommProtocol X Y Z) (x : X) (y : Y),
      f x < 2 ^ k → (sendAliceBits k f cont).eval x y = (cont (f x)).eval x y
  | 0, f, cont, x, y, hx => by
    have h0 : f x = 0 := by simp at hx; exact hx
    simp [sendAliceBits, h0]
  | k + 1, f, cont, x, y, hx => by
    have hdiv : f x / 2 < 2 ^ k := by rw [pow_succ'] at hx; omega
    simp only [sendAliceBits, CommProtocol.eval]
    split_ifs with hmod
    · rw [decide_eq_true_eq] at hmod
      rw [sendAliceBits_eval k (fun x => f x / 2) (fun hi => cont (2 * hi + 1)) x y hdiv]
      have heq : 2 * (f x / 2) + 1 = f x := by omega
      rw [heq]
    · rw [decide_eq_true_eq] at hmod
      rw [sendAliceBits_eval k (fun x => f x / 2) (fun hi => cont (2 * hi)) x y hdiv]
      have heq : 2 * (f x / 2) = f x := by omega
      rw [heq]

private theorem sendBobBits_eval {X Y Z : Type*} :
    ∀ (k : ℕ) (g : Y → ℕ) (cont : ℕ → CommProtocol X Y Z) (x : X) (y : Y),
      g y < 2 ^ k → (sendBobBits k g cont).eval x y = (cont (g y)).eval x y
  | 0, g, cont, x, y, hy => by
    have h0 : g y = 0 := by simp at hy; exact hy
    simp [sendBobBits, h0]
  | k + 1, g, cont, x, y, hy => by
    have hdiv : g y / 2 < 2 ^ k := by rw [pow_succ'] at hy; omega
    simp only [sendBobBits, CommProtocol.eval]
    split_ifs with hmod
    · rw [decide_eq_true_eq] at hmod
      rw [sendBobBits_eval k (fun y => g y / 2) (fun hi => cont (2 * hi + 1)) x y hdiv]
      have heq : 2 * (g y / 2) + 1 = g y := by omega
      rw [heq]
    · rw [decide_eq_true_eq] at hmod
      rw [sendBobBits_eval k (fun y => g y / 2) (fun hi => cont (2 * hi)) x y hdiv]
      have heq : 2 * (g y / 2) = g y := by omega
      rw [heq]

private theorem sendAliceBits_depth {X Y Z : Type*} :
    ∀ (k d : ℕ) (f : X → ℕ) (cont : ℕ → CommProtocol X Y Z),
      (∀ v, (cont v).depth ≤ d) → (sendAliceBits k f cont).depth ≤ k + d
  | 0, _, _, cont, hd => by simpa [sendAliceBits] using hd 0
  | k + 1, d, f, cont, hd => by
    simp only [sendAliceBits, CommProtocol.depth]
    have h1 := sendAliceBits_depth k d (fun x => f x / 2) (fun hi => cont (2 * hi + 1))
      (fun hi => hd _)
    have h2 := sendAliceBits_depth k d (fun x => f x / 2) (fun hi => cont (2 * hi))
      (fun hi => hd _)
    omega

private theorem sendBobBits_depth {X Y Z : Type*} :
    ∀ (k d : ℕ) (g : Y → ℕ) (cont : ℕ → CommProtocol X Y Z),
      (∀ v, (cont v).depth ≤ d) → (sendBobBits k g cont).depth ≤ k + d
  | 0, _, _, cont, hd => by simpa [sendBobBits] using hd 0
  | k + 1, d, g, cont, hd => by
    simp only [sendBobBits, CommProtocol.depth]
    have h1 := sendBobBits_depth k d (fun y => g y / 2) (fun hi => cont (2 * hi + 1))
      (fun hi => hd _)
    have h2 := sendBobBits_depth k d (fun y => g y / 2) (fun hi => cont (2 * hi))
      (fun hi => hd _)
    omega

private def sendAliceState {X Y Z : Type*} {S : ℕ} (f : X → Fin (2 ^ S))
    (cont : Fin (2 ^ S) → CommProtocol X Y Z) : CommProtocol X Y Z :=
  sendAliceBits S (fun x => (f x).val) (fun v =>
    if hv : v < 2 ^ S then cont ⟨v, hv⟩ else cont ⟨0, Nat.pow_pos (by decide)⟩)

private def sendBobState {X Y Z : Type*} {S : ℕ} (g : Y → Fin (2 ^ S))
    (cont : Fin (2 ^ S) → CommProtocol X Y Z) : CommProtocol X Y Z :=
  sendBobBits S (fun y => (g y).val) (fun v =>
    if hv : v < 2 ^ S then cont ⟨v, hv⟩ else cont ⟨0, Nat.pow_pos (by decide)⟩)

private theorem sendAliceState_eval {X Y Z : Type*} {S : ℕ} (f : X → Fin (2 ^ S))
    (cont : Fin (2 ^ S) → CommProtocol X Y Z) (x : X) (y : Y) :
    (sendAliceState f cont).eval x y = (cont (f x)).eval x y := by
  unfold sendAliceState
  rw [sendAliceBits_eval S (fun x => (f x).val) _ x y (f x).isLt]
  simp [(f x).isLt]

private theorem sendBobState_eval {X Y Z : Type*} {S : ℕ} (g : Y → Fin (2 ^ S))
    (cont : Fin (2 ^ S) → CommProtocol X Y Z) (x : X) (y : Y) :
    (sendBobState g cont).eval x y = (cont (g y)).eval x y := by
  unfold sendBobState
  rw [sendBobBits_eval S (fun y => (g y).val) _ x y (g y).isLt]
  simp [(g y).isLt]

private theorem sendAliceState_depth {X Y Z : Type*} {S d : ℕ} (f : X → Fin (2 ^ S))
    (cont : Fin (2 ^ S) → CommProtocol X Y Z) (hd : ∀ q, (cont q).depth ≤ d) :
    (sendAliceState f cont).depth ≤ S + d := by
  apply sendAliceBits_depth
  intro v
  split_ifs <;> exact hd _

private theorem sendBobState_depth {X Y Z : Type*} {S d : ℕ} (g : Y → Fin (2 ^ S))
    (cont : Fin (2 ^ S) → CommProtocol X Y Z) (hd : ∀ q, (cont q).depth ≤ d) :
    (sendBobState g cont).depth ≤ S + d := by
  apply sendBobBits_depth
  intro v
  split_ifs <;> exact hd _

/-- Compile `r + 1` remaining passes of `A` (from state `q`) into a `CommProtocol` whose leaf
carries Alice's state after her final half-pass; Bob then runs pass `r + 1` on `streamB y`
locally and applies `A.out`. -/
private def compileRemaining {Γ O X Y : Type*} {S : ℕ}
    (A : StreamingAlgo Γ S O) (streamA : X → List Γ) (streamB : Y → List Γ) :
    (r : ℕ) → Fin (2 ^ S) → CommProtocol X Y (Fin (2 ^ S))
  | 0, q =>
    sendAliceState (fun x => A.runPass q (streamA x)) (fun qA => .leaf qA)
  | r + 1, q =>
    sendAliceState (fun x => A.runPass q (streamA x)) fun qA =>
      sendBobState (fun y => A.runPass qA (streamB y)) fun qB =>
        compileRemaining A streamA streamB r qB

private theorem compileRemaining_eval {Γ O X Y : Type*} {S : ℕ}
    (A : StreamingAlgo Γ S O) (streamA : X → List Γ) (streamB : Y → List Γ) :
    ∀ (r : ℕ) (q : Fin (2 ^ S)) (x : X) (y : Y),
      A.runPass ((compileRemaining A streamA streamB r q).eval x y) (streamB y) =
        A.runPassesStateFrom q (r + 1) (streamA x ++ streamB y)
  | 0, q, x, y => by
    simp [compileRemaining, sendAliceState_eval, CommProtocol.eval,
      StreamingAlgo.runPassesStateFrom_succ, StreamingAlgo.runPass_append]
  | r + 1, q, x, y => by
    simp only [compileRemaining, sendAliceState_eval, sendBobState_eval]
    rw [compileRemaining_eval A streamA streamB r, ← StreamingAlgo.runPass_append,
      ← StreamingAlgo.runPassesStateFrom_succ]

private theorem compileRemaining_depth {Γ O X Y : Type*} {S : ℕ}
    (A : StreamingAlgo Γ S O) (streamA : X → List Γ) (streamB : Y → List Γ) :
    ∀ (r : ℕ) (q : Fin (2 ^ S)),
      (compileRemaining A streamA streamB r q).depth ≤ (2 * (r + 1) - 1) * S
  | 0, q => by
    have h := sendAliceState_depth (d := 0) (fun x => A.runPass q (streamA x))
      (fun qA => (CommProtocol.leaf qA : CommProtocol X Y (Fin (2 ^ S))))
      (fun _ => by simp [CommProtocol.depth])
    simpa [compileRemaining] using h
  | r + 1, q => by
    have h := sendAliceState_depth (d := S + (2 * (r + 1) - 1) * S)
      (fun x => A.runPass q (streamA x)) _ (fun qA =>
        sendBobState_depth (fun y => A.runPass qA (streamB y)) _
          (fun qB => compileRemaining_depth A streamA streamB r qB))
    have harith : S + (S + (2 * (r + 1) - 1) * S) = (2 * (r + 2) - 1) * S := by
      have h1 : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
      have h2 : 2 * (r + 2) - 1 = 2 * r + 3 := by omega
      rw [h1, h2]; ring
    exact h.trans_eq harith

/-- **Exact `p`-Pass Streaming-to-Communication Reduction:**
For any `p ≥ 1` and any split stream `streamA x ++ streamB y`, every `p`-pass `S`-bit streaming
algorithm `A` compiles into a deterministic `CommProtocol X Y (Fin (2 ^ S))` of communication
depth `≤ (2 * p - 1) * S` whose final leaf value `qA = P.eval x y` lets Bob locally compute the
exact streaming output `A.out (A.runPass qA (streamB y)) = A.runPasses p (streamA x ++ streamB y)`.
-/
theorem streaming_pPass_to_commProtocol {Γ O X Y : Type*} {S p : ℕ} (hp : 1 ≤ p)
    (A : StreamingAlgo Γ S O) (streamA : X → List Γ) (streamB : Y → List Γ) :
    ∃ P : CommProtocol X Y (Fin (2 ^ S)),
      P.depth ≤ (2 * p - 1) * S ∧
      ∀ x y, A.out (A.runPass (P.eval x y) (streamB y)) =
        A.runPasses p (streamA x ++ streamB y) := by
  refine ⟨compileRemaining A streamA streamB (p - 1) A.init, ?_, ?_⟩
  · have h := compileRemaining_depth A streamA streamB (p - 1) A.init
    have hp' : p - 1 + 1 = p := by omega
    rwa [hp'] at h
  · intro x y
    have h := compileRemaining_eval A streamA streamB (p - 1) A.init x y
    have hp' : p - 1 + 1 = p := by omega
    rw [hp'] at h
    simp only [StreamingAlgo.runPasses, h]

/-- Attach a final 1-bit Bob broadcast to every leaf of a protocol, converting a Bob-local
Boolean decision `finish q y : Bool` into a leaf-labeled `CommProtocol X Y Bool` with `+1` bit. -/
private def attachBobBool {X Y Q : Type*} (finish : Q → Y → Bool) :
    CommProtocol X Y Q → CommProtocol X Y Bool
  | .leaf q => .bob (fun y => finish q y) (.leaf true) (.leaf false)
  | .alice t p q => .alice t (attachBobBool finish p) (attachBobBool finish q)
  | .bob t p q => .bob t (attachBobBool finish p) (attachBobBool finish q)

private theorem attachBobBool_eval {X Y Q : Type*} (finish : Q → Y → Bool)
    (P : CommProtocol X Y Q) (x : X) (y : Y) :
    (attachBobBool finish P).eval x y = finish (P.eval x y) y := by
  induction P with
  | leaf q => cases h : finish q y <;> simp [attachBobBool, CommProtocol.eval, h]
  | alice t p q ihp ihq => cases h : t x <;> simp [attachBobBool, CommProtocol.eval, h, ihp, ihq]
  | bob t p q ihp ihq => cases h : t y <;> simp [attachBobBool, CommProtocol.eval, h, ihp, ihq]

private theorem attachBobBool_depth {X Y Q : Type*} (finish : Q → Y → Bool)
    (P : CommProtocol X Y Q) :
    (attachBobBool finish P).depth = P.depth + 1 := by
  induction P with
  | leaf q => simp [attachBobBool, CommProtocol.depth]
  | alice t p q ihp ihq | bob t p q ihp ihq =>
    simp [attachBobBool, CommProtocol.depth, ihp, ihq]

/-- Leaf-labeled Boolean `CommProtocol` compilation of a `p`-pass `S`-bit streaming algorithm
(depth `≤ (2 * p - 1) * S + 1`, where the extra `+1` bit is Bob announcing his output bit). -/
theorem streaming_pPass_to_boolCommProtocol {Γ X Y : Type*} {S p : ℕ} (hp : 1 ≤ p)
    (A : StreamingAlgo Γ S Bool) (streamA : X → List Γ) (streamB : Y → List Γ) :
    ∃ P : CommProtocol X Y Bool,
      P.depth ≤ (2 * p - 1) * S + 1 ∧
      ∀ x y, P.eval x y = A.runPasses p (streamA x ++ streamB y) := by
  obtain ⟨P, hdepth, heval⟩ := streaming_pPass_to_commProtocol hp A streamA streamB
  refine ⟨attachBobBool (fun q y => A.out (A.runPass q (streamB y))) P, ?_, ?_⟩
  · rw [attachBobBool_depth]; omega
  · intro x y
    rw [attachBobBool_eval, heval]

/-! ### Exact Bob-local-output communication lower bounds (zero `+1` bit loss!) -/

/-- **Bob-Local-Output Fooling-Family Lower Bound:**
If a protocol `P : CommProtocol X Y Q` together with Bob's local post-processing
`finish : Q → Y → Z` computes `f`, then every same-output fooling family `I` must inject into
`P.Leaf`, so `|I| ≤ P.leafCount ≤ 2 ^ P.depth` (saving the `+1` output bit). -/
theorem bobOutput_fooling_family_lower_bound {X Y Q Z I : Type*} [Fintype I]
    (P : CommProtocol X Y Q) (finish : Q → Y → Z) (f : X → Y → Z)
    (hP : ∀ x y, finish (P.eval x y) y = f x y)
    (a : I → X) (b : I → Y) (z : Z) (hdiag : ∀ i, f (a i) (b i) = z)
    (hcross : ∀ i j, i ≠ j → f (a i) (b j) ≠ z ∨ f (a j) (b i) ≠ z) :
    Fintype.card I ≤ P.leafCount ∧ Fintype.card I ≤ 2 ^ P.depth := by
  have hinj : Function.Injective (fun i => P.leafOf (a i) (b i)) := by
    intro i j hij
    dsimp only at hij
    by_contra hne
    let k := P.leafOf (a i) (b i)
    have hi := (P.mem_rectangle_iff k (a i) (b i)).2 rfl
    have hj := (P.mem_rectangle_iff k (a j) (b j)).2 hij.symm
    have h_ij : f (a i) (b j) = z := by
      have hleaf : P.leafOf (a i) (b j) = k := (P.mem_rectangle_iff k (a i) (b j)).1 ⟨hi.1, hj.2⟩
      calc f (a i) (b j)
          = finish (P.eval (a i) (b j)) (b j) := (hP _ _).symm
        _ = finish (P.label k) (b j) := by rw [P.eval_eq_label, hleaf]
        _ = finish (P.eval (a j) (b j)) (b j) := by rw [P.eval_eq_label, hij.symm]
        _ = f (a j) (b j) := hP _ _
        _ = z := hdiag j
    have h_ji : f (a j) (b i) = z := by
      have hleaf : P.leafOf (a j) (b i) = k := (P.mem_rectangle_iff k (a j) (b i)).1 ⟨hj.1, hi.2⟩
      calc f (a j) (b i)
          = finish (P.eval (a j) (b i)) (b i) := (hP _ _).symm
        _ = finish (P.label k) (b i) := by rw [P.eval_eq_label, hleaf]
        _ = finish (P.eval (a i) (b i)) (b i) := by rw [P.eval_eq_label]
        _ = f (a i) (b i) := hP _ _
        _ = z := hdiag i
    exact (hcross i j hne).elim (fun hn => hn h_ij) (fun hn => hn h_ji)
  have hc := Fintype.card_le_of_injective _ hinj
  rw [P.card_leaf] at hc
  exact ⟨hc, hc.trans P.leafCount_le_two_pow_depth⟩

open Classical in
private theorem sum_over_protocol_leaves {X Y Q M : Type*} [AddCommMonoid M]
    (P : CommProtocol X Y Q) (x : X) (y : Y) (g : P.Leaf → M) :
    (∑ j : P.Leaf, if x ∈ P.left j ∧ y ∈ P.right j then g j else 0) = g (P.leafOf x y) := by
  classical
  simp only [P.mem_rectangle_iff]
  rw [Finset.sum_ite_eq]
  simp

/-- **Bob-Local-Output Log-Rank Lower Bound:**
On each leaf rectangle `P.left j × P.right j`, `finish (P.label j) y` depends only on `y`, so
the output matrix factors as a sum of `P.leafCount` rank-1 outer products. -/
theorem bobOutput_log_rank_lower_bound {X Y Q K Z : Type*} [Fintype Y] [Field K]
    (P : CommProtocol X Y Q) (finish : Q → Y → Z) (w : Z → K) (f : X → Y → K)
    (hP : ∀ x y, w (finish (P.eval x y) y) = f x y) :
    (commMatrix K f).rank ≤ P.leafCount ∧ P.leafCount ≤ 2 ^ P.depth := by
  classical
  let A : Matrix X P.Leaf K := Matrix.of fun x j => if x ∈ P.left j then 1 else 0
  let B : Matrix P.Leaf Y K := Matrix.of fun j y =>
    if y ∈ P.right j then w (finish (P.label j) y) else 0
  have heq : A * B = commMatrix K f := by
    ext x y
    rw [Matrix.mul_apply]
    calc
      _ = ∑ j : P.Leaf, if x ∈ P.left j ∧ y ∈ P.right j then w (finish (P.label j) y) else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hx : x ∈ P.left j <;> by_cases hy : y ∈ P.right j <;> simp [A, B, hx, hy]
      _ = w (finish (P.label (P.leafOf x y)) y) := sum_over_protocol_leaves P x y _
      _ = f x y := by rw [← P.eval_eq_label, hP]
  refine ⟨?_, P.leafCount_le_two_pow_depth⟩
  rw [← heq, ← P.card_leaf]
  exact (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)

/-- **Bob-Local-Output Lindsey Discrepancy Bound for `innerProdMod2`:**
Because `(boolSign (finish q y)) ^ 2 = 1`, each transcript rectangle `A_j × B_j` with Bob-side
signed weighting still satisfies the exact Lindsey bound `|bias| ≤ √(|A_j| |B_j| 2^n) ≤ 2^k`
(for `3 * n ≤ 2 * k`), giving `correlation ≤ P.leafCount * 2^k` with zero `+1` bit loss. -/
theorem bobOutput_innerProd_correlation_le {n k : ℕ} {Q : Type*}
    (h : 3 * n ≤ 2 * k) (P : CommProtocol (Cube n) (Cube n) Q)
    (finish : Q → Cube n → Bool) :
    correlation (fun x y => finish (P.eval x y) y) innerProdMod2 ≤
      (P.leafCount : ℤ) * (2 : ℤ) ^ k := by
  classical
  let A (j : P.Leaf) : Finset (Cube n) := Finset.univ.filter fun x => x ∈ P.left j
  let B (j : P.Leaf) : Finset (Cube n) := Finset.univ.filter fun y => y ∈ P.right j
  have hpoint (x y : Cube n) :
      boolSign (finish (P.eval x y) y) * boolSign (innerProdMod2 x y) =
        ∑ j : P.Leaf, if x ∈ P.left j ∧ y ∈ P.right j then
          boolSign (finish (P.label j) y) * boolSign (innerProdMod2 x y) else 0 := by
    rw [sum_over_protocol_leaves P x y, P.eval_eq_label]
  have hrect (j : P.Leaf) :
      (∑ x : Cube n, ∑ y : Cube n, if x ∈ P.left j ∧ y ∈ P.right j then
        boolSign (finish (P.label j) y) * boolSign (innerProdMod2 x y) else 0) =
      ∑ x ∈ A j, ∑ y ∈ B j, boolSign (finish (P.label j) y) * boolSign (innerProdMod2 x y) := by
    simp only [A, B, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ P.left j <;> simp [hx]
  have hbias (j : P.Leaf) :
      (∑ x ∈ A j, ∑ y ∈ B j,
        boolSign (finish (P.label j) y) * boolSign (innerProdMod2 x y)) ≤ (2 : ℤ) ^ k := by
    let ind : Cube n → ℤ := fun y => if y ∈ B j then boolSign (finish (P.label j) y) else 0
    have hrow (x : Cube n) :
        walshCoeff ind x =
          ∑ y ∈ B j, boolSign (finish (P.label j) y) * boolSign (innerProdMod2 x y) := by
      unfold walshCoeff
      simp [ind, ite_mul, walshChar_eq_boolSign]
    have hnorm : (∑ y : Cube n, ind y ^ 2) = ((B j).card : ℤ) := by
      have hsq : ∀ y : Cube n, ind y ^ 2 = if y ∈ B j then (1 : ℤ) else 0 := by
        intro y
        by_cases hy : y ∈ B j
        · simp only [ind, hy, ↓reduceIte]
          cases finish (P.label j) y <;> decide
        · simp [ind, hy]
      simp [hsq]
    have hcardCube : Fintype.card (Cube n) = 2 ^ n := by simp [Cube]
    have hcardLe (S : Finset (Cube n)) : (S.card : ℤ) ≤ (2 : ℤ) ^ n := by
      exact_mod_cast S.card_le_univ.trans_eq hcardCube
    have hsq_le :
        (∑ x ∈ A j, ∑ y ∈ B j,
          boolSign (finish (P.label j) y) * boolSign (innerProdMod2 x y)) ^ 2 ≤
        ((2 : ℤ) ^ k) ^ 2 := by
      simp_rw [← hrow]
      calc (∑ x ∈ A j, walshCoeff ind x) ^ 2
          ≤ ((A j).card : ℤ) * ∑ x ∈ A j, walshCoeff ind x ^ 2 :=
            sq_sum_le_card_mul_sum_sq
        _ ≤ ((A j).card : ℤ) * ∑ x : Cube n, walshCoeff ind x ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (by positivity)
        _ = ((A j).card : ℤ) * ((B j).card : ℤ) * (2 : ℤ) ^ n := by
            rw [walsh_parseval, hnorm]; ring
        _ ≤ (2 : ℤ) ^ n * (2 : ℤ) ^ n * (2 : ℤ) ^ n :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (hcardLe (A j)) (hcardLe (B j)) (by positivity) (by positivity))
              (by positivity)
        _ = (2 : ℤ) ^ (3 * n) := by rw [← pow_add, ← pow_add]; congr 1; omega
        _ ≤ ((2 : ℤ) ^ k) ^ 2 := by
            rw [← pow_mul, mul_comm k]
            exact pow_le_pow_right₀ (by decide) h
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq_le (by positivity))
  unfold correlation
  simp_rw [hpoint]
  conv => lhs; arg 2; ext x; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp_rw [hrect]
  calc
    _ ≤ ∑ _j : P.Leaf, (2 : ℤ) ^ k := Finset.sum_le_sum fun j _ => hbias j
    _ = (P.leafCount : ℤ) * (2 : ℤ) ^ k := by simp [P.card_leaf]

/-! ### Yao's Minimax Seed Extraction for Randomized Streaming Algorithms -/

/-- For any finite nonempty seed space `Ω` and natural score, there exists a fixed seed attaining
at most the average error count. -/
theorem exists_min_seed {Ω : Type*} [Fintype Ω] [Nonempty Ω] (err : Ω → ℕ) :
    ∃ ω : Ω, Fintype.card Ω * err ω ≤ ∑ ω' : Ω, err ω' := by
  obtain ⟨ω, _, hmin⟩ := Finset.exists_min_image Finset.univ err Finset.univ_nonempty
  refine ⟨ω, ?_⟩
  calc Fintype.card Ω * err ω
      = ∑ _ω' : Ω, err ω := by simp [Finset.sum_const, Finset.card_univ]
    _ ≤ ∑ ω' : Ω, err ω' := Finset.sum_le_sum fun ω' _ => hmin ω' (Finset.mem_univ ω')

/-- For any finite nonempty seed space `Ω` and integer score (such as correlation), there exists a
fixed seed attaining at least the average score. -/
theorem exists_max_int_seed {Ω : Type*} [Fintype Ω] [Nonempty Ω] (score : Ω → ℤ) :
    ∃ ω : Ω, ∑ ω' : Ω, score ω' ≤ (Fintype.card Ω : ℤ) * score ω := by
  obtain ⟨ω, _, hmax⟩ := Finset.exists_max_image Finset.univ score Finset.univ_nonempty
  refine ⟨ω, ?_⟩
  calc ∑ ω' : Ω, score ω'
      ≤ ∑ _ω' : Ω, score ω := Finset.sum_le_sum fun ω' _ => hmax ω' (Finset.mem_univ ω')
    _ = (Fintype.card Ω : ℤ) * score ω := by simp [Finset.sum_const, Finset.card_univ]

/-! ## Part 2 — `INDEX_N` 1-Way Randomized Space Floor (via `Compression`) & `F_∞` Lower Bounds -/

/-- The `INDEX_N` communication problem: Alice holds `x ∈ {0,1}^N`, Bob holds `i ∈ Fin N`, and
Bob must output `x i`. -/
def indexFn (N : ℕ) (x : Fin N → Bool) (i : Fin N) : Bool := x i

/-- **Exact `INDEX_N` 1-Way Space Floor:**
Every deterministic 1-way `S`-bit protocol computing `INDEX_N` exactly satisfies `N ≤ S`. -/
theorem index_oneWay_exact_space_ge {N S : ℕ}
    (P : OneWayProtocol (Fin N → Bool) (Fin N) Bool S)
    (hP : ∀ x i, P.eval x i = indexFn N x i) :
    N ≤ S := by
  have hcard := Compression.lossless_incompressibility P.msg (fun m i => P.dec m i) (fun x => by
    funext i; exact hP x i)
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard

/-- **Exact `INDEX_N` 1-Pass Streaming Space Floor:**
Every deterministic 1-pass `S`-bit streaming algorithm solving `INDEX_N` on any split stream
`streamA x ++ streamB i` requires `N ≤ S` bits. -/
theorem index_1Pass_exact_space_ge {Γ : Type*} {N S : ℕ}
    (A : StreamingAlgo Γ S Bool)
    (streamA : (Fin N → Bool) → List Γ) (streamB : Fin N → List Γ)
    (hA : ∀ x i, A.runPasses 1 (streamA x ++ streamB i) = indexFn N x i) :
    N ≤ S :=
  index_oneWay_exact_space_ge (streaming_1Pass_to_oneWay A streamA streamB) (fun x i => by
    rw [streaming_1Pass_to_oneWay_eval]; exact hA x i)

/-- Total number of `(x, i)` pairs on which a 1-way protocol errs on `INDEX_N`. -/
def indexErrorCount {N S : ℕ} (P : OneWayProtocol (Fin N → Bool) (Fin N) Bool S) : ℕ :=
  (Finset.univ.filter fun u : (Fin N → Bool) × Fin N => P.eval u.1 u.2 ≠ indexFn N u.1 u.2).card

/-- The total `(x, i)` error count equals the sum over `x` of Hamming distances between `x` and
Bob's full decoded codeword `fun i => P.dec (P.msg x) i`. -/
theorem indexErrorCount_eq_sum_hammingDist {N S : ℕ}
    (P : OneWayProtocol (Fin N → Bool) (Fin N) Bool S) :
    indexErrorCount P =
      ∑ x : Fin N → Bool, Compression.hammingDist x (fun i => P.dec (P.msg x) i) := by
  unfold indexErrorCount Compression.hammingDist
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hiff : (P.eval x i ≠ indexFn N x i) ↔ (x i ≠ P.dec (P.msg x) i) := by
    unfold OneWayProtocol.eval indexFn
    exact ne_comm
  simp [hiff]

/-- **Distributional `INDEX_N` 1-Way Rate-Distortion Space Floor (Exact `Compression` Bound):**
If a 1-way `S`-bit protocol errs on at most an `errNum / errDen` fraction of all
`(x, i) ∈ {0,1}^N × Fin N`, then Markov's inequality produces at least half of all `x` within
Hamming distance `D = (2 * errNum * N) / errDen`, and `Compression.rate_distortion_lower_bound`
forces `2 ^ N ≤ 2 * (2 ^ S * hammingBallVolume 2 N D)`. -/
theorem index_oneWay_dist_space_lower {N S errNum errDen : ℕ} (hDen : 0 < errDen)
    (P : OneWayProtocol (Fin N → Bool) (Fin N) Bool S)
    (hErr : errDen * indexErrorCount P ≤ errNum * (2 ^ N * N)) :
    2 ^ N ≤ 2 * (2 ^ S * Compression.hammingBallVolume 2 N ((2 * errNum * N) / errDen)) := by
  let D := (2 * errNum * N) / errDen
  let decWord : Fin (2 ^ S) → (Fin N → Bool) := fun m i => P.dec m i
  let Good := Finset.univ.filter fun x : Fin N → Bool =>
    Compression.hammingDist x (decWord (P.msg x)) ≤ D
  let Bad := Finset.univ.filter fun x : Fin N → Bool =>
    D < Compression.hammingDist x (decWord (P.msg x))
  have hpart : Good.card + Bad.card = 2 ^ N := by
    have hdisj : Disjoint Good Bad := by
      rw [Finset.disjoint_left]
      intro x hx hy
      simp only [Good, Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      omega
    have hunion : Good ∪ Bad = Finset.univ := by
      ext x
      simp only [Good, Bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hmarkov : (D + 1) * Bad.card ≤ indexErrorCount P := by
    rw [indexErrorCount_eq_sum_hammingDist]
    calc (D + 1) * Bad.card
        = ∑ _x ∈ Bad, (D + 1) := by simp [Finset.sum_const, Nat.mul_comm]
      _ ≤ ∑ x ∈ Bad, Compression.hammingDist x (decWord (P.msg x)) := by
          refine Finset.sum_le_sum fun x hx => ?_
          simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          omega
      _ ≤ ∑ x : Fin N → Bool, Compression.hammingDist x (decWord (P.msg x)) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hhalf : 2 ^ N ≤ 2 * Good.card := by
    by_cases hz : errNum * N = 0
    · have h0 : indexErrorCount P = 0 := by
        have hle : errDen * indexErrorCount P ≤ 0 := by
          calc errDen * indexErrorCount P
              ≤ errNum * (2 ^ N * N) := hErr
            _ = (errNum * N) * 2 ^ N := by ring
            _ = 0 := by rw [hz, zero_mul]
        exact (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hle)).resolve_left (by omega)
      have hbad0 : Bad.card = 0 := by
        have : (D + 1) * Bad.card = 0 := Nat.eq_zero_of_le_zero (h0 ▸ hmarkov)
        exact (Nat.mul_eq_zero.mp this).resolve_left (Nat.succ_ne_zero D)
      omega
    · have hpos : 0 < errNum * N := Nat.pos_of_ne_zero hz
      have hdiv : 2 * errNum * N < (D + 1) * errDen := by
        dsimp only [D]
        have hlt := Nat.lt_div_mul_add hDen (a := 2 * errNum * N)
        nlinarith
      have hmul : (2 * errNum * N) * Bad.card ≤ (errNum * N) * 2 ^ N := by
        calc (2 * errNum * N) * Bad.card
            ≤ ((D + 1) * errDen) * Bad.card := Nat.mul_le_mul_right _ (le_of_lt hdiv)
          _ = errDen * ((D + 1) * Bad.card) := by ring
          _ ≤ errDen * indexErrorCount P := Nat.mul_le_mul_left _ hmarkov
          _ ≤ errNum * (2 ^ N * N) := hErr
          _ = (errNum * N) * 2 ^ N := by ring
      have hbad : 2 * Bad.card ≤ 2 ^ N := by
        apply Nat.le_of_mul_le_mul_left _ hpos
        linarith
      omega
  have hrd := Compression.rate_distortion_lower_bound (Γ := Bool) (β := Fin (2 ^ S))
    (m := N) (D := D) P.msg decWord 1 2 (by simpa [Good] using hhalf)
  simpa using hrd

/-- Pure-`ℕ` Chernoff upper bound on binary Hamming ball volumes:
for every `r ≥ 1` and `D ≤ N`, `r ^ (N - D) * hammingBallVolume 2 N D ≤ (r + 1) ^ N`. -/
theorem hammingBallVolume_two_chernoff (r N D : ℕ) (hr : 1 ≤ r) (hD : D ≤ N) :
    r ^ (N - D) * Compression.hammingBallVolume 2 N D ≤ (r + 1) ^ N := by
  unfold Compression.hammingBallVolume
  have hsimp : ∑ k ∈ Finset.range (D + 1), N.choose k * (2 - 1) ^ k =
      ∑ k ∈ Finset.range (D + 1), N.choose k := by
    refine Finset.sum_congr rfl fun k _ => by simp
  rw [hsimp, Finset.mul_sum]
  have hbinom : (r + 1) ^ N = ∑ k ∈ Finset.range (N + 1), N.choose k * r ^ (N - k) := by
    rw [add_comm r 1, add_pow]
    refine Finset.sum_congr rfl fun k _ => by simp [mul_comm]
  rw [hbinom]
  have hterm : ∑ k ∈ Finset.range (D + 1), r ^ (N - D) * N.choose k ≤
      ∑ k ∈ Finset.range (D + 1), N.choose k * r ^ (N - k) := by
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hr (by omega))
  have hsub : Finset.range (D + 1) ⊆ Finset.range (N + 1) :=
    Finset.range_mono (by omega)
  exact hterm.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _)

/-- Explicit binary Hamming ball bound for radius `8 * D ≤ N`:
`(hammingBallVolume 2 N D) ^ 8 ≤ 2 ^ (5 * N)`. -/
theorem hammingBallVolume_eighth_pow_le {N D : ℕ} (hD : 8 * D ≤ N) :
    Compression.hammingBallVolume 2 N D ^ 8 ≤ 2 ^ (5 * N) := by
  have hDN : D ≤ N := by omega
  have hch := hammingBallVolume_two_chernoff 7 N D (by decide) hDN
  have h7 : 7 ^ (7 * N) ≤ (7 ^ (N - D)) ^ 8 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hconst : (8 : ℕ) ^ 8 ≤ 2 ^ 5 * 7 ^ 7 := by decide
  have hmul : 7 ^ (7 * N) * Compression.hammingBallVolume 2 N D ^ 8 ≤
      7 ^ (7 * N) * 2 ^ (5 * N) := by
    calc 7 ^ (7 * N) * Compression.hammingBallVolume 2 N D ^ 8
        ≤ (7 ^ (N - D)) ^ 8 * Compression.hammingBallVolume 2 N D ^ 8 :=
          Nat.mul_le_mul_right _ h7
      _ = (7 ^ (N - D) * Compression.hammingBallVolume 2 N D) ^ 8 := (mul_pow _ _ _).symm
      _ ≤ (8 ^ N) ^ 8 := Nat.pow_le_pow_left hch 8
      _ = (8 ^ 8) ^ N := by rw [← pow_mul, mul_comm N 8, pow_mul]
      _ ≤ (2 ^ 5 * 7 ^ 7) ^ N := Nat.pow_le_pow_left hconst N
      _ = 7 ^ (7 * N) * 2 ^ (5 * N) := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm]
  exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide))

/-- Explicit binary Hamming ball bound for radius `4 * D ≤ N`:
`(hammingBallVolume 2 N D) ^ 16 ≤ 2 ^ (13 * N)`. -/
theorem hammingBallVolume_quarter_pow_le {N D : ℕ} (hD : 4 * D ≤ N) :
    Compression.hammingBallVolume 2 N D ^ 16 ≤ 2 ^ (13 * N) := by
  have hDN : D ≤ N := by omega
  have hch := hammingBallVolume_two_chernoff 3 N D (by decide) hDN
  have h3 : 3 ^ (12 * N) ≤ (3 ^ (N - D)) ^ 16 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hconst : (4 : ℕ) ^ 16 ≤ 2 ^ 13 * 3 ^ 12 := by decide
  have hmul : 3 ^ (12 * N) * Compression.hammingBallVolume 2 N D ^ 16 ≤
      3 ^ (12 * N) * 2 ^ (13 * N) := by
    calc 3 ^ (12 * N) * Compression.hammingBallVolume 2 N D ^ 16
        ≤ (3 ^ (N - D)) ^ 16 * Compression.hammingBallVolume 2 N D ^ 16 :=
          Nat.mul_le_mul_right _ h3
      _ = (3 ^ (N - D) * Compression.hammingBallVolume 2 N D) ^ 16 := (mul_pow _ _ _).symm
      _ ≤ (4 ^ N) ^ 16 := Nat.pow_le_pow_left hch 16
      _ = (4 ^ 16) ^ N := by rw [← pow_mul, mul_comm N 16, pow_mul]
      _ ≤ (2 ^ 13 * 3 ^ 12) ^ N := Nat.pow_le_pow_left hconst N
      _ = 3 ^ (12 * N) * 2 ^ (13 * N) := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm]
  exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide))

/-- **Explicit Linear `INDEX_N` 1-Way Distributional Space Floor (error `≤ 1/16`):**
Every 1-way `S`-bit protocol predicting `INDEX_N` with error rate `≤ 1/16` satisfies
`3 * N ≤ 8 * (S + 1)` (hence `N / 4 ≤ S` unconditionally for all `N : ℕ`). -/
theorem index_oneWay_dist_linear_16 {N S : ℕ}
    (P : OneWayProtocol (Fin N → Bool) (Fin N) Bool S)
    (hErr : 16 * indexErrorCount P ≤ 2 ^ N * N) :
    3 * N ≤ 8 * (S + 1) := by
  have hrd := index_oneWay_dist_space_lower (errNum := 1) (errDen := 16) (by decide) P
    (by simpa using hErr)
  set D := (2 * 1 * N) / 16 with hD_def
  have hD8 : 8 * D ≤ N := by dsimp only [D]; omega
  have hvol := hammingBallVolume_eighth_pow_le hD8
  have hpow : 2 ^ (8 * N) ≤ 2 ^ (8 * (S + 1) + 5 * N) := by
    calc 2 ^ (8 * N)
        = (2 ^ N) ^ 8 := by rw [← pow_mul, mul_comm]
      _ ≤ (2 * (2 ^ S * Compression.hammingBallVolume 2 N D)) ^ 8 := Nat.pow_le_pow_left hrd 8
      _ = (2 ^ (S + 1) * Compression.hammingBallVolume 2 N D) ^ 8 := by
          rw [← mul_assoc, ← pow_succ']
      _ = 2 ^ (8 * (S + 1)) * Compression.hammingBallVolume 2 N D ^ 8 := by
          rw [mul_pow, ← pow_mul, mul_comm (S + 1) 8]
      _ ≤ 2 ^ (8 * (S + 1)) * 2 ^ (5 * N) := Nat.mul_le_mul_left _ hvol
      _ = 2 ^ (8 * (S + 1) + 5 * N) := (pow_add _ _ _).symm
  have hexp := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  omega

/-- Corollary of `index_oneWay_dist_linear_16`: error rate `≤ 1/16` forces `N / 4 ≤ S` for all `N`. -/
theorem index_oneWay_dist_quarter_16 {N S : ℕ}
    (P : OneWayProtocol (Fin N → Bool) (Fin N) Bool S)
    (hErr : 16 * indexErrorCount P ≤ 2 ^ N * N) :
    N / 4 ≤ S := by
  have h := index_oneWay_dist_linear_16 P hErr
  omega

/-- **Explicit Linear `INDEX_N` 1-Way Distributional Space Floor (error `≤ 1/8`, i.e., `7/8`
accuracy):** Every 1-way `S`-bit protocol predicting `INDEX_N` with error rate `≤ 1/8` satisfies
`3 * N ≤ 16 * (S + 1)`. -/
theorem index_oneWay_dist_linear_8 {N S : ℕ}
    (P : OneWayProtocol (Fin N → Bool) (Fin N) Bool S)
    (hErr : 8 * indexErrorCount P ≤ 2 ^ N * N) :
    3 * N ≤ 16 * (S + 1) := by
  have hrd := index_oneWay_dist_space_lower (errNum := 1) (errDen := 8) (by decide) P
    (by simpa using hErr)
  set D := (2 * 1 * N) / 8 with hD_def
  have hD4 : 4 * D ≤ N := by dsimp only [D]; omega
  have hvol := hammingBallVolume_quarter_pow_le hD4
  have hpow : 2 ^ (16 * N) ≤ 2 ^ (16 * (S + 1) + 13 * N) := by
    calc 2 ^ (16 * N)
        = (2 ^ N) ^ 16 := by rw [← pow_mul, mul_comm]
      _ ≤ (2 * (2 ^ S * Compression.hammingBallVolume 2 N D)) ^ 16 := Nat.pow_le_pow_left hrd 16
      _ = (2 ^ (S + 1) * Compression.hammingBallVolume 2 N D) ^ 16 := by
          rw [← mul_assoc, ← pow_succ']
      _ = 2 ^ (16 * (S + 1)) * Compression.hammingBallVolume 2 N D ^ 16 := by
          rw [mul_pow, ← pow_mul, mul_comm (S + 1) 16]
      _ ≤ 2 ^ (16 * (S + 1)) * 2 ^ (13 * N) := Nat.mul_le_mul_left _ hvol
      _ = 2 ^ (16 * (S + 1) + 13 * N) := (pow_add _ _ _).symm
  have hexp := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  omega

/-- **Randomized `INDEX_N` 1-Way Space Floor:**
Averaging over any finite nonempty random seed space `Ω` extracts a deterministic seed satisfying
the exact `Compression.rate_distortion_lower_bound` volume floor. -/
theorem index_oneWay_rand_space_lower {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {N S errNum errDen : ℕ} (hDen : 0 < errDen)
    (P : Ω → OneWayProtocol (Fin N → Bool) (Fin N) Bool S)
    (hErr : errDen * ∑ ω : Ω, indexErrorCount (P ω) ≤ errNum * (Fintype.card Ω * (2 ^ N * N))) :
    2 ^ N ≤ 2 * (2 ^ S * Compression.hammingBallVolume 2 N ((2 * errNum * N) / errDen)) := by
  obtain ⟨ωStar, hω⟩ := exists_min_seed (fun ω : Ω => indexErrorCount (P ω))
  have hdet : errDen * indexErrorCount (P ωStar) ≤ errNum * (2 ^ N * N) := by
    have hmul : Fintype.card Ω * (errDen * indexErrorCount (P ωStar)) ≤
        Fintype.card Ω * (errNum * (2 ^ N * N)) := by
      calc Fintype.card Ω * (errDen * indexErrorCount (P ωStar))
          = errDen * (Fintype.card Ω * indexErrorCount (P ωStar)) := by ring
        _ ≤ errDen * ∑ ω : Ω, indexErrorCount (P ω) := Nat.mul_le_mul_left _ hω
        _ ≤ errNum * (Fintype.card Ω * (2 ^ N * N)) := hErr
        _ = Fintype.card Ω * (errNum * (2 ^ N * N)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul Fintype.card_pos
  exact index_oneWay_dist_space_lower hDen (P ωStar) hdet

/-- **Randomized Linear `INDEX_N` 1-Way Space Floor (error `≤ 1/16`):**
Every randomized 1-way `S`-bit protocol (and hence every randomized 1-pass `S`-bit streaming
algorithm) with average error `≤ 1/16` on `INDEX_N` satisfies `3 * N ≤ 8 * (S + 1)`. -/
theorem index_oneWay_rand_linear_16 {Ω : Type*} [Fintype Ω] [Nonempty Ω] {N S : ℕ}
    (P : Ω → OneWayProtocol (Fin N → Bool) (Fin N) Bool S)
    (hErr : 16 * ∑ ω : Ω, indexErrorCount (P ω) ≤ Fintype.card Ω * (2 ^ N * N)) :
    3 * N ≤ 8 * (S + 1) := by
  obtain ⟨ωStar, hω⟩ := exists_min_seed (fun ω : Ω => indexErrorCount (P ω))
  have hdet : 16 * indexErrorCount (P ωStar) ≤ 2 ^ N * N := by
    have hmul : Fintype.card Ω * (16 * indexErrorCount (P ωStar)) ≤
        Fintype.card Ω * (2 ^ N * N) := by
      calc Fintype.card Ω * (16 * indexErrorCount (P ωStar))
          = 16 * (Fintype.card Ω * indexErrorCount (P ωStar)) := by ring
        _ ≤ 16 * ∑ ω : Ω, indexErrorCount (P ω) := Nat.mul_le_mul_left _ hω
        _ ≤ Fintype.card Ω * (2 ^ N * N) := hErr
    exact Nat.le_of_mul_le_mul_left hmul Fintype.card_pos
  exact index_oneWay_dist_linear_16 (P ωStar) hdet

/-! ### Frequency Moments `F_∞` / Duplicate Detection Lower Bounds -/

/-- Frequency of item `a` in `stream`. -/
def freq {α : Type*} [DecidableEq α] (stream : List α) (a : α) : ℕ :=
  stream.count a

/-- Maximum frequency `F_∞(stream)` over a finite universe `Fin U`. -/
def maxFreq {U : ℕ} (stream : List (Fin U)) : ℕ :=
  Finset.univ.sup (fun a : Fin U => freq stream a)

/-- Boolean duplicate indicator: `true` iff some item appears at least twice (`F_∞ ≥ 2`). -/
def hasDuplicate {α : Type*} [DecidableEq α] (stream : List α) : Bool :=
  decide (¬ stream.Nodup)

theorem nodup_iff_forall_freq_le_one {α : Type*} [DecidableEq α] (stream : List α) :
    stream.Nodup ↔ ∀ a, freq stream a ≤ 1 := by
  simpa [freq] using List.nodup_iff_count_le_one (l := stream)

theorem maxFreq_le_one_iff_nodup {U : ℕ} (stream : List (Fin U)) :
    maxFreq stream ≤ 1 ↔ stream.Nodup := by
  rw [nodup_iff_forall_freq_le_one]
  unfold maxFreq
  simp [Finset.sup_le_iff]

theorem two_le_maxFreq_iff_not_nodup {U : ℕ} (stream : List (Fin U)) :
    2 ≤ maxFreq stream ↔ ¬ stream.Nodup := by
  rw [← maxFreq_le_one_iff_nodup]
  omega

/-- Variable-length subset stream encoding `x : Fin m → Bool` into `Fin N` (`m ≤ N`). -/
def subsetStream (m N : ℕ) (hm : m ≤ N) (x : Fin m → Bool) : List (Fin N) :=
  (List.finRange m).filterMap fun i =>
    if x i then some ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ else none

theorem subsetStream_length_le (m N : ℕ) (hm : m ≤ N) (x : Fin m → Bool) :
    (subsetStream m N hm x).length ≤ m := by
  unfold subsetStream
  exact (List.length_filterMap_le _ _).trans (by simp)

theorem mem_subsetStream_iff (m N : ℕ) (hm : m ≤ N) (x : Fin m → Bool) (j : Fin m) :
    (⟨j.val, lt_of_lt_of_le j.isLt hm⟩ : Fin N) ∈ subsetStream m N hm x ↔ x j = true := by
  unfold subsetStream
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i, _, hi⟩
    split_ifs at hi with hxi
    · have hij : i = j := Fin.ext (congrArg (Fin.val : Fin N → ℕ) (Option.some.inj hi))
      rwa [hij] at hxi
  · intro hxj
    exact ⟨j, List.mem_finRange j, by simp [hxj]⟩

theorem subsetStream_nodup (m N : ℕ) (hm : m ≤ N) (x : Fin m → Bool) :
    (subsetStream m N hm x).Nodup := by
  unfold subsetStream
  apply List.Nodup.filterMap _ (List.nodup_finRange m)
  intro i j a hi hj
  split_ifs at hi hj with hxi hxj
  · have h1 := Option.some.inj hi
    have h2 := Option.some.inj hj
    exact Fin.ext (congrArg (Fin.val : Fin N → ℕ) (h1.trans h2.symm))
  · cases hj
  · cases hi
  · cases hi

theorem subsetStream_append_query_maxFreq (m N : ℕ) (hm : m ≤ N)
    (x : Fin m → Bool) (j : Fin m) :
    let q : Fin N := ⟨j.val, lt_of_lt_of_le j.isLt hm⟩
    (x j = true → 2 ≤ maxFreq (subsetStream m N hm x ++ [q])) ∧
    (x j = false → maxFreq (subsetStream m N hm x ++ [q]) ≤ 1) := by
  intro q
  have hnodup : (subsetStream m N hm x ++ [q]).Nodup ↔ q ∉ subsetStream m N hm x := by
    rw [List.nodup_append]
    simp only [subsetStream_nodup m N hm x, List.nodup_cons, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_self, List.mem_singleton, forall_eq, true_and]
    exact ⟨fun h hmem => h q hmem rfl, fun h a ha heq => h (heq ▸ ha)⟩
  rw [two_le_maxFreq_iff_not_nodup, maxFreq_le_one_iff_nodup, hnodup,
    mem_subsetStream_iff m N hm x j]
  constructor
  · intro h; simp [h]
  · intro h; simp [h]

/-- **Deterministic `F_∞` / Duplicate-Detection 1-Pass Space Floor:**
Any deterministic 1-pass `S`-bit streaming algorithm over `Fin N` (`m ≤ N`) distinguishing
`F_∞ ≤ 1` from `F_∞ ≥ 2` on streams of length `≤ m + 1` requires `m ≤ S` bits. -/
theorem stream_maxFreq_1Pass_exact_space_ge {m N S : ℕ} (hm : m ≤ N)
    (A : StreamingAlgo (Fin N) S Bool)
    (hLow : ∀ s : List (Fin N), s.length ≤ m + 1 → maxFreq s ≤ 1 → A.runPasses 1 s = false)
    (hHigh : ∀ s : List (Fin N), s.length ≤ m + 1 → 2 ≤ maxFreq s → A.runPasses 1 s = true) :
    m ≤ S := by
  apply index_1Pass_exact_space_ge A (subsetStream m N hm)
    (fun j => [(⟨j.val, lt_of_lt_of_le j.isLt hm⟩ : Fin N)])
  intro x j
  have hlen : (subsetStream m N hm x ++ [(⟨j.val, lt_of_lt_of_le j.isLt hm⟩ : Fin N)]).length ≤
      m + 1 := by
    simpa using Nat.add_le_add_right (subsetStream_length_le m N hm x) 1
  have hmf := subsetStream_append_query_maxFreq m N hm x j
  unfold indexFn
  cases hxj : x j
  · exact hLow _ hlen (hmf.2 hxj)
  · exact hHigh _ hlen (hmf.1 hxj)

/-- **Randomized / Distributional `F_∞` / Duplicate-Detection 1-Pass Space Floor:**
For any randomized 1-pass `S`-bit streaming algorithm `alg : Ω → StreamingAlgo (Fin N) S Bool`
(`m ≤ N`) whose average error on the `INDEX_m`-induced `F_∞ ∈ {1, 2}` stream distribution is at
most `1/16`, the memory budget must satisfy `3 * m ≤ 8 * (S + 1)` (hence `m / 4 ≤ S`
unconditionally for all `m : ℕ`).
-/
theorem stream_maxFreq_1Pass_rand_space_ge {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {m N S : ℕ} (hm : m ≤ N) (alg : RandStreamingAlgo Ω (Fin N) S Bool)
    (hErr : 16 * ∑ ω : Ω,
      (Finset.univ.filter fun u : (Fin m → Bool) × Fin m =>
        (alg ω).runPasses 1 (subsetStream m N hm u.1 ++ [⟨u.2.val, lt_of_lt_of_le u.2.isLt hm⟩]) ≠
          decide (2 ≤ maxFreq (subsetStream m N hm u.1 ++
            [⟨u.2.val, lt_of_lt_of_le u.2.isLt hm⟩]))).card ≤
      Fintype.card Ω * (2 ^ m * m)) :
    3 * m ≤ 8 * (S + 1) := by
  let P : Ω → OneWayProtocol (Fin m → Bool) (Fin m) Bool S := fun ω =>
    streaming_1Pass_to_oneWay (alg ω) (subsetStream m N hm)
      (fun j => [⟨j.val, lt_of_lt_of_le j.isLt hm⟩])
  apply index_oneWay_rand_linear_16 P
  have heq : ∀ ω : Ω,
      indexErrorCount (P ω) =
        (Finset.univ.filter fun u : (Fin m → Bool) × Fin m =>
          (alg ω).runPasses 1 (subsetStream m N hm u.1 ++ [⟨u.2.val, lt_of_lt_of_le u.2.isLt hm⟩]) ≠
            decide (2 ≤ maxFreq (subsetStream m N hm u.1 ++
              [⟨u.2.val, lt_of_lt_of_le u.2.isLt hm⟩]))).card := by
    intro ω
    unfold indexErrorCount
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, streaming_1Pass_to_oneWay_eval]
    have hmf := subsetStream_append_query_maxFreq m N hm u.1 u.2
    have hdec : decide (2 ≤ maxFreq (subsetStream m N hm u.1 ++
        [⟨u.2.val, lt_of_lt_of_le u.2.isLt hm⟩])) = indexFn m u.1 u.2 := by
      unfold indexFn
      cases h : u.1 u.2
      · exact decide_eq_false (by have := hmf.2 h; omega)
      · exact decide_eq_true (hmf.1 h)
    rw [hdec]
  simpa [heq] using hErr

/-- **Combined `F_∞` / Duplicate-Detection 1-Pass Space Floor (`stream_maxFreq_1Pass_space_ge`):**
For any `m ≤ N` and any 1-pass `S`-bit streaming algorithm `A : StreamingAlgo (Fin N) S Bool`:
1. If `A` deterministically distinguishes `F_∞ ≤ 1` from `F_∞ ≥ 2` on streams of length `≤ m + 1`,
   then `m ≤ S`.
2. Even distributionally on the `INDEX_m`-induced `F_∞ ∈ {1, 2}` stream distribution with error
   rate `≤ 1/16`, `3 * m ≤ 8 * (S + 1)` and `m / 4 ≤ S`. -/
theorem stream_maxFreq_1Pass_space_ge {m N S : ℕ} (hm : m ≤ N)
    (A : StreamingAlgo (Fin N) S Bool) :
    ((∀ s : List (Fin N), s.length ≤ m + 1 → maxFreq s ≤ 1 → A.runPasses 1 s = false) →
     (∀ s : List (Fin N), s.length ≤ m + 1 → 2 ≤ maxFreq s → A.runPasses 1 s = true) →
      m ≤ S) ∧
    (16 * (Finset.univ.filter fun u : (Fin m → Bool) × Fin m =>
        A.runPasses 1 (subsetStream m N hm u.1 ++ [⟨u.2.val, lt_of_lt_of_le u.2.isLt hm⟩]) ≠
          decide (2 ≤ maxFreq (subsetStream m N hm u.1 ++
            [⟨u.2.val, lt_of_lt_of_le u.2.isLt hm⟩]))).card ≤ 2 ^ m * m →
      3 * m ≤ 8 * (S + 1) ∧ m / 4 ≤ S) := by
  refine ⟨fun hLow hHigh => stream_maxFreq_1Pass_exact_space_ge hm A hLow hHigh, fun hErr => ?_⟩
  have hlin := stream_maxFreq_1Pass_rand_space_ge (Ω := Unit) hm (fun _ => A) (by simpa using hErr)
  exact ⟨hlin, by omega⟩

/-- Fixed-length (`m + 1`) stream encoding over any injective alphabet map `enc : Fin (2 * m) → α`,
where `x_i = true` emits `enc i` and `x_i = false` emits `enc (m + i)`, followed by query `enc j`.
Every stream has exact length `m + 1`, and has a duplicate (`F_∞ = 2`) iff `x j = true`. -/
def fixedLenPrefix {α : Type*} (m : ℕ) (enc : Fin (2 * m) → α) (x : Fin m → Bool) : List α :=
  (List.finRange m).map fun i =>
    if x i then enc ⟨i.val, by omega⟩ else enc ⟨m + i.val, by omega⟩

theorem fixedLenPrefix_length {α : Type*} (m : ℕ) (enc : Fin (2 * m) → α) (x : Fin m → Bool) :
    (fixedLenPrefix m enc x).length = m := by
  simp [fixedLenPrefix]

theorem fixedLenPrefix_nodup {α : Type*} (m : ℕ) (enc : Fin (2 * m) → α)
    (henc : Function.Injective enc) (x : Fin m → Bool) :
    (fixedLenPrefix m enc x).Nodup := by
  unfold fixedLenPrefix
  apply List.Nodup.map _ (List.nodup_finRange m)
  intro i j hij
  dsimp only at hij
  split_ifs at hij with hxi hxj hxj <;>
    have hval := congrArg (Fin.val : Fin (2 * m) → ℕ) (henc hij) <;>
    dsimp only at hval <;>
    exact Fin.ext (by omega)

theorem mem_fixedLenPrefix_iff {α : Type*} (m : ℕ) (enc : Fin (2 * m) → α)
    (henc : Function.Injective enc) (x : Fin m → Bool) (j : Fin m) :
    enc ⟨j.val, by omega⟩ ∈ fixedLenPrefix m enc x ↔ x j = true := by
  unfold fixedLenPrefix
  rw [List.mem_map]
  constructor
  · rintro ⟨i, _, hi⟩
    split_ifs at hi with hxi
    · have hij : i = j := Fin.ext (congrArg (Fin.val : Fin (2 * m) → ℕ) (henc hi))
      rwa [hij] at hxi
    · have hval := congrArg (Fin.val : Fin (2 * m) → ℕ) (henc hi)
      dsimp only at hval
      omega
  · intro hxj
    exact ⟨j, List.mem_finRange j, by simp [hxj]⟩

theorem fixedLenQuery_hasDuplicate {α : Type*} [DecidableEq α] (m : ℕ)
    (enc : Fin (2 * m) → α) (henc : Function.Injective enc) (x : Fin m → Bool) (j : Fin m) :
    hasDuplicate (fixedLenPrefix m enc x ++ [enc ⟨j.val, by omega⟩]) = x j := by
  unfold hasDuplicate
  have hnodup : (fixedLenPrefix m enc x ++ [enc ⟨j.val, by omega⟩]).Nodup ↔
      enc ⟨j.val, by omega⟩ ∉ fixedLenPrefix m enc x := by
    rw [List.nodup_append]
    simp only [fixedLenPrefix_nodup m enc henc x, List.nodup_cons, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_self, List.mem_singleton, forall_eq, true_and]
    exact ⟨fun h hmem => h _ hmem rfl, fun h a ha heq => h (heq ▸ ha)⟩
  have hiff : ¬ (fixedLenPrefix m enc x ++ [enc ⟨j.val, by omega⟩]).Nodup ↔ x j = true := by
    rw [hnodup, not_not, mem_fixedLenPrefix_iff m enc henc x j]
  cases h : x j
  · exact decide_eq_false (by rw [hiff]; simp [h])
  · exact decide_eq_true (hiff.mpr h)

/-! ## Part 3 — Alon–Matias–Szegedy (`AMS` 1999) `F₂` Tug-of-War Sketch & Explicit 4-Wise Hashing -/

/-- Exact second frequency moment `F₂(stream) = ∑ a, (freq stream a)²`. -/
def F2 {U : ℕ} (stream : List (Fin U)) : ℝ :=
  ∑ a : Fin U, (freq stream a : ℝ) ^ 2

theorem F2_nonneg {U : ℕ} (stream : List (Fin U)) : 0 ≤ F2 stream :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem F2_eq_zero_iff {U : ℕ} (stream : List (Fin U)) :
    F2 stream = 0 ↔ stream = [] := by
  constructor
  · intro h
    have hall : ∀ a : Fin U, (freq stream a : ℝ) ^ 2 = 0 := by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg (freq stream a : ℝ)).mp h
      intro a
      exact h0 a (Finset.mem_univ a)
    cases stream with
    | nil => rfl
    | cons a rest =>
      have ha := hall a
      have hpos : 0 < freq (a :: rest) a := by simp [freq]
      have hposR : (0 : ℝ) < (freq (a :: rest) a : ℝ) ^ 2 := by positivity
      linarith
  · rintro rfl
    simp [F2, freq]

/-- A finite family of `±1`-valued hash functions `h : Ω → Fin U → ℝ` is **4-wise independent**
(uniform `±1`) if every value lies in `{1, -1}` and every nonempty product of up to `4` distinct
keys sums to `0` over `Ω`. -/
structure IsFourWiseIndepSign {Ω : Type*} [Fintype Ω] [Nonempty Ω] {U : ℕ}
    (h : Ω → Fin U → ℝ) : Prop where
  sign : ∀ ω a, h ω a = 1 ∨ h ω a = -1
  prod_zero : ∀ s : Finset (Fin U), s.Nonempty → s.card ≤ 4 →
    ∑ ω : Ω, ∏ a ∈ s, h ω a = 0

namespace IsFourWiseIndepSign

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω] {U : ℕ} {h : Ω → Fin U → ℝ}

theorem sq_eq_one (hh : IsFourWiseIndepSign h) (ω : Ω) (a : Fin U) :
    h ω a ^ 2 = 1 := by
  rcases hh.sign ω a with h1 | h1 <;> rw [h1] <;> norm_num

theorem mul_self_eq_one (hh : IsFourWiseIndepSign h) (ω : Ω) (a : Fin U) :
    h ω a * h ω a = 1 := by
  rcases hh.sign ω a with h1 | h1 <;> rw [h1] <;> norm_num

theorem sum_eq_zero (hh : IsFourWiseIndepSign h) (a : Fin U) :
    ∑ ω : Ω, h ω a = 0 := by
  simpa using hh.prod_zero {a} (Finset.singleton_nonempty a) (by simp)

theorem pair_sum (hh : IsFourWiseIndepSign h) (a b : Fin U) :
    ∑ ω : Ω, h ω a * h ω b = if a = b then (Fintype.card Ω : ℝ) else 0 := by
  by_cases hab : a = b
  · subst hab
    simp [hh.mul_self_eq_one]
  · simp only [hab, ↓reduceIte]
    have hcard : ({a, b} : Finset (Fin U)).card ≤ 4 := by
      rw [Finset.card_pair hab]; decide
    have h0 := hh.prod_zero {a, b} (Finset.insert_nonempty _ _) hcard
    simpa [Finset.prod_pair hab] using h0

theorem quad_sum (hh : IsFourWiseIndepSign h) (a b c d : Fin U) :
    ∑ ω : Ω, h ω a * h ω b * h ω c * h ω d =
      if (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) then
        (Fintype.card Ω : ℝ)
      else 0 := by
  by_cases hab : a = b
  · subst hab
    have hsimp : ∀ ω : Ω, h ω a * h ω a * h ω c * h ω d = h ω c * h ω d := fun ω => by
      rw [hh.mul_self_eq_one ω a, one_mul]
    simp_rw [hsimp]
    rw [hh.pair_sum c d]
    by_cases hcd : c = d
    · simp [hcd]
    · simp only [hcd, true_and, false_or, ↓reduceIte]
      split_ifs with hor
      · rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd rfl hcd
      · rfl
  · by_cases hac : a = c
    · subst hac
      have hsimp : ∀ ω : Ω, h ω a * h ω b * h ω a * h ω d = h ω b * h ω d := fun ω => by
        calc h ω a * h ω b * h ω a * h ω d
            = (h ω a * h ω a) * (h ω b * h ω d) := by ring
          _ = h ω b * h ω d := by rw [hh.mul_self_eq_one ω a, one_mul]
      simp_rw [hsimp]
      rw [hh.pair_sum b d]
      by_cases hbd : b = d
      · simp [hbd]
      · simp only [hab, hbd, false_and, true_and, false_or, ↓reduceIte]
        split_ifs with hda
        · exact absurd hda.2.symm hab
        · rfl
    · by_cases had : a = d
      · subst had
        have hsimp : ∀ ω : Ω, h ω a * h ω b * h ω c * h ω a = h ω b * h ω c := fun ω => by
          calc h ω a * h ω b * h ω c * h ω a
              = (h ω a * h ω a) * (h ω b * h ω c) := by ring
            _ = h ω b * h ω c := by rw [hh.mul_self_eq_one ω a, one_mul]
        simp_rw [hsimp]
        rw [hh.pair_sum b c]
        by_cases hbc : b = c <;> simp [hab, hac, hbc]
      · simp only [hab, hac, had, false_and, or_self, ↓reduceIte]
        by_cases hbc : b = c
        · subst hbc
          have hsimp : ∀ ω : Ω, h ω a * h ω b * h ω b * h ω d = h ω a * h ω d := fun ω => by
            calc h ω a * h ω b * h ω b * h ω d
                = (h ω b * h ω b) * (h ω a * h ω d) := by ring
              _ = h ω a * h ω d := by rw [hh.mul_self_eq_one ω b, one_mul]
          simp_rw [hsimp]
          rw [hh.pair_sum a d]
          simp [had]
        · by_cases hbd : b = d
          · subst hbd
            have hsimp : ∀ ω : Ω, h ω a * h ω b * h ω c * h ω b = h ω a * h ω c := fun ω => by
              calc h ω a * h ω b * h ω c * h ω b
                  = (h ω b * h ω b) * (h ω a * h ω c) := by ring
                _ = h ω a * h ω c := by rw [hh.mul_self_eq_one ω b, one_mul]
            simp_rw [hsimp]
            rw [hh.pair_sum a c]
            simp [hac]
          · by_cases hcd : c = d
            · subst hcd
              have hsimp : ∀ ω : Ω, h ω a * h ω b * h ω c * h ω c = h ω a * h ω b := fun ω => by
                calc h ω a * h ω b * h ω c * h ω c
                    = (h ω c * h ω c) * (h ω a * h ω b) := by ring
                  _ = h ω a * h ω b := by rw [hh.mul_self_eq_one ω c, one_mul]
              simp_rw [hsimp]
              rw [hh.pair_sum a b]
              simp [hab]
            · let s : Finset (Fin U) := {a, b, c, d}
              have hcard : s.card ≤ 4 := by
                calc s.card
                    ≤ ({b, c, d} : Finset (Fin U)).card + 1 := Finset.card_insert_le _ _
                  _ ≤ (({c, d} : Finset (Fin U)).card + 1) + 1 :=
                      Nat.add_le_add_right (Finset.card_insert_le _ _) 1
                  _ ≤ ((({d} : Finset (Fin U)).card + 1) + 1) + 1 :=
                      Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
                  _ = 4 := by simp
              have hprod : ∀ ω : Ω, ∏ x ∈ s, h ω x = h ω a * h ω b * h ω c * h ω d := by
                intro ω
                simp only [s]
                rw [Finset.prod_insert (by simp [hab, hac, had]),
                  Finset.prod_insert (by simp [hbc, hbd]),
                  Finset.prod_insert (by simp [hcd]),
                  Finset.prod_singleton]
                ring
              have h0 := hh.prod_zero s (Finset.insert_nonempty _ _) hcard
              simpa [hprod] using h0

/-- **Exact Joint Uniformity of `IsFourWiseIndepSign`:**
For any `d ≤ 4`, any `d` distinct keys `x : Fin d → Fin U`, and any target signs
`σ : Fin d → Bool`, the number of seeds `ω ∈ Ω` realizing `(h ω (x i))_i = σ` is exact:
`2 ^ d * |{ω | ∀ i, h ω (x i) = target i}| = |Ω|`. -/
theorem joint_uniform (hh : IsFourWiseIndepSign h) {d : ℕ} (hd : d ≤ 4)
    (x : Fin d → Fin U) (hx : Function.Injective x) (σ : Fin d → Bool) :
    2 ^ d * (Finset.univ.filter fun ω : Ω =>
      ∀ i : Fin d, h ω (x i) = if σ i then (-1 : ℝ) else 1).card = Fintype.card Ω := by
  classical
  let target : Fin d → ℝ := fun i => if σ i then -1 else 1
  have htarget_sign : ∀ i, target i = 1 ∨ target i = -1 := fun i => by
    dsimp only [target]; cases σ i <;> simp
  have hind : ∀ ω : Ω,
      ∏ i : Fin d, (1 + target i * h ω (x i)) =
        if ∀ i : Fin d, h ω (x i) = target i then (2 : ℝ) ^ d else 0 := by
    intro ω
    by_cases hall : ∀ i : Fin d, h ω (x i) = target i
    · rw [ite_eq_left hall]
      have h2 : ∀ i : Fin d, 1 + target i * h ω (x i) = 2 := fun i => by
        rw [hall i]
        rcases htarget_sign i with h1 | h1 <;> rw [h1] <;> norm_num
      simp [h2]
    · rw [ite_eq_right hall]
      push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      apply Finset.prod_eq_zero (Finset.mem_univ i₀)
      rcases htarget_sign i₀ with ht | ht <;> rcases hh.sign ω (x i₀) with hs | hs
      · exact absurd (hs.trans ht.symm) hi₀
      · rw [ht, hs]; norm_num
      · rw [ht, hs]; norm_num
      · exact absurd (hs.trans ht.symm) hi₀
  have hsum_lhs :
      ∑ ω : Ω, ∏ i : Fin d, (1 + target i * h ω (x i)) =
        (2 : ℝ) ^ d * ((Finset.univ.filter fun ω : Ω =>
          ∀ i : Fin d, h ω (x i) = target i).card : ℝ) := by
    simp_rw [hind]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsum_rhs :
      ∑ ω : Ω, ∏ i : Fin d, (1 + target i * h ω (x i)) = (Fintype.card Ω : ℝ) := by
    have hexp' : ∀ ω : Ω,
        ∏ i : Fin d, (1 + target i * h ω (x i)) =
          ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset,
            (∏ i ∈ S, target i) * (∏ i ∈ S, h ω (x i)) := by
      intro ω
      have hflip : ∀ i : Fin d, 1 + target i * h ω (x i) = target i * h ω (x i) + 1 :=
        fun i => add_comm _ _
      simp_rw [hflip]
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib]
    simp_rw [hexp']
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single (∅ : Finset (Fin d))]
    · simp
    · intro S hS hSne
      have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSne
      rw [← Finset.mul_sum]
      have hcardS : (S.image x).card ≤ 4 := by
        calc (S.image x).card
            = S.card := Finset.card_image_of_injective S hx
          _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_univ S
          _ = d := Fintype.card_fin d
          _ ≤ 4 := hd
      have hzero : ∑ ω : Ω, ∏ i ∈ S, h ω (x i) = 0 := by
        have himg : ∀ ω : Ω, ∏ i ∈ S, h ω (x i) = ∏ a ∈ S.image x, h ω a := fun ω =>
          (Finset.prod_image (fun i _ j _ hij => hx hij)).symm
        simp_rw [himg]
        exact hh.prod_zero (S.image x) (hne.image x) hcardS
      rw [hzero, mul_zero]
    · intro hmem
      exact absurd (Finset.empty_mem_powerset _) hmem
  have hreal : (2 : ℝ) ^ d * ((Finset.univ.filter fun ω : Ω =>
      ∀ i : Fin d, h ω (x i) = target i).card : ℝ) = (Fintype.card Ω : ℝ) :=
    hsum_lhs.symm.trans hsum_rhs
  have hnat : 2 ^ d * (Finset.univ.filter fun ω : Ω =>
      ∀ i : Fin d, h ω (x i) = target i).card = Fintype.card Ω := by
    exact_mod_cast hreal
  simpa only [target] using hnat

end IsFourWiseIndepSign

/-! ### Explicit 4-Wise Independent `±1` Hash Family over `GaloisField 2 k` -/

/-- The finite field `𝔽_{2^k}` (`GaloisField 2 k`). -/
abbrev GF2 (k : ℕ) := GaloisField 2 k

noncomputable instance instFintypeGF2 (k : ℕ) : Fintype (GF2 k) :=
  Fintype.ofFinite (GF2 k)

theorem card_gf2 (k : ℕ) (hk : 1 ≤ k) : Fintype.card (GF2 k) = 2 ^ k := by
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 k (by omega)]

/-- Seed space for the degree-`≤ 3` polynomial hash family over `𝔽_{2^k}` (`4 * k` random bits). -/
abbrev FourWiseSeed (k : ℕ) := Fin 4 → GF2 k

theorem card_fourWiseSeed (k : ℕ) (hk : 1 ≤ k) :
    Fintype.card (FourWiseSeed k) = 2 ^ (4 * k) := by
  simp only [FourWiseSeed, Fintype.card_fun, Fintype.card_fin, card_gf2 k hk, ← pow_mul, mul_comm]

/-- A nonzero `𝔽_2`-linear bit extraction functional `GF2 k →ₗ[ZMod 2] ZMod 2` (coordinate `0` in a
`ZMod 2`-basis of `GF2 k`). -/
noncomputable def gf2BasisIdx (k : ℕ) :
    Module.Basis.ofVectorSpaceIndex (ZMod 2) (GF2 k) := by
  have hne : Nonempty (Module.Basis.ofVectorSpaceIndex (ZMod 2) (GF2 k)) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    let b := Module.Basis.ofVectorSpace (ZMod 2) (GF2 k)
    have h1 : (1 : GF2 k) = 0 := by
      have hrepr : b.repr (1 : GF2 k) = 0 := by
        ext i; exact isEmptyElim i
      exact b.repr.injective (by simp [hrepr])
    exact one_ne_zero h1
  exact Classical.choice hne

noncomputable def gf2Bit (k : ℕ) : GF2 k →ₗ[ZMod 2] ZMod 2 :=
  (Module.Basis.ofVectorSpace (ZMod 2) (GF2 k)).coord (gf2BasisIdx k)

private theorem gf2Bit_exists_one (k : ℕ) : ∃ u : GF2 k, gf2Bit k u = 1 := by
  let b := Module.Basis.ofVectorSpace (ZMod 2) (GF2 k)
  refine ⟨b (gf2BasisIdx k), ?_⟩
  change b.repr (b (gf2BasisIdx k)) (gf2BasisIdx k) = 1
  rw [b.repr_self]
  simp

/-- Additive `±1` character on `GF2 k` induced by `gf2Bit k`. -/
noncomputable def gf2Sign (k : ℕ) (z : GF2 k) : ℝ :=
  if gf2Bit k z = 0 then 1 else -1

private theorem gf2Sign_zero (k : ℕ) : gf2Sign k 0 = 1 := by
  simp [gf2Sign]

private theorem gf2Sign_add (k : ℕ) (z₁ z₂ : GF2 k) :
    gf2Sign k (z₁ + z₂) = gf2Sign k z₁ * gf2Sign k z₂ := by
  have hbit : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by
    intro x; fin_cases x
    · left; rfl
    · right; rfl
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases hbit (gf2Bit k z₁) with h1 | h1 <;> rcases hbit (gf2Bit k z₂) with h2 | h2 <;>
    simp [gf2Sign, map_add, h1, h2, h11, h10]

private theorem gf2Sign_finset_sum {ι : Type*} (k : ℕ) (s : Finset ι) (f : ι → GF2 k) :
    ∏ i ∈ s, gf2Sign k (f i) = gf2Sign k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gf2Sign_zero]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, gf2Sign_add]

/-- Evaluate the degree-`≤ 3` polynomial `c 0 + c 1 * x + c 2 * x^2 + c 3 * x^3` over `GF2 k`. -/
noncomputable def polyEval {k : ℕ} (c : FourWiseSeed k) (x : GF2 k) : GF2 k :=
  ∑ r : Fin 4, c r * x ^ (r : ℕ)

private theorem polyEval_add {k : ℕ} (c₁ c₂ : FourWiseSeed k) (x : GF2 k) :
    polyEval (c₁ + c₂) x = polyEval c₁ x + polyEval c₂ x := by
  unfold polyEval
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [add_mul]

/-- Canonical injection `Fin U ↪ GF2 k` for any universe `U ≤ 2 ^ k` (`1 ≤ k`). -/
noncomputable def gf2Embed (k U : ℕ) (hk : 1 ≤ k) (hU : U ≤ 2 ^ k) : Fin U ↪ GF2 k :=
  (Fin.castLEEmb hU).trans (Fintype.equivFinOfCardEq (card_gf2 k hk)).symm.toEmbedding

/-- **Explicit 4-Wise Independent `±1` Hash Family** over any universe `Fin U` (`U ≤ 2 ^ k`,
`1 ≤ k`): evaluates a random degree-`≤ 3` polynomial over `𝔽_{2^k}` (`4 * k` random bits) and
extracts a single `𝔽_2`-linear sign bit. -/
noncomputable def fourWiseHash (k U : ℕ) (hk : 1 ≤ k) (hU : U ≤ 2 ^ k)
    (c : FourWiseSeed k) (a : Fin U) : ℝ :=
  gf2Sign k (polyEval c (gf2Embed k U hk hU a))

/-- Boolean bit form of `fourWiseHash` (for streaming realizations). -/
noncomputable def fourWiseHashBool (k U : ℕ) (hk : 1 ≤ k) (hU : U ≤ 2 ^ k)
    (c : FourWiseSeed k) (a : Fin U) : Bool :=
  decide (gf2Bit k (polyEval c (gf2Embed k U hk hU a)) ≠ 0)

theorem fourWiseHash_eq_of_bool (k U : ℕ) (hk : 1 ≤ k) (hU : U ≤ 2 ^ k)
    (c : FourWiseSeed k) (a : Fin U) :
    fourWiseHash k U hk hU c a = if fourWiseHashBool k U hk hU c a then -1 else 1 := by
  unfold fourWiseHash fourWiseHashBool gf2Sign
  by_cases h : gf2Bit k (polyEval c (gf2Embed k U hk hU a)) = 0 <;> simp [h]

/-- **Explicit 4-Wise Independence Theorem:**
For every `k ≥ 1` and `U ≤ 2 ^ k`, `fourWiseHash k U hk hU` is an exact 4-wise independent uniform
`±1` hash family. Proof: for any nonempty `s` of size `≤ 4`, Lagrange interpolation over `𝔽_{2^k}`
produces a degree-`≤ 3` polynomial `P` vanishing on `T \ {x₀}` with `P(x₀) = u₀` (`gf2Bit u₀ = 1`);
shifting the seed `c ↦ c + c₀` negates the entire sum over `FourWiseSeed k`, forcing it to `0`. -/
theorem fourWiseHash_isFourWiseIndepSign (k U : ℕ) (hk : 1 ≤ k) (hU : U ≤ 2 ^ k) :
    IsFourWiseIndepSign (fourWiseHash k U hk hU) where
  sign c a := by
    unfold fourWiseHash gf2Sign
    split_ifs <;> simp
  prod_zero s hs hcard := by
    classical
    let emb := gf2Embed k U hk hU
    let T : Finset (GF2 k) := s.image emb
    have hTne : T.Nonempty := hs.image emb
    have hTcard : T.card ≤ 4 := by
      rw [Finset.card_image_of_injective s emb.injective]; exact hcard
    obtain ⟨x₀, hx₀⟩ := hTne
    let T' : Finset (GF2 k) := T.erase x₀
    have hT'card : T'.card ≤ 3 := by
      have h1 := Finset.card_erase_add_one hx₀
      change T'.card + 1 = T.card at h1
      omega
    -- Lagrange basis polynomial vanishing on `T \ {x₀}` and nonzero at `x₀`
    let Q : Polynomial (GF2 k) := ∏ y ∈ T', (Polynomial.X - Polynomial.C y)
    have hQdeg : Q.natDegree ≤ 3 := by
      calc Q.natDegree
          ≤ ∑ y ∈ T', (Polynomial.X - Polynomial.C y).natDegree :=
            Polynomial.natDegree_prod_le T' _
        _ = ∑ _y ∈ T', 1 := Finset.sum_congr rfl fun y _ => Polynomial.natDegree_X_sub_C y
        _ = T'.card := by simp
        _ ≤ 3 := hT'card
    have hQx₀ : Q.eval x₀ ≠ 0 := by
      rw [Polynomial.eval_prod]
      apply Finset.prod_ne_zero_iff.mpr
      intro y hy
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hy).symm
    have hQzero : ∀ y ∈ T', Q.eval y = 0 := by
      intro y hy
      rw [Polynomial.eval_prod]
      apply Finset.prod_eq_zero hy
      simp
    obtain ⟨u₀, hu₀⟩ := gf2Bit_exists_one k
    let P : Polynomial (GF2 k) := Polynomial.C (u₀ * (Q.eval x₀)⁻¹) * Q
    have hPdeg : P.natDegree < 4 :=
      lt_of_le_of_lt ((Polynomial.natDegree_C_mul_le _ _).trans hQdeg) (by decide)
    let c₀ : FourWiseSeed k := fun r => P.coeff r.val
    have hc₀_eval : ∀ x : GF2 k, polyEval c₀ x = P.eval x := by
      intro x
      rw [Polynomial.eval_eq_sum_range' hPdeg x, ← Fin.sum_univ_eq_sum_range]
      rfl
    have hsum_c₀ : ∑ x ∈ T, polyEval c₀ x = u₀ := by
      rw [← Finset.add_sum_erase T _ hx₀]
      have hrest : ∑ y ∈ T', polyEval c₀ y = 0 := by
        apply Finset.sum_eq_zero
        intro y hy
        rw [hc₀_eval y]
        simp [P, hQzero y hy]
      rw [hrest, add_zero, hc₀_eval x₀]
      simp [P, mul_assoc, inv_mul_cancel₀ hQx₀]
    have hprod_eq : ∀ c : FourWiseSeed k,
        ∏ a ∈ s, fourWiseHash k U hk hU c a = gf2Sign k (∑ x ∈ T, polyEval c x) := by
      intro c
      unfold fourWiseHash
      have himg : ∏ a ∈ s, gf2Sign k (polyEval c (emb a)) =
          ∏ x ∈ T, gf2Sign k (polyEval c x) :=
        (Finset.prod_image (f := fun x => gf2Sign k (polyEval c x))
          (fun a _ b _ hab => emb.injective hab)).symm
      rw [himg, gf2Sign_finset_sum]
    simp_rw [hprod_eq]
    have hsign_u₀ : gf2Sign k u₀ = -1 := by
      unfold gf2Sign
      rw [hu₀]
      simp
    have hshift :
        ∑ c : FourWiseSeed k, gf2Sign k (∑ x ∈ T, polyEval c x) =
          -(∑ c : FourWiseSeed k, gf2Sign k (∑ x ∈ T, polyEval c x)) := by
      calc ∑ c : FourWiseSeed k, gf2Sign k (∑ x ∈ T, polyEval c x)
          = ∑ c : FourWiseSeed k, gf2Sign k (∑ x ∈ T, polyEval (c + c₀) x) :=
            (Equiv.sum_comp (Equiv.addRight c₀) _).symm
        _ = ∑ c : FourWiseSeed k, gf2Sign k ((∑ x ∈ T, polyEval c x) + u₀) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            congr 1
            simp_rw [polyEval_add, Finset.sum_add_distrib, hsum_c₀]
        _ = ∑ c : FourWiseSeed k, gf2Sign k (∑ x ∈ T, polyEval c x) * (-1) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [gf2Sign_add, hsign_u₀]
        _ = -(∑ c : FourWiseSeed k, gf2Sign k (∑ x ∈ T, polyEval c x)) := by
            rw [← Finset.sum_mul]; ring
    linarith

/-! ### AMS (1999) Tug-of-War `F₂` Sketch, Unbiasedness, Variance & Chebyshev Concentration -/

/-- One-pass linear AMS Tug-of-War sketch accumulator: `acc ↦ acc + h a`. -/
def amsLinearSketch {U : ℕ} (h : Fin U → ℝ) (stream : List (Fin U)) : ℝ :=
  stream.foldl (fun acc a => acc + h a) 0

private theorem amsLinearSketch_foldl_shift {U : ℕ} (h : Fin U → ℝ) (s : List (Fin U)) (init : ℝ) :
    s.foldl (fun acc a => acc + h a) init = init + s.foldl (fun acc a => acc + h a) 0 := by
  induction s generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + h a), ih (h a)]
    ring

/-- The streaming accumulator equals the frequency inner product `∑ a, freq(a) * h(a)`. -/
theorem amsLinearSketch_eq_sum {U : ℕ} (h : Fin U → ℝ) (stream : List (Fin U)) :
    amsLinearSketch h stream = ∑ a : Fin U, (freq stream a : ℝ) * h a := by
  unfold amsLinearSketch
  induction stream with
  | nil => simp [freq]
  | cons x rest ih =>
    simp only [List.foldl_cons, zero_add]
    rw [amsLinearSketch_foldl_shift, ih]
    have hfreq : ∀ a : Fin U,
        (freq (x :: rest) a : ℝ) * h a =
          (if a = x then h a else 0) + (freq rest a : ℝ) * h a := by
      intro a
      unfold freq
      rw [List.count_cons]
      by_cases hax : a = x
      · subst hax; simp [add_mul, add_comm]
      · have hne : (x == a) = false := beq_false_of_ne (Ne.symm hax)
        simp [hax, hne]
    simp only [hfreq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The AMS Tug-of-War `F₂` estimator: square of the linear sketch. -/
def amsEstimator {U : ℕ} (h : Fin U → ℝ) (stream : List (Fin U)) : ℝ :=
  (amsLinearSketch h stream) ^ 2

/-- Expectation of the AMS estimator over uniform `ω ∈ Ω`. -/
noncomputable def amsExpectation {Ω : Type*} [Fintype Ω] {U : ℕ}
    (h : Ω → Fin U → ℝ) (stream : List (Fin U)) : ℝ :=
  (∑ ω : Ω, amsEstimator (h ω) stream) / (Fintype.card Ω : ℝ)

/-- Variance of the AMS estimator around `F₂(stream)` over uniform `ω ∈ Ω`. -/
noncomputable def amsVariance {Ω : Type*} [Fintype Ω] {U : ℕ}
    (h : Ω → Fin U → ℝ) (stream : List (Fin U)) : ℝ :=
  (∑ ω : Ω, (amsEstimator (h ω) stream - F2 stream) ^ 2) / (Fintype.card Ω : ℝ)

/-- **AMS (1999) Theorem 1 — Unbiasedness:**
Under any 4-wise (in fact 2-wise) independent `±1` hash family, `𝔼[Y] = F₂(stream)`. -/
theorem ams_f2_unbiased {Ω : Type*} [Fintype Ω] [Nonempty Ω] {U : ℕ}
    {h : Ω → Fin U → ℝ} (hh : IsFourWiseIndepSign h) (stream : List (Fin U)) :
    amsExpectation h stream = F2 stream := by
  have hcard_ne : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold amsExpectation
  rw [div_eq_iff hcard_ne]
  have hsq : ∀ ω : Ω, amsEstimator (h ω) stream =
      ∑ a : Fin U, ∑ b : Fin U,
        ((freq stream a : ℝ) * (freq stream b : ℝ)) * (h ω a * h ω b) := by
    intro ω
    unfold amsEstimator
    rw [amsLinearSketch_eq_sum, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  simp_rw [hsq]
  rw [Finset.sum_comm]
  calc ∑ a : Fin U, ∑ ω : Ω, ∑ b : Fin U,
        ((freq stream a : ℝ) * (freq stream b : ℝ)) * (h ω a * h ω b)
      = ∑ a : Fin U, ∑ b : Fin U,
        ((freq stream a : ℝ) * (freq stream b : ℝ)) * (∑ ω : Ω, h ω a * h ω b) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ a : Fin U, ∑ b : Fin U,
        if a = b then (freq stream a : ℝ) ^ 2 * (Fintype.card Ω : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [hh.pair_sum a b]
          by_cases hab : a = b
          · subst hab; simp [sq]
          · simp [hab]
    _ = F2 stream * (Fintype.card Ω : ℝ) := by
          unfold F2
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_ite_eq]
          simp

private theorem quad_indicator_split {U : ℕ} (a b c d : Fin U) :
    (if (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) then (1 : ℝ) else 0) =
      (if a = b ∧ c = d then 1 else 0) +
      (if a = c ∧ b = d ∧ a ≠ b then 1 else 0) +
      (if a = d ∧ b = c ∧ a ≠ b then 1 else 0) := by
  by_cases h1 : a = b ∧ c = d
  · rcases h1 with ⟨rfl, rfl⟩; simp
  · by_cases h2 : a = c ∧ b = d
    · rcases h2 with ⟨rfl, rfl⟩
      have hab : a ≠ b := fun h => h1 ⟨h, h⟩
      simp [hab]
    · by_cases h3 : a = d ∧ b = c
      · rcases h3 with ⟨rfl, rfl⟩
        have hab : a ≠ b := fun h => h1 ⟨h, h.symm⟩
        simp [hab, Ne.symm hab]
      · have h2' : ¬ (a = c ∧ b = d ∧ a ≠ b) := fun h => h2 ⟨h.1, h.2.1⟩
        have h3' : ¬ (a = d ∧ b = c ∧ a ≠ b) := fun h => h3 ⟨h.1, h.2.1⟩
        simp [h1, h2, h3, h2', h3']

/-- **AMS (1999) Theorem 2 (Exact Variance Identity):**
`Var[Y] = 2 * ∑_{a ≠ b} freq(a)² * freq(b)²`. -/
theorem ams_f2_variance_eq {Ω : Type*} [Fintype Ω] [Nonempty Ω] {U : ℕ}
    {h : Ω → Fin U → ℝ} (hh : IsFourWiseIndepSign h) (stream : List (Fin U)) :
    amsVariance h stream =
      2 * ∑ a : Fin U, ∑ b : Fin U,
        if a ≠ b then (freq stream a : ℝ) ^ 2 * (freq stream b : ℝ) ^ 2 else 0 := by
  have hcard_ne : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let f : Fin U → ℝ := fun a => (freq stream a : ℝ)
  have hunb : ∑ ω : Ω, amsEstimator (h ω) stream = F2 stream * (Fintype.card Ω : ℝ) := by
    have h0 := ams_f2_unbiased hh stream
    unfold amsExpectation at h0
    exact (div_eq_iff hcard_ne).mp h0
  have hfourth : ∀ ω : Ω, (amsEstimator (h ω) stream) ^ 2 =
      ∑ a : Fin U, ∑ b : Fin U, ∑ c : Fin U, ∑ d : Fin U,
        (f a * f b * f c * f d) * (h ω a * h ω b * h ω c * h ω d) := by
    intro ω
    have hsq : amsEstimator (h ω) stream =
        ∑ a : Fin U, ∑ b : Fin U, (f a * f b) * (h ω a * h ω b) := by
      unfold amsEstimator
      rw [amsLinearSketch_eq_sum, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by dsimp only [f]; ring
    rw [hsq, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by ring
  have hsum4 :
      ∑ ω : Ω, (amsEstimator (h ω) stream) ^ 2 =
        (Fintype.card Ω : ℝ) *
          ((F2 stream) ^ 2 +
            2 * ∑ a : Fin U, ∑ b : Fin U, if a ≠ b then f a ^ 2 * f b ^ 2 else 0) := by
    simp_rw [hfourth]
    -- Push `∑ ω` past the 4 sums over `Fin U`
    rw [Finset.sum_comm]
    have hswap : ∀ a : Fin U,
        ∑ ω : Ω, ∑ b : Fin U, ∑ c : Fin U, ∑ d : Fin U,
          (f a * f b * f c * f d) * (h ω a * h ω b * h ω c * h ω d) =
        ∑ b : Fin U, ∑ c : Fin U, ∑ d : Fin U,
          (f a * f b * f c * f d) * (∑ ω : Ω, h ω a * h ω b * h ω c * h ω d) := by
      intro a
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
    simp_rw [hswap]
    have hq : ∀ a b c d : Fin U,
        (f a * f b * f c * f d) * (∑ ω : Ω, h ω a * h ω b * h ω c * h ω d) =
          (Fintype.card Ω : ℝ) *
            ((if a = b ∧ c = d then f a * f b * f c * f d else 0) +
             (if a = c ∧ b = d ∧ a ≠ b then f a * f b * f c * f d else 0) +
             (if a = d ∧ b = c ∧ a ≠ b then f a * f b * f c * f d else 0)) := by
      intro a b c d
      rw [hh.quad_sum a b c d]
      have hfactor : (if (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) then
          (Fintype.card Ω : ℝ) else 0) =
        (Fintype.card Ω : ℝ) *
          (if (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) then (1 : ℝ) else 0) := by
        split_ifs <;> ring
      rw [hfactor, quad_indicator_split a b c d]
      split_ifs <;> ring
    simp_rw [hq, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_add_distrib]
    have hS1 :
        ∑ a : Fin U, ∑ b : Fin U, ∑ c : Fin U, ∑ d : Fin U,
          (if a = b ∧ c = d then f a * f b * f c * f d else 0) = (F2 stream) ^ 2 := by
      have hinner : ∀ a b c : Fin U,
          ∑ d : Fin U, (if a = b ∧ c = d then f a * f b * f c * f d else 0) =
            if a = b then f a * f b * f c ^ 2 else 0 := by
        intro a b c
        by_cases hab : a = b
        · simp [hab, sq, mul_assoc]
        · simp [hab]
      simp_rw [hinner]
      have hinner2 : ∀ a b : Fin U,
          ∑ c : Fin U, (if a = b then f a * f b * f c ^ 2 else 0) =
            if a = b then f a ^ 2 * F2 stream else 0 := by
        intro a b
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte, ← Finset.mul_sum, F2, f, sq]
        · simp [hab]
      simp_rw [hinner2]
      have hinner3 : ∀ a : Fin U,
          ∑ b : Fin U, (if a = b then f a ^ 2 * F2 stream else 0) = f a ^ 2 * F2 stream := by
        intro a; rw [Finset.sum_ite_eq]; simp
      simp_rw [hinner3, ← Finset.sum_mul, F2, f, sq]
    have hS2 :
        ∑ a : Fin U, ∑ b : Fin U, ∑ c : Fin U, ∑ d : Fin U,
          (if a = c ∧ b = d ∧ a ≠ b then f a * f b * f c * f d else 0) =
        ∑ a : Fin U, ∑ b : Fin U, if a ≠ b then f a ^ 2 * f b ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : a = b
      · subst hab; simp
      · simp only [ne_eq, hab, not_false_eq_true, and_true, ↓reduceIte]
        have hinner : ∀ c : Fin U,
            ∑ d : Fin U, (if a = c ∧ b = d then f a * f b * f c * f d else 0) =
              if a = c then f a ^ 2 * f b ^ 2 else 0 := by
          intro c
          by_cases hac : a = c
          · subst hac
            simp only [true_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            ring
          · simp [hac]
        simp only [hinner, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hS3 :
        ∑ a : Fin U, ∑ b : Fin U, ∑ c : Fin U, ∑ d : Fin U,
          (if a = d ∧ b = c ∧ a ≠ b then f a * f b * f c * f d else 0) =
        ∑ a : Fin U, ∑ b : Fin U, if a ≠ b then f a ^ 2 * f b ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : a = b
      · subst hab; simp
      · simp only [ne_eq, hab, not_false_eq_true, and_true, ↓reduceIte]
        have hinner : ∀ c : Fin U,
            ∑ d : Fin U, (if a = d ∧ b = c then f a * f b * f c * f d else 0) =
              if b = c then f a ^ 2 * f b ^ 2 else 0 := by
          intro c
          by_cases hbc : b = c
          · subst hbc
            simp only [and_true, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            ring
          · simp [hbc]
        simp only [hinner, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hS1, hS2, hS3]
    ring
  unfold amsVariance
  have hexpand :
      ∑ ω : Ω, (amsEstimator (h ω) stream - F2 stream) ^ 2 =
        (∑ ω : Ω, (amsEstimator (h ω) stream) ^ 2) -
          2 * F2 stream * (∑ ω : Ω, amsEstimator (h ω) stream) +
          (Fintype.card Ω : ℝ) * (F2 stream) ^ 2 := by
    have hpt : ∀ ω : Ω, (amsEstimator (h ω) stream - F2 stream) ^ 2 =
        (amsEstimator (h ω) stream) ^ 2 - 2 * F2 stream * amsEstimator (h ω) stream +
          (F2 stream) ^ 2 := fun ω => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hexpand, hsum4, hunb]
  field_simp [hcard_ne]
  ring

/-- **AMS (1999) Theorem 2 (Variance Upper Bound):**
`Var[Y] ≤ 2 * (F₂(stream))²`. -/
theorem ams_f2_variance_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] {U : ℕ}
    {h : Ω → Fin U → ℝ} (hh : IsFourWiseIndepSign h) (stream : List (Fin U)) :
    amsVariance h stream ≤ 2 * (F2 stream) ^ 2 := by
  rw [ams_f2_variance_eq hh stream]
  have hle :
      (∑ a : Fin U, ∑ b : Fin U,
        if a ≠ b then (freq stream a : ℝ) ^ 2 * (freq stream b : ℝ) ^ 2 else 0) ≤
      (F2 stream) ^ 2 := by
    calc (∑ a : Fin U, ∑ b : Fin U,
          if a ≠ b then (freq stream a : ℝ) ^ 2 * (freq stream b : ℝ) ^ 2 else 0)
        ≤ ∑ a : Fin U, ∑ b : Fin U,
          (freq stream a : ℝ) ^ 2 * (freq stream b : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            split_ifs
            · exact le_rfl
            · positivity
      _ = (F2 stream) ^ 2 := by
            unfold F2
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  linarith

/-- Averaged AMS estimator over `t` independent hash seeds `ωs : Fin t → Ω`. -/
noncomputable def amsAvgEstimator {Ω : Type*} {U t : ℕ}
    (h : Ω → Fin U → ℝ) (stream : List (Fin U)) (ωs : Fin t → Ω) : ℝ :=
  (∑ j : Fin t, amsEstimator (h (ωs j)) stream) / (t : ℝ)

/-- Exact variance of the `t`-copy averaged AMS estimator: `Var(avg) = Var(single) / t`. -/
theorem ams_f2_averaged_variance_eq {Ω : Type*} [Fintype Ω] [Nonempty Ω] {U t : ℕ}
    (ht : 1 ≤ t) {h : Ω → Fin U → ℝ} (hh : IsFourWiseIndepSign h) (stream : List (Fin U)) :
    (∑ ωs : Fin t → Ω, (amsAvgEstimator h stream ωs - F2 stream) ^ 2) /
      (Fintype.card (Fin t → Ω) : ℝ) = amsVariance h stream / (t : ℝ) := by
  classical
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_ne : (t : ℝ) ≠ 0 := ne_of_gt ht_pos
  have hcard_ne : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let Δ : Ω → ℝ := fun ω => amsEstimator (h ω) stream - F2 stream
  have hΔ_zero : ∑ ω : Ω, Δ ω = 0 := by
    have hunb := ams_f2_unbiased hh stream
    unfold amsExpectation at hunb
    have hsum : ∑ ω : Ω, amsEstimator (h ω) stream = F2 stream * (Fintype.card Ω : ℝ) :=
      (div_eq_iff hcard_ne).mp hunb
    simp only [Δ, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hdiff : ∀ ωs : Fin t → Ω,
      amsAvgEstimator h stream ωs - F2 stream = (∑ j : Fin t, Δ (ωs j)) / (t : ℝ) := by
    intro ωs
    unfold amsAvgEstimator
    have hsub : ∑ j : Fin t, Δ (ωs j) =
        (∑ j : Fin t, amsEstimator (h (ωs j)) stream) - (t : ℝ) * F2 stream := by
      simp [Δ, Finset.sum_sub_distrib]
    rw [hsub]
    field_simp [ht_ne]
  have hcross : ∀ j k : Fin t, j ≠ k →
      ∑ ωs : Fin t → Ω, Δ (ωs j) * Δ (ωs k) = 0 := by
    intro j k hjk
    let e := Equiv.piSplitAt j (fun _ : Fin t => Ω)
    have hre : ∑ ωs : Fin t → Ω, Δ (ωs j) * Δ (ωs k) =
        ∑ p : Ω × ({i : Fin t // i ≠ j} → Ω),
          Δ p.1 * Δ (p.2 ⟨k, Ne.symm hjk⟩) := by
      refine Fintype.sum_equiv e _ _ fun ωs => ?_
      simp [e, Equiv.piSplitAt]
    rw [hre, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hΔ_zero, zero_mul]
  have hdiag : ∀ j : Fin t,
      ∑ ωs : Fin t → Ω, Δ (ωs j) * Δ (ωs j) =
        (∑ ω : Ω, Δ ω ^ 2) * (Fintype.card Ω : ℝ) ^ (t - 1) := by
    intro j
    let e := Equiv.piSplitAt j (fun _ : Fin t => Ω)
    have hre : ∑ ωs : Fin t → Ω, Δ (ωs j) * Δ (ωs j) =
        ∑ p : Ω × ({i : Fin t // i ≠ j} → Ω), Δ p.1 ^ 2 := by
      refine Fintype.sum_equiv e _ _ fun ωs => ?_
      simp [e, Equiv.piSplitAt, sq]
    rw [hre, Fintype.sum_prod_type]
    have hcard_rest : Fintype.card ({i : Fin t // i ≠ j} → Ω) = Fintype.card Ω ^ (t - 1) := by
      rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_rest, Nat.cast_pow,
      ← Finset.mul_sum, mul_comm]
  have hsum_sq :
      ∑ ωs : Fin t → Ω, (∑ j : Fin t, Δ (ωs j)) ^ 2 =
        (t : ℝ) * (∑ ω : Ω, Δ ω ^ 2) * (Fintype.card Ω : ℝ) ^ (t - 1) := by
    have hexp : ∀ ωs : Fin t → Ω,
        (∑ j : Fin t, Δ (ωs j)) ^ 2 =
          ∑ j : Fin t, ∑ k : Fin t, Δ (ωs j) * Δ (ωs k) := by
      intro ωs
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin t,
        ∑ ωs : Fin t → Ω, ∑ k : Fin t, Δ (ωs j) * Δ (ωs k) =
          (∑ ω : Ω, Δ ω ^ 2) * (Fintype.card Ω : ℝ) ^ (t - 1) := by
      intro j
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single j]
      · exact hdiag j
      · intro k _ hkj; exact hcross j k (Ne.symm hkj)
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simp_rw [hinner]
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  have hcard_pi : (Fintype.card (Fin t → Ω) : ℝ) =
      (Fintype.card Ω : ℝ) * (Fintype.card Ω : ℝ) ^ (t - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← pow_succ']
    congr 1
    omega
  have hsum_div :
      ∑ ωs : Fin t → Ω, ((∑ j : Fin t, Δ (ωs j)) / (t : ℝ)) ^ 2 =
        (∑ ωs : Fin t → Ω, (∑ j : Fin t, Δ (ωs j)) ^ 2) / (t : ℝ) ^ 2 := by
    simp_rw [div_pow, div_eq_mul_inv, ← Finset.sum_mul]
  simp_rw [hdiff]
  rw [hsum_div, hsum_sq, hcard_pi]
  unfold amsVariance
  have hpow_ne : (Fintype.card Ω : ℝ) ^ (t - 1) ≠ 0 := pow_ne_zero _ hcard_ne
  dsimp only [Δ]
  field_simp [ht_ne, hcard_ne, hpow_ne]

/-- **AMS (1999) Theorem 3 — Chebyshev Multiplicative `(1 ± ε)` Concentration:**
Averaging `t ≥ 2 / (ε² * δ)` independent copies of the AMS Tug-of-War sketch estimates `F₂(stream)`
within multiplicative factor `(1 ± ε)` with probability at least `1 - δ`. -/
theorem ams_f2_averaged_chebyshev {Ω : Type*} [Fintype Ω] [Nonempty Ω] {U t : ℕ}
    (ht : 1 ≤ t) {h : Ω → Fin U → ℝ} (hh : IsFourWiseIndepSign h) (stream : List (Fin U))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (ht_ge : 2 / (ε ^ 2 * δ) ≤ (t : ℝ)) :
    1 - δ ≤
      ((Finset.univ.filter fun ωs : Fin t → Ω =>
        |amsAvgEstimator h stream ωs - F2 stream| ≤ ε * F2 stream).card : ℝ) /
      (Fintype.card (Fin t → Ω) : ℝ) := by
  classical
  have hN_pos : (0 : ℝ) < (Fintype.card (Fin t → Ω) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hN_ne : (Fintype.card (Fin t → Ω) : ℝ) ≠ 0 := ne_of_gt hN_pos
  let Good := Finset.univ.filter fun ωs : Fin t → Ω =>
    |amsAvgEstimator h stream ωs - F2 stream| ≤ ε * F2 stream
  let Bad := Finset.univ.filter fun ωs : Fin t → Ω =>
    ε * F2 stream < |amsAvgEstimator h stream ωs - F2 stream|
  have hpart : (Good.card : ℝ) + (Bad.card : ℝ) = (Fintype.card (Fin t → Ω) : ℝ) := by
    have hdisj : Disjoint Good Bad := by
      rw [Finset.disjoint_left]
      intro ωs hg hb
      simp only [Good, Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hg hb
      linarith
    have hunion : Good ∪ Bad = Finset.univ := by
      ext ωs
      simp only [Good, Bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact le_or_gt _ _
    exact_mod_cast (by rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ] :
      Good.card + Bad.card = Fintype.card (Fin t → Ω))
  suffices hbad : (Bad.card : ℝ) / (Fintype.card (Fin t → Ω) : ℝ) ≤ δ by
    have hgood_eq : (Good.card : ℝ) / (Fintype.card (Fin t → Ω) : ℝ) =
        1 - (Bad.card : ℝ) / (Fintype.card (Fin t → Ω) : ℝ) := by
      field_simp [hN_ne]
      linarith
    linarith
  by_cases hF0 : F2 stream = 0
  · have hnil : stream = [] := (F2_eq_zero_iff stream).mp hF0
    have hbad0 : Bad = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ωs hω
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, hF0, mul_zero] at hω
      rw [hnil] at hω
      simp [amsAvgEstimator, amsEstimator, amsLinearSketch] at hω
    rw [hbad0]
    simp [le_of_lt hδ]
  · have hF_pos : 0 < F2 stream := lt_of_le_of_ne (F2_nonneg stream) (Ne.symm hF0)
    have hmarkov : (Bad.card : ℝ) * (ε * F2 stream) ^ 2 ≤
        ∑ ωs : Fin t → Ω, (amsAvgEstimator h stream ωs - F2 stream) ^ 2 := by
      calc (Bad.card : ℝ) * (ε * F2 stream) ^ 2
          = ∑ _ωs ∈ Bad, (ε * F2 stream) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ ωs ∈ Bad, (amsAvgEstimator h stream ωs - F2 stream) ^ 2 := by
            refine Finset.sum_le_sum fun ωs hω => ?_
            simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hω
            have hle : ε * F2 stream ≤ |amsAvgEstimator h stream ωs - F2 stream| := le_of_lt hω
            have hnonneg : 0 ≤ ε * F2 stream := by positivity
            simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (amsAvgEstimator h stream ωs - F2 stream)]) hle
        _ ≤ ∑ ωs : Fin t → Ω, (amsAvgEstimator h stream ωs - F2 stream) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have hvar_eq := ams_f2_averaged_variance_eq ht hh stream
    have hvar_le :
        (∑ ωs : Fin t → Ω, (amsAvgEstimator h stream ωs - F2 stream) ^ 2) /
          (Fintype.card (Fin t → Ω) : ℝ) ≤ 2 * (F2 stream) ^ 2 / (t : ℝ) := by
      rw [hvar_eq]
      exact div_le_div_of_nonneg_right (ams_f2_variance_le hh stream) (by positivity)
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have hεF_pos : 0 < (ε * F2 stream) ^ 2 := by positivity
    have hdiv : ((Bad.card : ℝ) / (Fintype.card (Fin t → Ω) : ℝ)) * (ε * F2 stream) ^ 2 ≤
        2 * (F2 stream) ^ 2 / (t : ℝ) := by
      calc ((Bad.card : ℝ) / (Fintype.card (Fin t → Ω) : ℝ)) * (ε * F2 stream) ^ 2
          = ((Bad.card : ℝ) * (ε * F2 stream) ^ 2) / (Fintype.card (Fin t → Ω) : ℝ) := by ring
        _ ≤ (∑ ωs : Fin t → Ω, (amsAvgEstimator h stream ωs - F2 stream) ^ 2) /
              (Fintype.card (Fin t → Ω) : ℝ) := div_le_div_of_nonneg_right hmarkov (le_of_lt hN_pos)
        _ ≤ 2 * (F2 stream) ^ 2 / (t : ℝ) := hvar_le
    have h2le : 2 ≤ (t : ℝ) * (ε ^ 2 * δ) := by
      have hdenom : 0 < ε ^ 2 * δ := by positivity
      have := (div_le_iff₀ hdenom).mp ht_ge
      linarith
    have hbound : 2 * (F2 stream) ^ 2 / (t : ℝ) ≤ δ * (ε * F2 stream) ^ 2 := by
      rw [div_le_iff₀ ht_pos]
      have : 2 * (F2 stream) ^ 2 ≤ ((t : ℝ) * (ε ^ 2 * δ)) * (F2 stream) ^ 2 :=
        mul_le_mul_of_nonneg_right h2le (sq_nonneg _)
      linarith
    exact le_of_mul_le_mul_right (hdiv.trans hbound) hεF_pos

/-! ### Explicit `O(log m)`-Bit Streaming Realization of AMS (Exponential `F₂` vs `F_∞` Separation) -/

/-- Exact 1-pass `StreamingAlgo` executing one AMS Tug-of-War copy in `Nat.clog 2 (2 * m + 1)`
bits of working memory for all streams of length `≤ m` (encoding `acc ∈ [-m, m]` as
`acc + m ∈ [0, 2 * m]`). -/
def amsSingleStreamingAlgo {U : ℕ} (hSign : Fin U → Bool) (m : ℕ) :
    StreamingAlgo (Fin U) (Nat.clog 2 (2 * m + 1)) ℝ where
  init := ⟨m, lt_of_lt_of_le (by omega) (Nat.le_pow_clog (by decide) (2 * m + 1))⟩
  step q a :=
    if hSign a then
      ⟨q.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) q.isLt⟩
    else
      if hlt : q.val + 1 < 2 ^ Nat.clog 2 (2 * m + 1) then ⟨q.val + 1, hlt⟩ else q
  out q := ((q.val : ℝ) - (m : ℝ)) ^ 2

private theorem amsSingleStreamingAlgo_inv {U : ℕ} (hSign : Fin U → Bool) (m : ℕ) :
    ∀ (stream : List (Fin U)) (q : Fin (2 ^ Nat.clog 2 (2 * m + 1))),
      stream.length ≤ q.val →
      q.val + stream.length ≤ 2 * m →
      (((amsSingleStreamingAlgo hSign m).runPass q stream).val : ℝ) =
        (q.val : ℝ) + amsLinearSketch (fun a => if hSign a then -1 else 1) stream
  | [], q, _, _ => by simp [amsLinearSketch]
  | a :: rest, q, hlow, hhigh => by
    have hpow : 2 * m + 1 ≤ 2 ^ Nat.clog 2 (2 * m + 1) :=
      Nat.le_pow_clog (by decide) (2 * m + 1)
    simp only [List.length_cons] at hlow hhigh
    simp only [StreamingAlgo.runPass_cons]
    have hlin :
        amsLinearSketch (fun b => if hSign b then -1 else 1) (a :: rest) =
          (if hSign a then (-1 : ℝ) else 1) +
            amsLinearSketch (fun b => if hSign b then -1 else 1) rest := by
      unfold amsLinearSketch
      simp only [List.foldl_cons, zero_add]
      rw [amsLinearSketch_foldl_shift]
    rw [hlin]
    cases hs : hSign a
    · have hlt : q.val + 1 < 2 ^ Nat.clog 2 (2 * m + 1) := by omega
      have hstep : (amsSingleStreamingAlgo hSign m).step q a = ⟨q.val + 1, hlt⟩ := by
        simp [amsSingleStreamingAlgo, hs, hlt]
      rw [hstep]
      have ih := amsSingleStreamingAlgo_inv hSign m rest ⟨q.val + 1, hlt⟩
        (by dsimp; omega) (by dsimp; omega)
      rw [ih]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      ring
    · have hstep : (amsSingleStreamingAlgo hSign m).step q a =
          ⟨q.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) q.isLt⟩ := by
        simp [amsSingleStreamingAlgo, hs]
      rw [hstep]
      have ih := amsSingleStreamingAlgo_inv hSign m rest
        ⟨q.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) q.isLt⟩ (by dsimp; omega) (by dsimp; omega)
      rw [ih]
      have hcast : ((q.val - 1 : ℕ) : ℝ) = (q.val : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      simp only [↓reduceIte, hcast]
      ring

/-- **Exact `O(log m)`-Bit AMS Streaming Soundness:**
On every stream of length `≤ m`, the `Nat.clog 2 (2 * m + 1)`-bit streaming algorithm
`amsSingleStreamingAlgo` computes the exact AMS `F₂` estimator with zero overflow. -/
theorem amsSingleStreamingAlgo_exact {U : ℕ} (hSign : Fin U → Bool) (m : ℕ)
    (stream : List (Fin U)) (hlen : stream.length ≤ m) :
    (amsSingleStreamingAlgo hSign m).runPasses 1 stream =
      amsEstimator (fun a => if hSign a then -1 else 1) stream := by
  rw [StreamingAlgo.runPasses_one]
  change ((((amsSingleStreamingAlgo hSign m).runPass
    (amsSingleStreamingAlgo hSign m).init stream).val : ℝ) - (m : ℝ)) ^ 2 = _
  have hinv := amsSingleStreamingAlgo_inv hSign m stream (amsSingleStreamingAlgo hSign m).init
    (by simpa [amsSingleStreamingAlgo] using hlen)
    (by simp only [amsSingleStreamingAlgo]; omega)
  rw [hinv]
  simp [amsSingleStreamingAlgo, amsEstimator]

/-- **End-to-End Explicit `O(log m)`-Bit 1-Pass AMS `F₂` Streaming Theorem:**
Combining the explicit `GaloisField 2 k` 4-wise independent hash family `fourWiseHash` with `t`
copies of the `Nat.clog 2 (2 * m + 1)`-bit streaming algorithm `amsSingleStreamingAlgo` yields an
unconditional `(1 ± ε)` multiplicative `F₂` estimator with probability `≥ 1 - δ` for every stream
of length `≤ m` over universe `Fin U` (`U ≤ 2 ^ k`, `1 ≤ k`, `t ≥ 2 / (ε² * δ)`). -/
theorem ams_explicit_streaming_chebyshev {k U m t : ℕ} (hk : 1 ≤ k) (hU : U ≤ 2 ^ k)
    (ht : 1 ≤ t) (stream : List (Fin U)) (hlen : stream.length ≤ m)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (ht_ge : 2 / (ε ^ 2 * δ) ≤ (t : ℝ)) :
    let alg : RandStreamingAlgo (FourWiseSeed k) (Fin U) (Nat.clog 2 (2 * m + 1)) ℝ :=
      fun c => amsSingleStreamingAlgo (fourWiseHashBool k U hk hU c) m
    1 - δ ≤
      ((Finset.univ.filter fun cs : Fin t → FourWiseSeed k =>
        |(∑ j : Fin t, (alg (cs j)).runPasses 1 stream) / (t : ℝ) - F2 stream| ≤
          ε * F2 stream).card : ℝ) /
      (Fintype.card (Fin t → FourWiseSeed k) : ℝ) := by
  intro alg
  have hrun : ∀ c : FourWiseSeed k,
      (alg c).runPasses 1 stream = amsEstimator (fourWiseHash k U hk hU c) stream := by
    intro c
    dsimp only [alg]
    rw [amsSingleStreamingAlgo_exact _ m stream hlen]
    congr 1
    funext a
    exact (fourWiseHash_eq_of_bool k U hk hU c a).symm
  have hbase := ams_f2_averaged_chebyshev ht (fourWiseHash_isFourWiseIndepSign k U hk hU)
    stream hε hδ ht_ge
  have hset :
      (Finset.univ.filter fun cs : Fin t → FourWiseSeed k =>
        |amsAvgEstimator (fourWiseHash k U hk hU) stream cs - F2 stream| ≤ ε * F2 stream) =
      (Finset.univ.filter fun cs : Fin t → FourWiseSeed k =>
        |(∑ j : Fin t, (alg (cs j)).runPasses 1 stream) / (t : ℝ) - F2 stream| ≤
          ε * F2 stream) := by
    ext cs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [amsAvgEstimator, hrun]
  rwa [hset] at hbase

/-! ## Part 4 — Concrete Bitcoin `secp256k1` Public-Key & Split-Key Streaming Space Floors -/

/-- The `i`-th nonzero `secp256k1` public key `(i + 1) • gen`. -/
def secpKeyPoint (i : ℕ) : Secp256k1.Subgroup := (i + 1) • Secp256k1.gen

/-- Its 257-bit SEC1 compressed public key bitstring. -/
noncomputable def secpCompressedKey (i : ℕ) : Cube 257 :=
  encodeCompressedSecpPoint (secpKeyPoint i)

theorem secpKeyPoint_ne_zero {i : ℕ} (hi : i + 1 < Secp256k1.n) :
    secpKeyPoint i ≠ 0 := by
  intro h0
  have hd := congrArg secpDlog h0
  rw [secpKeyPoint, secpDlog_nsmul_gen hi, secpDlog_zero] at hd
  omega

theorem secpCompressedKey_eq_encodeCompressedSecp {i : ℕ} (hi : i + 1 < Secp256k1.n) :
    secpCompressedKey i = encodeCompressedSecp (i + 1) := by
  unfold secpCompressedKey
  rw [encodeCompressedSecpPoint, ite_eq_right (secpKeyPoint_ne_zero hi), secpKeyPoint,
    secpDlog_nsmul_gen hi]

private theorem two_pow_241_lt_secpN : 2 ^ 241 < Secp256k1.n := by decide

theorem secpCompressedKey_injective {m : ℕ} (hm : m ≤ 2 ^ 240) :
    Function.Injective (fun idx : Fin (2 * m) => secpCompressedKey idx.val) := by
  intro a b hab
  have ha : a.val + 1 < Secp256k1.n := by
    have hlt := a.isLt
    have h2 : 2 * m ≤ 2 ^ 241 := by omega
    have hn := two_pow_241_lt_secpN
    omega
  have hb : b.val + 1 < Secp256k1.n := by
    have hlt := b.isLt
    have h2 : 2 * m ≤ 2 ^ 241 := by omega
    have hn := two_pow_241_lt_secpN
    omega
  have hpt : secpKeyPoint a.val = secpKeyPoint b.val := encodeCompressedSecpPoint_injective hab
  have hd := congrArg secpDlog hpt
  rw [secpKeyPoint, secpKeyPoint, secpDlog_nsmul_gen ha, secpDlog_nsmul_gen hb] at hd
  exact Fin.ext (by omega)

/-- Exact-length `m + 1` stream of valid nonzero 257-bit compressed `secp256k1` public keys
encoding `(x, j)` from `INDEX_m`: contains a duplicate public key iff `x j = true`. -/
noncomputable def secpDuplicateStream (m : ℕ) (x : Fin m → Bool) (j : Fin m) : List (Cube 257) :=
  fixedLenPrefix m (fun idx : Fin (2 * m) => secpCompressedKey idx.val) x ++
    [secpCompressedKey j.val]

theorem secpDuplicateStream_length (m : ℕ) (x : Fin m → Bool) (j : Fin m) :
    (secpDuplicateStream m x j).length = m + 1 := by
  simp [secpDuplicateStream, fixedLenPrefix_length]

theorem secpDuplicateStream_valid_keys {m : ℕ} (hm : m ≤ 2 ^ 240) (x : Fin m → Bool) (j : Fin m) :
    ∀ k ∈ secpDuplicateStream m x j,
      ∃ scalar : ℕ, 1 ≤ scalar ∧ scalar < Secp256k1.n ∧ k = encodeCompressedSecp scalar := by
  intro k hk
  have hn := two_pow_241_lt_secpN
  simp only [secpDuplicateStream, List.mem_append, List.mem_singleton, fixedLenPrefix,
    List.mem_map] at hk
  rcases hk with ⟨i, _, rfl⟩ | rfl
  · split_ifs
    · refine ⟨i.val + 1, by omega, by omega, ?_⟩
      exact secpCompressedKey_eq_encodeCompressedSecp (by omega)
    · refine ⟨m + i.val + 1, by omega, by omega, ?_⟩
      exact secpCompressedKey_eq_encodeCompressedSecp (by omega)
  · refine ⟨j.val + 1, by omega, by omega, ?_⟩
    exact secpCompressedKey_eq_encodeCompressedSecp (by omega)

/-- **Deterministic Bitcoin `secp256k1` Public-Key Duplicate-Stream Space Floor:**
Any deterministic 1-pass `S`-bit streaming algorithm detecting duplicate keys (`F_∞ ≥ 2` / UTXO
address reuse) on length-`(m + 1)` streams of valid nonzero compressed `secp256k1` public keys
(`m ≤ 2^240`) requires `m ≤ S` bits of working memory. -/
theorem secp256k1_stream_duplicate_exact_space_ge {m S : ℕ} (hm : m ≤ 2 ^ 240)
    (A : StreamingAlgo (Cube 257) S Bool)
    (hA : ∀ s : List (Cube 257), s.length = m + 1 →
      (∀ k ∈ s, ∃ scalar : ℕ, 1 ≤ scalar ∧ scalar < Secp256k1.n ∧
        k = encodeCompressedSecp scalar) →
      A.runPasses 1 s = hasDuplicate s) :
    m ≤ S := by
  apply index_1Pass_exact_space_ge A
    (fixedLenPrefix m (fun idx : Fin (2 * m) => secpCompressedKey idx.val))
    (fun j => [secpCompressedKey j.val])
  intro x j
  have hrun := hA (secpDuplicateStream m x j)
    (secpDuplicateStream_length m x j) (secpDuplicateStream_valid_keys hm x j)
  have hdup := fixedLenQuery_hasDuplicate m (fun idx : Fin (2 * m) => secpCompressedKey idx.val)
    (secpCompressedKey_injective hm) x j
  simpa [secpDuplicateStream, indexFn] using hrun.trans hdup

/-- **Randomized Bitcoin `secp256k1` Public-Key Duplicate-Stream Space Floor:**
Even for randomized 1-pass `S`-bit streaming algorithms (`alg : Ω → StreamingAlgo (Cube 257) S Bool`)
with error rate `≤ 1/16` on length-`(m + 1)` streams of valid nonzero compressed `secp256k1`
public keys (`m ≤ 2^240`), working memory must satisfy `3 * m ≤ 8 * (S + 1)` and `m / 4 ≤ S`. -/
theorem secp256k1_stream_duplicate_rand_space_ge {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {m S : ℕ} (hm : m ≤ 2 ^ 240)
    (alg : RandStreamingAlgo Ω (Cube 257) S Bool)
    (hErr : 16 * ∑ ω : Ω,
      (Finset.univ.filter fun u : (Fin m → Bool) × Fin m =>
        (alg ω).runPasses 1 (secpDuplicateStream m u.1 u.2) ≠
          hasDuplicate (secpDuplicateStream m u.1 u.2)).card ≤
      Fintype.card Ω * (2 ^ m * m)) :
    3 * m ≤ 8 * (S + 1) ∧ m / 4 ≤ S := by
  let P : Ω → OneWayProtocol (Fin m → Bool) (Fin m) Bool S := fun ω =>
    streaming_1Pass_to_oneWay (alg ω)
      (fixedLenPrefix m (fun idx : Fin (2 * m) => secpCompressedKey idx.val))
      (fun j => [secpCompressedKey j.val])
  have hlin : 3 * m ≤ 8 * (S + 1) := by
    apply index_oneWay_rand_linear_16 P
    have heq : ∀ ω : Ω,
        indexErrorCount (P ω) =
          (Finset.univ.filter fun u : (Fin m → Bool) × Fin m =>
            (alg ω).runPasses 1 (secpDuplicateStream m u.1 u.2) ≠
              hasDuplicate (secpDuplicateStream m u.1 u.2)).card := by
      intro ω
      unfold indexErrorCount
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, streaming_1Pass_to_oneWay_eval]
      have hdup := fixedLenQuery_hasDuplicate m (fun idx : Fin (2 * m) => secpCompressedKey idx.val)
        (secpCompressedKey_injective hm) u.1 u.2
      change ((alg ω).runPasses 1 (secpDuplicateStream m u.1 u.2) ≠ u.1 u.2) ↔ _
      rw [← hdup]
      rfl
    simpa [heq] using hErr
  exact ⟨hlin, by omega⟩

/-! ### Multi-Pass (`p`-Pass) `secp256k1` Split-Key Equality, Sum-LSB & Inner-Product Floors -/

private theorem two_pow_255_lt_secpN : 2 ^ 255 < Secp256k1.n := by decide

/-- **Multi-Pass `secp256k1` Public-Key Equality Streaming Space Floor (`256 ≤ (2p - 1) S`):**
For ANY `p ≥ 1`, ANY stream encoding `(streamA, streamB)` over ANY alphabet `Γ` (such as raw curve
points, 257-bit compressed keys, or bit-by-bit serial streams), every deterministic `p`-pass `S`-bit
streaming algorithm deciding `secp256k1` public-key equality satisfies `256 ≤ (2 * p - 1) * S`. -/
theorem secp256k1_split_key_eq_pPass_streaming_ge {Γ : Type*} {p S : ℕ} (hp : 1 ≤ p)
    (A : StreamingAlgo Γ S Bool)
    (streamA streamB : Secp256k1.Subgroup → List Γ)
    (hA : ∀ x y : Secp256k1.Subgroup,
      A.runPasses p (streamA x ++ streamB y) = decide (x = y)) :
    Secp256k1.n ≤ 2 ^ ((2 * p - 1) * S) ∧ 256 ≤ (2 * p - 1) * S := by
  obtain ⟨P, hdepth, heval⟩ := streaming_pPass_to_commProtocol hp A streamA streamB
  have hf := bobOutput_fooling_family_lower_bound P
    (fun q y => A.out (A.runPass q (streamB y))) (fun x y => decide (x = y))
    (fun x y => (heval x y).trans (hA x y)) id id true
    (fun _ => by simp) (fun i j hij => Or.inl (by simpa using hij))
  rw [Secp256k1.card_subgroup] at hf
  have hpow : Secp256k1.n ≤ 2 ^ ((2 * p - 1) * S) :=
    hf.2.trans (Nat.pow_le_pow_right (by decide) hdepth)
  exact ⟨hpow, Nat.succ_le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (two_pow_255_lt_secpN.trans_le hpow))⟩

private def keyOfNat (a : ℕ) : Secp256k1.Subgroup := (a : ZMod Secp256k1.n) • Secp256k1.gen

private theorem secpDlog_keyOfNat_add (a b : ℕ) :
    secpDlog (keyOfNat a + keyOfNat b) = (a + b) % Secp256k1.n := by
  unfold keyOfNat secpDlog
  rw [← add_smul, ← Nat.cast_add]
  change (Secp256k1.scalarEquiv.symm (Secp256k1.scalarEquiv
    ((a + b : ℕ) : ZMod Secp256k1.n))).val = _
  rw [Equiv.symm_apply_apply, ZMod.val_natCast]

/-- **Multi-Pass `secp256k1` Split-Key Point-Sum LSB Streaming Space Floor (`256 ≤ (2p - 1) S`):**
For ANY `p ≥ 1` and ANY split stream encoding `(streamA, streamB)`, every deterministic `p`-pass
`S`-bit streaming algorithm deciding `lsb(secpDlog (x + y))` satisfies `256 ≤ (2 * p - 1) * S`. -/
theorem secp256k1_split_key_sum_lsb_pPass_streaming_ge {Γ : Type*} {p S : ℕ} (hp : 1 ≤ p)
    (A : StreamingAlgo Γ S Bool)
    (streamA streamB : Secp256k1.Subgroup → List Γ)
    (hA : ∀ x y : Secp256k1.Subgroup,
      A.runPasses p (streamA x ++ streamB y) = decide (secpDlog (x + y) % 2 = 1)) :
    Secp256k1.n ≤ 2 ^ ((2 * p - 1) * S) ∧ 256 ≤ (2 * p - 1) * S := by
  obtain ⟨P, hdepth, heval⟩ := streaming_pPass_to_commProtocol hp A streamA streamB
  let N := Secp256k1.n
  have hodd : N % 2 = 1 := by decide
  let a (i : Fin N) := keyOfNat i.val
  let b (i : Fin N) := keyOfNat (N - 1 - i.val)
  have diag (i : Fin N) : decide (secpDlog (a i + b i) % 2 = 1) = false := by
    have hi : i.val < N := i.isLt
    have he : i.val + (N - 1 - i.val) = N - 1 := by omega
    simp only [a, b, secpDlog_keyOfNat_add, he]
    change decide (((N - 1) % N) % 2 = 1) = false
    rw [Nat.mod_eq_of_lt (show N - 1 < N by omega)]
    exact decide_eq_false (by omega)
  have cross (i j : Fin N) (hij : i.val < j.val) :
      decide (secpDlog (a i + b j) % 2 = 1) ≠ false ∨
      decide (secpDlog (a j + b i) % 2 = 1) ≠ false := by
    have hi : i.val < N := i.isLt
    have hj : j.val < N := j.isLt
    let u := i.val + (N - 1 - j.val)
    let v := j.val + (N - 1 - i.val)
    have hu : u < N := by dsimp [u]; omega
    have hv : N ≤ v := by dsimp [v]; omega
    have hv' : v - N < N := by dsimp [v]; omega
    have hsum : u + (v - N) = N - 2 := by dsimp [u, v]; omega
    change decide (secpDlog (keyOfNat i.val + keyOfNat (N - 1 - j.val)) % 2 = 1) ≠ false ∨
      decide (secpDlog (keyOfNat j.val + keyOfNat (N - 1 - i.val)) % 2 = 1) ≠ false
    rw [secpDlog_keyOfNat_add, secpDlog_keyOfNat_add]
    change decide ((u % N) % 2 = 1) ≠ false ∨ decide ((v % N) % 2 = 1) ≠ false
    rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_sub_mod hv, Nat.mod_eq_of_lt hv']
    simp only [ne_eq, decide_eq_false_iff_not, not_not]
    omega
  have hf := bobOutput_fooling_family_lower_bound P
    (fun q y => A.out (A.runPass q (streamB y))) (fun x y => decide (secpDlog (x + y) % 2 = 1))
    (fun x y => (heval x y).trans (hA x y)) a b false diag (fun i j hij => by
      rcases lt_or_gt_of_ne (fun he => hij (Fin.ext he)) with h | h
      · exact cross i j h
      · exact (cross j i h).symm)
  rw [Fintype.card_fin] at hf
  have hpow : Secp256k1.n ≤ 2 ^ ((2 * p - 1) * S) :=
    hf.2.trans (Nat.pow_le_pow_right (by decide) hdepth)
  exact ⟨hpow, Nat.succ_le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (two_pow_255_lt_secpN.trans_le hpow))⟩

private theorem hadamard_rank_rat (n : ℕ) :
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
  have hcube : Fintype.card (Cube n) = 2 ^ n := by simp [Cube]
  rw [← hcube]
  exact Matrix.rank_of_det_ne_zero hdet

/-- **Multi-Pass `secp256k1` Split-Key Goldreich–Levin Inner-Product Streaming Space Floors:**
For ANY `p ≥ 1`, ANY stream alphabet `Γ`, ANY split stream encodings
`streamA : ShortKeys → List Γ` and `streamB : Cube 255 → List Γ`, and ANY `p`-pass `S`-bit
streaming algorithm `A`:
- Accuracy `≥ 1/2 + 2⁻⁶⁴` (correlation `≥ 2^447`) forces **`64 ≤ (2 * p - 1) * S`**,
- Accuracy `≥ 3/4` (correlation `≥ 2^509`) forces **`126 ≤ (2 * p - 1) * S`**,
- Exact computation forces **`255 ≤ (2 * p - 1) * S`**. -/
theorem secp256k1_split_key_inner_prod_pPass_streaming_ge {Γ : Type*} {p S : ℕ} (hp : 1 ≤ p)
    (A : StreamingAlgo Γ S Bool)
    (streamA : ShortKeys → List Γ) (streamB : Cube 255 → List Γ) :
    let evalA : ShortKeys → Cube 255 → Bool := fun P r => A.runPasses p (streamA P ++ streamB r)
    ((2 : ℤ) ^ 447 ≤ correlation evalA splitKeyInnerProd → 64 ≤ (2 * p - 1) * S) ∧
    ((2 : ℤ) ^ 509 ≤ correlation evalA splitKeyInnerProd → 126 ≤ (2 * p - 1) * S) ∧
    ((∀ P r, evalA P r = splitKeyInnerProd P r) → 255 ≤ (2 * p - 1) * S) := by
  intro evalA
  obtain ⟨P, hdepth, heval⟩ := streaming_pPass_to_commProtocol hp A streamA streamB
  let Q : CommProtocol (Cube 255) (Cube 255) (Fin (2 ^ S)) := P.comap shortKeyEquiv id
  let finish : Fin (2 ^ S) → Cube 255 → Bool := fun q r => A.out (A.runPass q (streamB r))
  have hQeval : ∀ x r : Cube 255, finish (Q.eval x r) r = evalA (shortKeyEquiv x) r := by
    intro x r
    simp [Q, finish, evalA, heval]
  have hQdepth : Q.depth ≤ (2 * p - 1) * S := by simpa [Q] using hdepth
  have hcorr : correlation (fun x r => finish (Q.eval x r) r) innerProdMod2 =
      correlation evalA splitKeyInnerProd := by
    unfold correlation
    calc
      _ = ∑ x : Cube 255, ∑ r : Cube 255,
          boolSign (evalA (shortKeyEquiv x) r) *
            boolSign (splitKeyInnerProd (shortKeyEquiv x) r) := by
        simp only [hQeval, splitKeyInnerProd_shortKeyEquiv]
      _ = _ := Equiv.sum_comp shortKeyEquiv
        (fun x => ∑ r, boolSign (evalA x r) * boolSign (splitKeyInnerProd x r))
  have hfromCorr : ∀ d : ℕ, (2 : ℤ) ^ (d + 383) ≤ correlation evalA splitKeyInnerProd →
      d ≤ (2 * p - 1) * S := by
    intro d hge
    have hle := (hcorr.symm ▸ hge).trans
      (bobOutput_innerProd_correlation_le (n := 255) (k := 383) (by decide) Q finish)
    rw [pow_add] at hle
    have hLeaves : 2 ^ d ≤ Q.leafCount := by
      exact_mod_cast le_of_mul_le_mul_right hle (by positivity : 0 < (2 : ℤ) ^ 383)
    have hd : d ≤ Q.depth :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        (hLeaves.trans Q.leafCount_le_two_pow_depth)
    exact hd.trans hQdepth
  refine ⟨fun h => hfromCorr 64 h, fun h => hfromCorr 126 h, fun hexact => ?_⟩
  have hrk := bobOutput_log_rank_lower_bound Q finish (fun b => (boolSign b : ℚ))
    (fun x r => (walshChar x r : ℚ)) (fun x r => by
      rw [hQeval, hexact, splitKeyInnerProd_shortKeyEquiv, walshChar_eq_boolSign])
  rw [hadamard_rank_rat] at hrk
  have hd : 255 ≤ Q.depth :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hrk.1.trans hrk.2)
  exact hd.trans hQdepth

/-- **Randomized Multi-Pass `secp256k1` Split-Key Inner-Product Streaming Space Floors:**
Averaging over any finite nonempty random seed space `Ω` extends the `64`-bit (`1/2 + 2⁻⁶⁴`) and
`126`-bit (`3/4`) multi-pass streaming floors to all randomized `p`-pass streaming algorithms. -/
theorem secp256k1_split_key_inner_prod_pPass_rand_streaming_ge
    {Ω Γ : Type*} [Fintype Ω] [Nonempty Ω] {p S : ℕ} (hp : 1 ≤ p)
    (alg : RandStreamingAlgo Ω Γ S Bool)
    (streamA : ShortKeys → List Γ) (streamB : Cube 255 → List Γ) :
    let corrOf : Ω → ℤ := fun ω =>
      correlation (fun P r => (alg ω).runPasses p (streamA P ++ streamB r)) splitKeyInnerProd
    ((Fintype.card Ω : ℤ) * (2 : ℤ) ^ 447 ≤ ∑ ω : Ω, corrOf ω → 64 ≤ (2 * p - 1) * S) ∧
    ((Fintype.card Ω : ℤ) * (2 : ℤ) ^ 509 ≤ ∑ ω : Ω, corrOf ω → 126 ≤ (2 * p - 1) * S) := by
  intro corrOf
  have hpos : (0 : ℤ) < (Fintype.card Ω : ℤ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨ωStar, hω⟩ := exists_max_int_seed corrOf
  have hbase := secp256k1_split_key_inner_prod_pPass_streaming_ge hp (alg ωStar) streamA streamB
  refine ⟨fun h => hbase.1 ?_, fun h => hbase.2.1 ?_⟩
  · exact le_of_mul_le_mul_left (h.trans hω) hpos
  · exact le_of_mul_le_mul_left (h.trans hω) hpos

end RhoFloor.StreamingSketchFloor
