module

public import RhoFloor.CircuitDefs
public import RhoFloor.Secp256k1

/-!
# The Barrier Desk: Razborov–Rudich Natural Proofs & Relativization

This module formalizes two of the three fundamental complexity-theoretic walls (documented in
`MAP.md` and `NOTES.md`) directly over our `Cslib` Boolean-circuit model `BoolCircuit`:

1. **Razborov–Rudich Natural Proofs Barrier (1997) (`razborov_rudich_natural_proofs_barrier`,
   `no_natural_proof_of_prf`):**
   A combinatorial property `P` of `m`-variable Boolean functions is **natural** against circuit
   size `s` if it is:
   * **Large:** at least a `pNum / pDen` fraction of all `2^(2^m)` Boolean functions satisfy `P`.
   * **Constructive:** a Boolean circuit `D : BoolCircuit (2^m) 1` of size `≤ t` decides `P`
     from a function's truth table.
   * **Useful:** no function computable by a size-`s` `BoolCircuit m 1` satisfies `P`.

   We prove unconditionally (0 `sorry`) that **any natural property separating size-`s` circuits
   immediately breaks every size-`s` Pseudorandom Function (PRF) family** with distinguishing
   advantage `≥ pNum / pDen` (accepting `≥ pNum / pDen` of truly random functions while rejecting
   `100%` of PRF instances!). Since Naor & Reingold (1997) build PRFs inside `TC⁰` assuming
   DDH/ECDLP hardness, **no natural proof can prove strong circuit lower bounds for `secp256k1`
   ECDLP** — any genuine proof crossing into the blank center must be **non-natural**.

2. **Baker–Gill–Solovay Relativization Witness on `secp256k1` (`relativized_secp256k1_one_query`):**
   Relative to a discrete-log oracle `O : Secp256k1.Subgroup → ZMod n`, an oracle algorithm solves
   `100%` of `secp256k1` ECDLP instances in **1 single query**, formally documenting why no purely
   black-box / relativizing argument can prove `AsymptoticExpECDLP`.
-/

@[expose] public section

namespace RhoFloor.NaturalProofs

open RhoFloor.CircuitDefs
open RhoFloor.Secp256k1

/-! ## 1. Truth tables and canonical bit-vector packing -/

/-- A Boolean function on `m` input bits, viewed as its truth table. -/
abbrev TruthTable (m : ℕ) : Type := (Fin m → Bool) → Bool

theorem decodeNat_lt_two_pow {m : ℕ} (bits : Fin m → Bool) : decodeNat bits < 2 ^ m := by
  unfold decodeNat
  have hle : (∑ i : Fin m, if bits i then 2 ^ i.val else 0) ≤ ∑ i : Fin m, 2 ^ i.val :=
    Finset.sum_le_sum fun i _ => by split_ifs <;> simp
  have hgeom : ∀ k : ℕ, (∑ i : Fin k, 2 ^ i.val) + 1 = 2 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ r ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, pow_succ']
      omega
  have := hgeom m
  omega

/-- Canonical bijection `Fin (2 ^ m) ≃ (Fin m → Bool)` via `encodeNat` and `decodeNat`. -/
def finPowEquivBits (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → Bool) where
  toFun i := encodeNat m i.val
  invFun bits := ⟨decodeNat bits, decodeNat_lt_two_pow bits⟩
  left_inv i := by
    ext
    exact decodeNat_encodeNat m i.val i.isLt
  right_inv bits := by
    funext j
    -- Show `decodeNat` is injective on `Fin m → Bool` via bit extraction.
    have hbit : ∀ (w : ℕ) (v : Fin w → Bool) (k : Fin w), (decodeNat v).testBit k.val = v k := by
      intro w
      induction w with
      | zero => intro _ k; exact Fin.elim0 k
      | succ r ih =>
        intro v k
        have hsplit : decodeNat v = (if v 0 then 1 else 0) + 2 * decodeNat (fun i : Fin r => v i.succ) := by
          unfold decodeNat
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> ring
        refine Fin.cases ?_ ?_ k
        · rw [hsplit]
          cases hv0 : v 0 with
          | false => simp
          | true => simp
        · intro i
          rw [Fin.val_succ, Nat.testBit_succ, hsplit]
          cases hv0 : v 0 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
            rw [Nat.mul_div_cancel_left _ (by decide)]
            exact ih (fun j => v j.succ) i
          | true =>
            simp only [↓reduceIte]
            have hdiv : (1 + 2 * decodeNat (fun j : Fin r => v j.succ)) / 2 =
                decodeNat (fun j : Fin r => v j.succ) := by omega
            rw [hdiv]
            exact ih (fun j => v j.succ) i
    exact hbit m bits j

/-- Pack a truth table `f : TruthTable m` into a `2 ^ m`-bit input vector for a distinguisher
circuit. -/
def packTruthTable {m : ℕ} (f : TruthTable m) : Fin (2 ^ m) → Bool :=
  fun i => f (finPowEquivBits m i)

/-! ## 2. Circuit size, Natural Properties, and PRF Security -/

/-- A Boolean function `f : TruthTable m` is computable by a De Morgan Boolean circuit of size
at most `s`. -/
def ComputableInSize {m : ℕ} (s : ℕ) (f : TruthTable m) : Prop :=
  ∃ C : BoolCircuit m 1, C.size ≤ s ∧ ∀ x : Fin m → Bool, evalBool C x ⟨0, by decide⟩ = f x

/-- **Largeness:** Property `P` holds on at least a `pNum / pDen` fraction of all `2^(2^m)`
truth tables (written in exact integer form without division). -/
def IsLarge {m : ℕ} (P : TruthTable m → Prop) (pNum pDen : ℕ) : Prop :=
  open Classical in
  pNum * Fintype.card (TruthTable m) ≤ pDen * (Finset.univ.filter P).card

/-- **Constructivity:** Property `P` is decided by a Boolean circuit `D : BoolCircuit (2^m) 1`
of size at most `t` reading the truth table of `f`. -/
def IsConstructive {m : ℕ} (P : TruthTable m → Prop) (t : ℕ) : Prop :=
  ∃ D : BoolCircuit (2 ^ m) 1, D.size ≤ t ∧
    ∀ f : TruthTable m, evalBool D (packTruthTable f) ⟨0, by decide⟩ = true ↔ P f

/-- **Usefulness:** Every function computable by a size-`s` circuit fails property `P`. -/
def IsUseful {m : ℕ} (P : TruthTable m → Prop) (s : ℕ) : Prop :=
  ∀ f : TruthTable m, ComputableInSize s f → ¬ P f

/-- Combined Razborov–Rudich natural property predicate: `Large`, `Constructive`, and `Useful`. -/
def IsNaturalProperty {m : ℕ} (P : TruthTable m → Prop) (pNum pDen t s : ℕ) : Prop :=
  IsLarge P pNum pDen ∧ IsConstructive P t ∧ IsUseful P s

/-- Number of uniform random truth tables `f : TruthTable m` accepted by distinguisher `D`. -/
noncomputable def randAcceptCount {m : ℕ} (D : BoolCircuit (2 ^ m) 1) : ℕ :=
  open Classical in
  (Finset.univ.filter fun f : TruthTable m =>
    evalBool D (packTruthTable f) ⟨0, by decide⟩ = true).card

/-- Number of keys `k : Fin K` for which `D` accepts the PRF instance `F k`. -/
def prfAcceptCount {m K : ℕ} (D : BoolCircuit (2 ^ m) 1) (F : Fin K → TruthTable m) : ℕ :=
  (Finset.univ.filter fun k : Fin K =>
    evalBool D (packTruthTable (F k)) ⟨0, by decide⟩ = true).card

/-- Distinguisher `D` breaks the pseudorandomness of `F : Fin K → TruthTable m` with advantage
at least `pNum / pDen` (exact integer form of
`|Pr_R[D(R) = 1] - Pr_k[D(F_k) = 1]| ≥ pNum / pDen`). -/
def BreaksPRF {m K : ℕ} (D : BoolCircuit (2 ^ m) 1) (F : Fin K → TruthTable m)
    (pNum pDen : ℕ) : Prop :=
  pNum * (K * Fintype.card (TruthTable m)) ≤
    pDen * Int.natAbs ((K * randAcceptCount D : ℤ) -
      (Fintype.card (TruthTable m) * prfAcceptCount D F : ℤ))

/-- A function family `F : Fin K → TruthTable m` is `(t, pNum / pDen)`-pseudorandom if no
size-`t` truth-table distinguisher breaks `F` with advantage `≥ pNum / pDen`. -/
def IsSecurePRF {m K : ℕ} (F : Fin K → TruthTable m) (t pNum pDen : ℕ) : Prop :=
  ∀ D : BoolCircuit (2 ^ m) 1, D.size ≤ t → ¬ BreaksPRF D F pNum pDen

/-! ## 3. Razborov–Rudich Natural Proofs Barrier Theorem -/

/-- **Razborov–Rudich Natural Proofs Barrier (1997):**
If `P` is a natural property (`Large pNum pDen`, `Constructive t`, `Useful s`) and
`F : Fin K → TruthTable m` is any function family computable in circuit size `s`, then the
constructivity circuit `D` of `P` satisfies:
1. `D.size ≤ t`,
2. `prfAcceptCount D F = 0` (`D` rejects 100% of PRF keys),
3. `pNum * |TruthTable m| ≤ pDen * randAcceptCount D` (`D` accepts `≥ pNum / pDen` of random
   functions), and
4. `BreaksPRF D F pNum pDen`! -/
theorem razborov_rudich_natural_proofs_barrier {m K pNum pDen t s : ℕ}
    (P : TruthTable m → Prop) (hNat : IsNaturalProperty P pNum pDen t s)
    (F : Fin K → TruthTable m) (hF_small : ∀ k : Fin K, ComputableInSize s (F k)) :
    ∃ D : BoolCircuit (2 ^ m) 1,
      D.size ≤ t ∧
      prfAcceptCount D F = 0 ∧
      pNum * Fintype.card (TruthTable m) ≤ pDen * randAcceptCount D ∧
      BreaksPRF D F pNum pDen := by
  classical
  rcases hNat with ⟨hLarge, ⟨D, hD_size, hD_dec⟩, hUseful⟩
  refine ⟨D, hD_size, ?_, ?_, ?_⟩
  · -- Part 1: `D` rejects every `F k` since `F k` is computable in size `s` and `P` is useful.
    unfold prfAcceptCount
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro k hk
    rw [Finset.mem_filter] at hk
    have hP : P (F k) := (hD_dec (F k)).mp hk.2
    exact hUseful (F k) (hF_small k) hP
  · -- Part 2: `randAcceptCount D = #{f | P f}`, so largeness gives the random acceptance floor.
    have hrand_eq : randAcceptCount D = (Finset.univ.filter P).card := by
      unfold randAcceptCount
      congr 1
      ext f
      rw [Finset.mem_filter, Finset.mem_filter]
      exact and_congr_right fun _ => hD_dec f
    rw [hrand_eq]
    exact hLarge
  · -- Part 3: Combine `prfAcceptCount D F = 0` with `randAcceptCount D` floor to prove `BreaksPRF`.
    have hprf0 : prfAcceptCount D F = 0 := by
      unfold prfAcceptCount
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro k hk
      rw [Finset.mem_filter] at hk
      exact hUseful (F k) (hF_small k) ((hD_dec (F k)).mp hk.2)
    have hrand_eq : randAcceptCount D = (Finset.univ.filter P).card := by
      unfold randAcceptCount
      congr 1
      ext f
      rw [Finset.mem_filter, Finset.mem_filter]
      exact and_congr_right fun _ => hD_dec f
    unfold BreaksPRF
    rw [hprf0]
    simp only [Nat.cast_zero, mul_zero, sub_zero]
    have hnatAbs : Int.natAbs ((K : ℤ) * (randAcceptCount D : ℤ)) = K * randAcceptCount D := by
      rw [← Nat.cast_mul, Int.natAbs_natCast]
    rw [hnatAbs, hrand_eq]
    calc pNum * (K * Fintype.card (TruthTable m))
        = K * (pNum * Fintype.card (TruthTable m)) := by ring
      _ ≤ K * (pDen * (Finset.univ.filter P).card) := Nat.mul_le_mul_left K hLarge
      _ = pDen * (K * (Finset.univ.filter P).card) := by ring

/-- **Contrapositive (No Natural Proofs When Secure PRFs Exist):**
If there exists a `(t, pNum / pDen)`-secure PRF family `F` computable in circuit size `s`
(such as Naor–Reingold's `TC⁰` PRF built from DDH/ECDLP), then **no natural property** can
prove a size-`s` Boolean circuit lower bound. -/
theorem no_natural_proof_of_prf {m K pNum pDen t s : ℕ}
    (F : Fin K → TruthTable m)
    (hF_small : ∀ k : Fin K, ComputableInSize s (F k))
    (hF_sec : IsSecurePRF F t pNum pDen) :
    ¬ ∃ P : TruthTable m → Prop, IsNaturalProperty P pNum pDen t s := by
  rintro ⟨P, hNat⟩
  obtain ⟨D, hD_size, _, _, hBreak⟩ := razborov_rudich_natural_proofs_barrier P hNat F hF_small
  exact hF_sec D hD_size hBreak

/-! ## 4. Baker–Gill–Solovay Relativization Witness on `secp256k1` -/

/-- A simple deterministic oracle computation tree making at most `q` queries to an oracle
`O : QIn → QOut`. -/
inductive OracleTree (QIn QOut Out : Type) : ℕ → Type where
  | done (out : Out) : OracleTree QIn QOut Out 0
  | query {q : ℕ} (arg : QIn) (next : QOut → OracleTree QIn QOut Out q) :
      OracleTree QIn QOut Out (q + 1)

/-- Evaluate an `OracleTree` against a concrete oracle `O : QIn → QOut`. -/
def OracleTree.eval {QIn QOut Out : Type} (O : QIn → QOut) :
    ∀ {q : ℕ}, OracleTree QIn QOut Out q → Out
  | 0, .done out => out
  | _ + 1, .query arg next => (next (O arg)).eval O

/-- The exact discrete-logarithm oracle for Bitcoin's `secp256k1`. -/
noncomputable def secpDLogOracle : Secp256k1.Subgroup → ZMod n :=
  Secp256k1.scalarEquiv.symm

/-- A 1-query oracle algorithm solving `secp256k1` ECDLP relative to `secpDLogOracle`. -/
def oneQueryDLogSolver (Q : Secp256k1.Subgroup) :
    OracleTree Secp256k1.Subgroup (ZMod n) (ZMod n) 1 :=
  .query Q fun ans => .done ans

/-- **Relativization Witness on Bitcoin's `secp256k1`:**
There exists an oracle `O` relative to which a 1-query algorithm solves `100%` of `secp256k1`
ECDLP instances (`∀ x : ZMod n, (oneQueryDLogSolver (x • gen)).eval O = x`).
Hence any proof of `secp256k1` ECDLP hardness must be **non-relativizing**. -/
theorem relativized_secp256k1_one_query :
    ∃ O : Secp256k1.Subgroup → ZMod n,
      ∀ x : ZMod n, (oneQueryDLogSolver (x • gen)).eval O = x := by
  refine ⟨secpDLogOracle, fun x => ?_⟩
  change Secp256k1.scalarEquiv.symm (Secp256k1.scalarEquiv x) = x
  exact Secp256k1.scalarEquiv.symm_apply_apply x

end RhoFloor.NaturalProofs
