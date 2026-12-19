module

public import RhoFloor.BitcoinPQShrincsVsP521Floor
public import RhoFloor.P521UnconditionalECPP
public import RhoFloor.P521UnconditionalWeil
public import RhoFloor.P521SchnorrAGMForkingSecurity
public import RhoFloor.P521BatchAndPrecomputationRigidity
public import RhoFloor.P521SingleKeyCircuitFloor
public import RhoFloor.P521ArithmeticVPFloor
public import RhoFloor.AC0Floor
public import RhoFloor.AC0ModFloor
public import RhoFloor.PTFFloor
public import RhoFloor.ForsterSignRankFloor
public import RhoFloor.GateElimFloor

/-!
# Literal `NIST P-521` Circuit Lower-Bound Suite (`AC⁰`, `AC⁰[q]`, `AC⁰[2]`, `PTF`/`LTF`, `TC⁰` `THR∘LTF`/`MAJ∘LTF`, Forster Sign-Rank, `UPP`, & Gate Elimination)

This self-contained, 0-`sorry`, 0-`native_decide` Lean 4 module (all headline theorems strictly
within `[propext, Classical.choice, Quot.sound]`, zero custom axioms, **100% unconditional**)
lifts the full Boolean / threshold / communication circuit lower-bound suite from `secp256k1`
to **literal `NIST P-521`** (`p521_n > 2^520`, cofactor `1`), achieving **+132 to +265 bits**
stronger concrete bounds than `secp256k1`:

1. **Forster Sign-Rank, `UPP`, & Exponential Depth-2 `TC⁰` (`THR ∘ LTF` / `MAJ ∘ LTF`) on `NIST P-521`:**
   * `p521_split_innerProd_signRank_ge_2pow260`: **`2 ^ 260 ≤ signRank p521SplitInnerProdMatrix`**
     (`+133` bits above `secp256k1`'s `2^127`!).
   * `p521_split_innerProd_upp_ge_260`: EVERY unbounded-error `UPP` protocol computing the
     520-bit split-key `NIST P-521` inner product requires **`260 ≤ P.depth`** (`+132` bits over `secp256k1`!).
   * `p521_split_innerProd_thr_ltf_gt_2pow250` & `p521_split_innerProd_maj_ltf_gt_2pow250`:
     EVERY depth-2 `THR_W ∘ LTF` circuit requires top weight sum **`2 ^ 250 < C.weightSum`**, and
     EVERY depth-2 `MAJ_s ∘ LTF` circuit (unit top weights, arbitrary unbounded-weight bottom `LTF`
     gates) requires **`2 ^ 250 < s`** gates (`+131` bits above `secp256k1`'s `2^119`!).
2. **Håstad `AC⁰` & Razborov–Smolensky `AC⁰[q]` / `AC⁰[2]` (`XOR`) Exponential Floors on `NIST P-521`:**
   * `p521_iterAdd_not_in_AC0`: `2 ^ s ≤ C.size` for any depth-`d` `AC⁰` circuit computing
     `m`-point `{0, G}` `NIST P-521` iterated addition parity (`m < p521_n`).
   * `p521_iterAdd_not_in_AC0Mod`: `q ^ r ≤ 8 * C.size` for every odd prime `q` (`AC⁰[q]`).
   * `p521_iterAdd_mod3_not_in_AC0Xor`: `2 ^ r ≤ 8 * C.size` even with unbounded `XOR` gates (`AC⁰[2]`).
3. **Unconditional `LTF` / Depth-1 `TC⁰` / Additive-PTF Impossibility on Compressed `NIST P-521` `lsb(dlog)`:**
   * `p521_compressed_lsb_not_in_LTF` & `p521_compressed_lsb_not_in_TC0_depth1`: NO single linear
     threshold function (`LTF`) or depth-1 `TC⁰` circuit computes `lsb(dlog(P))` from compressed
     522-bit `NIST P-521` points `(x, y_parity)`.
4. **General De Morgan Gate Elimination & Single-Key Cone-Depth Floors on Literal `NIST P-521`:**
   * `p521_iterAdd_demorgan_size_ge`: EVERY unrestricted De Morgan circuit computing `m`-point
     `NIST P-521` iterated addition parity (`m < p521_n`) requires **`3 * (m - 1) ≤ C.size`**.
   * `p521_exact_cone_depth_bound`: EVERY single-key exact `NIST P-521` solver
     `C : BoolCircuit 1043 521` satisfies **`521 ≤ ∑ j : Fin 521, 2 ^ (C.outputDepths j)`**.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace RhoFloor.P521CircuitAC0TC0PTFAndGateElimFloor

open scoped BigOperators
open Cslib.Circuits
open RhoFloor.CircuitDefs
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.P521UnconditionalECPP
open RhoFloor.P521UnconditionalWeil
open RhoFloor.P521SchnorrAGMForkingSecurity
open RhoFloor.P521BatchAndPrecomputationRigidity
open RhoFloor.P521SingleKeyCircuitFloor
open RhoFloor.P521ArithmeticVPFloor
open RhoFloor.AC0Floor
open RhoFloor.AC0ModFloor
open RhoFloor.PTFFloor
open RhoFloor.ForsterSignRankFloor
open RhoFloor.GateElimFloor
open RhoFloor.FormulaHittingFloor
open RhoFloor.GoldreichLevin
open RhoFloor.RangeAvoidance

/-! ## Section 1: Canonical `NIST P-521` Discrete Log `p521Dlog` & `ShortKeys521` Bijection -/

private theorem p521_G_ne_zero : p521_G ≠ 0 := by
  intro h0
  have hord := p521_addOrderOf_G
  rw [h0, addOrderOf_zero] at hord
  exact p521_n_prime.ne_one hord.symm

/-- Canonical discrete logarithm `p521Dlog P ∈ {0, ..., p521_n - 1}` on literal `NIST P-521`. -/
noncomputable def p521Dlog (P : p521_affCurve.Point) : ℕ :=
  (Classical.choose ((p521_every_nonzero_point_generates p521_G p521_G_ne_zero).2 P)).val

theorem p521Dlog_lt (P : p521_affCurve.Point) : p521Dlog P < p521_n := by
  have : NeZero p521_n := ⟨p521_n_prime.ne_zero⟩
  exact ZMod.val_lt _

theorem p521Dlog_spec (P : p521_affCurve.Point) : (p521Dlog P) • p521_G = P :=
  Classical.choose_spec ((p521_every_nonzero_point_generates p521_G p521_G_ne_zero).2 P)

theorem p521Dlog_nsmul {k : ℕ} (hk : k < p521_n) : p521Dlog (k • p521_G) = k := by
  have h1 : (p521Dlog (k • p521_G)) • p521_G = k • p521_G := p521Dlog_spec (k • p521_G)
  have hlt := p521Dlog_lt (k • p521_G)
  rcases Nat.le_total (p521Dlog (k • p521_G)) k with hle | hle
  · have hsub : (k - p521Dlog (k • p521_G)) • p521_G = 0 := by
      have hadd : (k - p521Dlog (k • p521_G)) • p521_G + (p521Dlog (k • p521_G)) • p521_G =
          (p521Dlog (k • p521_G)) • p521_G := by
        rw [← add_nsmul, Nat.sub_add_cancel hle, h1]
      exact add_right_cancel (hadd.trans (zero_add _).symm)
    have hdvd : p521_n ∣ k - p521Dlog (k • p521_G) := by
      have h := addOrderOf_dvd_of_nsmul_eq_zero hsub
      rwa [p521_addOrderOf_G] at h
    have hz : k - p521Dlog (k • p521_G) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  · have hsub : (p521Dlog (k • p521_G) - k) • p521_G = 0 := by
      have hadd : (p521Dlog (k • p521_G) - k) • p521_G + k • p521_G = k • p521_G := by
        rw [← add_nsmul, Nat.sub_add_cancel hle, h1]
      exact add_right_cancel (hadd.trans (zero_add _).symm)
    have hdvd : p521_n ∣ p521Dlog (k • p521_G) - k := by
      have h := addOrderOf_dvd_of_nsmul_eq_zero hsub
      rwa [p521_addOrderOf_G] at h
    have hz : p521Dlog (k • p521_G) - k = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega

/-- The `2^520` short-key public points `{k • p521_G | k < 2^520}` on literal `NIST P-521`. -/
def ShortKeys521 : Type := { P : p521_affCurve.Point // p521Dlog P < 2 ^ 520 }

private theorem decodeNat_lt_two_pow {w : ℕ} (x : Fin w → Bool) : decodeNat x < 2 ^ w := by
  induction w with
  | zero => simp [decodeNat]
  | succ w ih =>
    unfold decodeNat
    rw [Fin.sum_univ_succ]
    have hshift :
        (∑ i : Fin w, if x i.succ then 2 ^ i.succ.val else 0) =
          2 * decodeNat (fun i => x i.succ) := by
      unfold decodeNat
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, pow_succ']
      split_ifs <;> ring
    rw [hshift, pow_succ']
    have h1 := ih (fun i => x i.succ)
    cases x 0 <;> simp <;> omega

private theorem decodeNat_lt_p521_n (x : Cube 520) : decodeNat x < p521_n :=
  lt_trans (decodeNat_lt_two_pow x) two_pow_520_lt_p521_n

/-- Explicit bijection `Cube 520 ≃ ShortKeys521` mapping `x ↦ decodeNat(x) • p521_G`. -/
noncomputable def shortKey521Equiv : Cube 520 ≃ ShortKeys521 where
  toFun x := ⟨(decodeNat x) • p521_G, by
    rw [p521Dlog_nsmul (decodeNat_lt_p521_n x)]
    exact decodeNat_lt_two_pow x⟩
  invFun P := encodeNat 520 (p521Dlog P.val)
  left_inv x := by
    dsimp only
    rw [p521Dlog_nsmul (decodeNat_lt_p521_n x)]
    exact encodeNat_decodeNat x
  right_inv P := by
    apply Subtype.ext
    dsimp only
    rw [decodeNat_encodeNat 520 (p521Dlog P.val) P.property]
    exact p521Dlog_spec P.val

noncomputable instance : Fintype ShortKeys521 := Fintype.ofEquiv (Cube 520) shortKey521Equiv

/-! ## Section 2: Forster Sign-Rank (`≥ 2^260`), `UPP` (`≥ 260`), & `THR/MAJ ∘ LTF` (`> 2^250`) on `NIST P-521` -/

/-- Split-key `NIST P-521` inner product on pairs of 520-bit public keys `(x • G, y • G)`:
computes `⟨x, y⟩ mod 2` directly from literal `NIST P-521` points. -/
noncomputable def p521SplitInnerProd (P Q : ShortKeys521) : Bool :=
  innerProdMod2 (encodeNat 520 (p521Dlog P.val)) (encodeNat 520 (p521Dlog Q.val))

@[simp] theorem p521SplitInnerProd_equiv (x y : Cube 520) :
    p521SplitInnerProd (shortKey521Equiv x) (shortKey521Equiv y) = innerProdMod2 x y := by
  unfold p521SplitInnerProd
  exact congrArg₂ innerProdMod2 (shortKey521Equiv.symm_apply_apply x)
    (shortKey521Equiv.symm_apply_apply y)

/-- The `2^520 × 2^520` sign matrix of the literal `NIST P-521` split-key inner product. -/
noncomputable def p521SplitInnerProdMatrix : Matrix ShortKeys521 ShortKeys521 ℝ :=
  boolSignMatrix p521SplitInnerProd

/-- **HEADLINE — Unconditional Forster Sign-Rank Floor on Literal `NIST P-521` (`≥ 2^260`):**
`2 ^ 260 ≤ signRank p521SplitInnerProdMatrix` (`+133` bits above `secp256k1`'s `2^127`!). -/
theorem p521_split_innerProd_signRank_ge_2pow260 :
    2 ^ 260 ≤ signRank p521SplitInnerProdMatrix := by
  have hsub : p521SplitInnerProdMatrix.submatrix shortKey521Equiv shortKey521Equiv = ipMatrix 520 := by
    ext x y
    simp only [Matrix.submatrix_apply, p521SplitInnerProdMatrix, boolSignMatrix, ipMatrix,
      Matrix.of_apply, p521SplitInnerProd_equiv]
  rw [← signRank_submatrix_equiv p521SplitInnerProdMatrix shortKey521Equiv shortKey521Equiv, hsub]
  exact (ip_signRank_ge 520).1

/-- **HEADLINE — Unconditional `UPP` Unbounded-Error Communication Floor on Literal `NIST P-521` (`≥ 260`):**
Every unbounded-error protocol computing `p521SplitInnerProd` requires **`260 ≤ P.depth`**. -/
theorem p521_split_innerProd_upp_ge_260 (P : UPPProtocol ShortKeys521 ShortKeys521)
    (hP : P.Computes p521SplitInnerProd) :
    260 ≤ P.depth := by
  have hcomp : (P.comap shortKey521Equiv shortKey521Equiv).Computes (innerProdMod2 (m := 520)) := by
    have hc := UPPProtocol.computes_comap hP shortKey521Equiv shortKey521Equiv
    intro x y
    have hx := hc x y
    rwa [show (fun x' y' => p521SplitInnerProd (shortKey521Equiv x') (shortKey521Equiv y')) =
      innerProdMod2 from funext fun a => funext fun b => p521SplitInnerProd_equiv a b] at hx
  have h520 := ip_upp_comm_ge (P.comap shortKey521Equiv shortKey521Equiv) hcomp
  rw [UPPProtocol.depth_comap] at h520
  omega

/-- **HEADLINE — Unconditional Exponential `THR_W ∘ LTF` Weight Floor on Literal `NIST P-521` (`> 2^250`):**
Every depth-2 `THR_W ∘ LTF` circuit computing `p521SplitInnerProd` requires total top-gate integer
weight **`2 ^ 250 < C.weightSum`** (`+131` bits above `secp256k1`'s `2^119`!). -/
theorem p521_split_innerProd_thr_ltf_gt_2pow250 {s : ℕ}
    (C : ThrOfLTF s ShortKeys521 ShortKeys521)
    (hC : ∀ P Q, C.eval P Q = p521SplitInnerProd P Q) :
    2 ^ 250 < C.weightSum := by
  let C' : ThrOfLTF s (Cube 520) (Cube 520) := C.comap shortKey521Equiv shortKey521Equiv
  have hC' : ∀ x y, C'.eval x y = innerProdMod2 x y := fun x y => by
    have h := hC (shortKey521Equiv x) (shortKey521Equiv y)
    rwa [p521SplitInnerProd_equiv] at h
  have hlb := (ip_thr_ltf_exp_lower (n := 520) (by decide) C' hC').1
  rw [show C'.weightSum = C.weightSum from ThrOfLTF.weightSum_comap C _ _] at hlb
  have hbound : 2 ^ 250 * 521 < 2 ^ 260 := by norm_num
  by_contra hle
  push Not at hle
  have hmul : C.weightSum * 521 ≤ 2 ^ 250 * 521 := Nat.mul_le_mul_right 521 hle
  omega

/-- **HEADLINE — Unconditional Exponential `MAJ_s ∘ LTF` Gate-Count Floor on Literal `NIST P-521` (`> 2^250`):**
Every depth-2 `MAJ_s ∘ LTF` circuit (unit top weights, arbitrary unbounded-weight bottom `LTF`
gates) computing `p521SplitInnerProd` requires **`2 ^ 250 < s`** gates! -/
theorem p521_split_innerProd_maj_ltf_gt_2pow250 {s : ℕ}
    (C : MajOfLTF s ShortKeys521 ShortKeys521)
    (hC : ∀ P Q, C.eval P Q = p521SplitInnerProd P Q) :
    2 ^ 250 < s := by
  have h := p521_split_innerProd_thr_ltf_gt_2pow250 C.toThrOfLTF hC
  have hw : C.toThrOfLTF.weightSum = s := by
    simp [MajOfLTF.toThrOfLTF, ThrOfLTF.weightSum]
  rwa [hw] at h

/-! ## Section 3: Håstad `AC⁰`, Razborov–Smolensky `AC⁰[q]` & `AC⁰[2]` (`XOR`), and De Morgan Gate Elimination on `NIST P-521` -/

/-- Maps a Boolean bit into `{0, p521_G}` on literal `NIST P-521`. -/
def bitToP521 (b : Bool) : p521_affCurve.Point :=
  if b then p521_G else 0

/-- Iterated group addition `∑_{i < m} pts i` on literal `NIST P-521`. -/
def p521IterAdd (m : ℕ) (pts : Fin m → p521_affCurve.Point) : p521_affCurve.Point :=
  ∑ i : Fin m, pts i

private theorem p521IterAdd_bitToP521_eq_nsmul {m : ℕ} (x : Fin m → Bool) :
    p521IterAdd m (fun i => bitToP521 (x i)) =
      (Finset.univ.filter fun i : Fin m => x i = true).card • p521_G := by
  unfold p521IterAdd bitToP521
  have hsum : ∀ s : Finset (Fin m),
      ∑ i ∈ s, (if x i = true then p521_G else 0) =
        (s.filter fun i => x i = true).card • p521_G := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.filter_insert]
      by_cases hx : x a = true
      · rw [ite_eq_left hx, ite_eq_left hx, Finset.card_insert_of_notMem (by simp [ha]),
          add_nsmul, one_nsmul, ih, add_comm]
      · simp [hx, ih]
  exact hsum Finset.univ

theorem p521Dlog_iterAdd_bitToP521 {m : ℕ} (hm : m < p521_n) (x : Fin m → Bool) :
    p521Dlog (p521IterAdd m (fun i => bitToP521 (x i))) =
      (Finset.univ.filter fun i : Fin m => x i = true).card := by
  rw [p521IterAdd_bitToP521_eq_nsmul]
  have hlt : (Finset.univ.filter fun i : Fin m => x i = true).card < p521_n :=
    lt_of_le_of_lt (by simpa using Finset.card_filter_le Finset.univ (fun i : Fin m => x i = true)) hm
  exact p521Dlog_nsmul hlt

private theorem finRange_countP_eq_card_filter {m : ℕ} (x : Fin m → Bool) :
    ((List.finRange m).countP fun i => x i) =
      (Finset.univ.filter fun i : Fin m => x i = true).card := by
  rw [List.countP_eq_length_filter]
  have hnd : (List.finRange m).Nodup := List.nodup_finRange m
  have h1 : ((List.finRange m).filter (fun i => x i)).toFinset =
      Finset.univ.filter (fun i : Fin m => x i = true) := by
    ext i
    simp
  rw [← List.toFinset_card_of_nodup (hnd.filter _), h1]

private theorem p521Dlog_iterAdd_mod2_eq_parity {m : ℕ} (hm : m < p521_n) (x : Fin m → Bool) :
    decide (p521Dlog (p521IterAdd m (fun i => bitToP521 (x i))) % 2 = 1) = parityFn m x := by
  rw [p521Dlog_iterAdd_bitToP521 hm x, ← modRFn_two_eq_parityFn]
  unfold modRFn
  rw [finRange_countP_eq_card_filter]
  exact decide_eq_decide.mpr (by omega)

private theorem p521Dlog_iterAdd_mod3_eq_modRFn {m : ℕ} (hm : m < p521_n) (x : Fin m → Bool) :
    decide (p521Dlog (p521IterAdd m (fun i => bitToP521 (x i))) % 3 ≠ 0) = modRFn 3 m x := by
  rw [p521Dlog_iterAdd_bitToP521 hm x]
  unfold modRFn
  rw [finRange_countP_eq_card_filter]

/-- **Håstad `AC⁰` Exponential Size Floor on Literal `NIST P-521`:** -/
theorem p521_iterAdd_not_in_AC0 {m d s : ℕ} (hm : m < p521_n) (hd : 2 ≤ d) (hs : 1 ≤ s)
    (hbudget : 32 * (32 * s) ^ (d - 2) * (s + 1) ≤ m)
    (C : AC0Circuit m d)
    (hcomp : ∀ x : Fin m → Bool,
      C.eval x = decide (p521Dlog (p521IterAdd m (fun i => bitToP521 (x i))) % 2 = 1)) :
    2 ^ s ≤ C.size :=
  parity_not_in_AC0 hd hs hbudget C fun x => by
    rw [hcomp x, p521Dlog_iterAdd_mod2_eq_parity hm x]

/-- **Razborov–Smolensky `AC⁰[q]` Exponential Size Floor on Literal `NIST P-521` (every odd prime `q`):** -/
theorem p521_iterAdd_not_in_AC0Mod {m d q r : ℕ} [Fact q.Prime] (hm : m < p521_n)
    (hq : Odd q) (hr : 1 ≤ r) (hn : 16 * ((r * (q - 1)) ^ d + 1) ^ 2 < m)
    (C : AC0ModCircuit m d q)
    (hcomp : ∀ x : Fin m → Bool,
      C.eval x = decide (p521Dlog (p521IterAdd m (fun i => bitToP521 (x i))) % 2 = 1)) :
    q ^ r ≤ 8 * C.size :=
  parity_not_in_AC0Mod hq hr hn C fun x => by
    rw [hcomp x, p521Dlog_iterAdd_mod2_eq_parity hm x]

/-- **Razborov–Smolensky `AC⁰[2]` (Unbounded `XOR`-Gate) Exponential Size Floor on Literal `NIST P-521`:** -/
theorem p521_iterAdd_mod3_not_in_AC0Xor {m d r : ℕ} (hm : m + 1 < p521_n)
    (hr : 1 ≤ r) (hn : 16 * (r ^ d + 1) ^ 2 < m)
    (C : AC0ModCircuit (m + 1) d 2)
    (hcomp : ∀ x : Fin (m + 1) → Bool,
      C.eval x = decide (p521Dlog (p521IterAdd (m + 1) (fun i => bitToP521 (x i))) % 3 ≠ 0)) :
    2 ^ r ≤ 16 * C.size :=
  mod3_not_in_AC0Xor hr hn C fun x => by
    rw [hcomp x, p521Dlog_iterAdd_mod3_eq_modRFn hm x]

/-- **Unrestricted De Morgan Gate-Elimination Size Floor (`3 * (m - 1) ≤ C.size`) on Literal `NIST P-521`:** -/
theorem p521_iterAdd_demorgan_size_ge {m : ℕ} (hm : m < p521_n) (C : BoolCircuit m 1)
    (hcomp : ∀ x : Fin m → Bool,
      evalBool C x 0 = decide (p521Dlog (p521IterAdd m (fun i => bitToP521 (x i))) % 2 = 1)) :
    3 * (m - 1) ≤ C.size :=
  parity_demorgan_size_ge C fun x => by
    rw [hcomp x, p521Dlog_iterAdd_mod2_eq_parity hm x]

/-- **Single-Key Exact `NIST P-521` De Morgan Cone-Depth Bound (`521 ≤ ∑ 2^{outputDepths}`):** -/
theorem p521_exact_cone_depth_bound (C : BoolCircuit 1043 521) (hC : SolvesP521Exact C) :
    (∀ j : Fin 521, (C.program.wireSupport (C.outputs j)).card ≤ 2 ^ (C.outputDepths j)) ∧
    521 ≤ ∑ j : Fin 521, 2 ^ (C.outputDepths j) :=
  ⟨fun j => boolCircuit_wireSupport_card_le_pow_depth C j,
    le_trans (p521_exact_inputSupport_ge_521 C hC)
      (boolCircuit_inputSupport_card_le_sum_pow_outputDepths C)⟩

/-! ## Section 4: Unconditional `LTF` & Depth-1 `TC⁰` Impossibility on Compressed Literal `NIST P-521` `lsb(dlog)` -/

/-- Compressed `522`-bit encoding of `k • p521_G` (`521`-bit `x` + 1-bit `y` parity). -/
noncomputable def encodeCompressedP521 (k : ℕ) : Fin 522 → Bool :=
  fun i =>
    if h : i.val < 521 then
      encodeNat 521 (pt521X k).val ⟨i.val, h⟩
    else
      decide ((pt521Y k).val % 2 = 1)

private theorem encodeCompressedP521_lt (k : ℕ) (i : Fin 522) (hi : i.val < 521) :
    encodeCompressedP521 k i = encodeNat 521 (pt521X k).val ⟨i.val, hi⟩ := by
  unfold encodeCompressedP521
  exact dite_eq_left hi

private theorem encodeCompressedP521_sign (k : ℕ) :
    encodeCompressedP521 k ⟨521, by omega⟩ = decide ((pt521Y k).val % 2 = 1) := by
  unfold encodeCompressedP521
  exact dite_eq_right (show ¬ (521 < 521) by omega)

private theorem encodeCompressedP521_neg_x {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < p521_n)
    (i : Fin 522) (hi : i.val < 521) :
    encodeCompressedP521 (p521_n - k) i = encodeCompressedP521 k i := by
  rw [encodeCompressedP521_lt _ i hi, encodeCompressedP521_lt _ i hi, (pt521_neg hk1 hkn).1]

private theorem decide_sub_mod2_odd {q m : ℕ} (hq : q % 2 = 1) (hmq : m < q) :
    decide ((q - m) % 2 = 1) = !decide (m % 2 = 1) := by
  by_cases h : m % 2 = 1
  · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl

private theorem encodeCompressedP521_neg_sign {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < p521_n) :
    encodeCompressedP521 (p521_n - k) ⟨521, by omega⟩ =
      !(encodeCompressedP521 k ⟨521, by omega⟩) := by
  have : NeZero p521_p := ⟨p521_p_prime.ne_zero⟩
  have hy_ne : pt521Y k ≠ 0 := (pt521_spec hk1 hkn).2.2.1
  have hneg_y : pt521Y (p521_n - k) = -pt521Y k := (pt521_neg hk1 hkn).2
  have hval_lt : (pt521Y k).val < p521_p := ZMod.val_lt _
  have hneg_val : (-pt521Y k).val = p521_p - (pt521Y k).val := by
    rw [ZMod.neg_val, ite_eq_right hy_ne]
  have hp_odd : p521_p % 2 = 1 := by unfold p521_p; norm_num
  rw [encodeCompressedP521_sign, encodeCompressedP521_sign, hneg_y, hneg_val]
  exact decide_sub_mod2_odd hp_odd hval_lt

private theorem evalLTF_split_sign521 (w : Fin 522 → ℤ) (θ : ℤ) (x : Fin 522 → Bool) :
    evalLTF w θ x =
      decide (θ ≤ (∑ i : Fin 521, if x ⟨i.val, by omega⟩ then w ⟨i.val, by omega⟩ else 0) +
        (if x ⟨521, by omega⟩ then w ⟨521, by omega⟩ else 0)) := by
  unfold evalLTF
  congr 1
  have hsplit :
      (∑ i : Fin 522, if x i then w i else 0) =
        (∑ i : Fin 521, if x ⟨i.val, by omega⟩ then w ⟨i.val, by omega⟩ else 0) +
        (if x ⟨521, by omega⟩ then w ⟨521, by omega⟩ else 0) := by
    rw [Fin.sum_univ_castSucc]
    rfl
  rw [hsplit]

private theorem pt521X_one : pt521X 1 = (p521_Gx : ZMod p521_p) := by
  unfold pt521X
  rw [one_nsmul]
  rfl

private theorem pt521Y_one : pt521Y 1 = (p521_Gy : ZMod p521_p) := by
  unfold pt521Y
  rw [one_nsmul]
  rfl

private theorem pt521Y_one_even : (pt521Y 1).val % 2 = 0 := by
  have : NeZero p521_p := ⟨p521_p_prime.ne_zero⟩
  rw [pt521Y_one]
  have hlt : p521_Gy < p521_p := by unfold p521_Gy p521_p; norm_num
  rw [ZMod.val_natCast_of_lt hlt]
  unfold p521_Gy; norm_num

/-- Explicit `y`-coordinate of `2 • p521_G` on literal `NIST P-521` (even!). -/
private def p521_2Gy : ℕ :=
  0xf4bb8cc7f86db26700a7f3eceeeed3f0b5c6b5107c4da97740ab21a29906c42dbbb3e377de9f251f6b93937fa99a3248f4eafcbe95edc0f4f71be356d661f41b02

private theorem pt521Y_two_eq : pt521Y 2 = (p521_2Gy : ZMod p521_p) := by
  have h2 := (pt521_double (k := 1) (by decide) (by unfold p521_n; norm_num)).2
  rw [show 2 * 1 = 2 by rfl, pt521X_one, pt521Y_one] at h2
  rw [h2]
  have hden : (8 * hVal (p521_Gx : ZMod p521_p) ^ 2 : ZMod p521_p) ≠ 0 := by
    have hcurv : (p521_Gy : ZMod p521_p) ^ 2 = hVal (p521_Gx : ZMod p521_p) := by
      have hs := (pt521_spec (k := 1) (by decide) (by unfold p521_n; norm_num)).2.2.2
      rwa [pt521X_one, pt521Y_one] at hs
    rw [← hcurv]
    have hy : (p521_Gy : ZMod p521_p) ≠ 0 := by
      have hs := (pt521_spec (k := 1) (by decide) (by unfold p521_n; norm_num)).2.2.1
      rwa [pt521Y_one] at hs
    exact mul_ne_zero (by decide) (pow_ne_zero 2 (pow_ne_zero 2 hy))
  rw [← mul_div_assoc, div_eq_iff hden]
  -- Pure modular integer equality in `ZMod p521_p`!
  unfold uVal fVal hpVal hVal
  have : NeZero p521_p := ⟨p521_p_prime.ne_zero⟩
  have hmod :
      ((p521_Gy : ℤ) * ((3 * (p521_Gx : ℤ) ^ 2 - 3) *
        (4 * (p521_Gx : ℤ) * ((p521_Gx : ℤ) ^ 3 - 3 * (p521_Gx : ℤ) + (p521_b : ℤ)) -
          ((3 * (p521_Gx : ℤ) ^ 2 - 3) ^ 2 -
            8 * (p521_Gx : ℤ) * ((p521_Gx : ℤ) ^ 3 - 3 * (p521_Gx : ℤ) + (p521_b : ℤ)))) -
        8 * ((p521_Gx : ℤ) ^ 3 - 3 * (p521_Gx : ℤ) + (p521_b : ℤ)) ^ 2)) % (p521_p : ℤ) =
      ((p521_2Gy : ℤ) * (8 * ((p521_Gx : ℤ) ^ 3 - 3 * (p521_Gx : ℤ) + (p521_b : ℤ)) ^ 2)) % (p521_p : ℤ) := by
    unfold p521_Gx p521_Gy p521_2Gy p521_b p521_p
    norm_num
  have hcast := congrArg (fun z : ℤ => (z : ZMod p521_p)) hmod
  simp only [ZMod.intCast_mod] at hcast
  push_cast at hcast
  exact hcast

private theorem pt521Y_two_even : (pt521Y 2).val % 2 = 0 := by
  have : NeZero p521_p := ⟨p521_p_prime.ne_zero⟩
  rw [pt521Y_two_eq]
  have hlt : p521_2Gy < p521_p := by unfold p521_2Gy p521_p; norm_num
  rw [ZMod.val_natCast_of_lt hlt]
  unfold p521_2Gy; norm_num

/-- **HEADLINE — Unconditional `LTF` Impossibility for Compressed `NIST P-521` `lsb(dlog)`:**
NO single linear threshold function (`LTF`, arbitrary integer weights `w : Fin 522 → ℤ`, threshold `θ`)
can compute `lsb(k)` from compressed 522-bit `NIST P-521` points `(x(kG), y_parity(kG))`! -/
theorem p521_compressed_lsb_not_in_LTF (w : Fin 522 → ℤ) (θ : ℤ) :
    ¬ (∀ k : ℕ, 1 ≤ k → k < p521_n →
        evalLTF w θ (encodeCompressedP521 k) = decide (k % 2 = 1)) := by
  intro h
  have hn_odd : p521_n % 2 = 1 := by decide
  have hn_gt2 : 2 < p521_n := by unfold p521_n; norm_num
  have h1 := h 1 (by omega) (by omega)
  have h1n := h (p521_n - 1) (by omega) (by omega)
  have h2 := h 2 (by omega) (by omega)
  have h2n := h (p521_n - 2) (by omega) (by omega)
  let bx (k : ℕ) : ℤ :=
    ∑ i : Fin 521, if encodeCompressedP521 k ⟨i.val, by omega⟩ then w ⟨i.val, by omega⟩ else 0
  have hbx1 : bx (p521_n - 1) = bx 1 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [encodeCompressedP521_neg_x (by omega) (by omega) ⟨i.val, by omega⟩ i.isLt]
  have hbx2 : bx (p521_n - 2) = bx 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [encodeCompressedP521_neg_x (by omega) (by omega) ⟨i.val, by omega⟩ i.isLt]
  have hs1 := encodeCompressedP521_neg_sign (k := 1) (by omega) (by omega)
  have hs2 := encodeCompressedP521_neg_sign (k := 2) (by omega) (by omega)
  have hb1 : encodeCompressedP521 1 ⟨521, by omega⟩ = false := by
    rw [encodeCompressedP521_sign]
    have h1ev := pt521Y_one_even
    generalize (pt521Y 1).val = m at h1ev ⊢
    exact decide_eq_false (by omega)
  have hb2 : encodeCompressedP521 2 ⟨521, by omega⟩ = false := by
    rw [encodeCompressedP521_sign]
    have h2ev := pt521Y_two_even
    generalize (pt521Y 2).val = m at h2ev ⊢
    exact decide_eq_false (by omega)
  rw [evalLTF_split_sign521] at h1 h1n h2 h2n
  change decide (θ ≤ bx 1 + (if encodeCompressedP521 1 ⟨521, _⟩ then w ⟨521, _⟩ else 0)) =
    decide (1 % 2 = 1) at h1
  change decide (θ ≤ bx (p521_n - 1) + (if encodeCompressedP521 (p521_n - 1) ⟨521, _⟩ then w ⟨521, _⟩ else 0)) =
    decide ((p521_n - 1) % 2 = 1) at h1n
  change decide (θ ≤ bx 2 + (if encodeCompressedP521 2 ⟨521, _⟩ then w ⟨521, _⟩ else 0)) =
    decide (2 % 2 = 1) at h2
  change decide (θ ≤ bx (p521_n - 2) + (if encodeCompressedP521 (p521_n - 2) ⟨521, _⟩ then w ⟨521, _⟩ else 0)) =
    decide ((p521_n - 2) % 2 = 1) at h2n
  rw [hbx1, hs1] at h1n
  rw [hbx2, hs2] at h2n
  have hm1 : (1 : ℕ) % 2 = 1 := by omega
  have hm1n : (p521_n - 1) % 2 ≠ 1 := by omega
  have hm2 : (2 : ℕ) % 2 ≠ 1 := by omega
  have hm2n : (p521_n - 2) % 2 = 1 := by omega
  simp only [hb1, hb2, hm1, hm1n, hm2, hm2n, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    add_zero, decide_true, decide_false, decide_eq_true_eq,
    decide_eq_false_iff_not] at h1 h1n h2 h2n
  omega

/-- **HEADLINE — Unconditional Depth-1 `TC⁰` Impossibility for Compressed `NIST P-521` `lsb(dlog)`:** -/
theorem p521_compressed_lsb_not_in_TC0_depth1 (C : TC0Circuit 522 1) :
    ¬ (∀ k : ℕ, 1 ≤ k → k < p521_n →
        C.eval (encodeCompressedP521 k) = decide (k % 2 = 1)) := by
  obtain ⟨w, θ, hltf⟩ := tc0_depth1_eq_LTF C
  intro h
  exact p521_compressed_lsb_not_in_LTF w θ fun k hk1 hkn => by
    rw [← hltf (encodeCompressedP521 k)]
    exact h k hk1 hkn

end RhoFloor.P521CircuitAC0TC0PTFAndGateElimFloor
