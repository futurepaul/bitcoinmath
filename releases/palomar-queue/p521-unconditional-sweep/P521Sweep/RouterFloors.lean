module

public import P521Sweep.SingleKeyPolyaWeil

/-!
# Track 26 Sections 3–4 (Upgrade B9b & Master Capstone): Literal `NIST P-521` `x`-Only Router Floors

Wires `p521_p_prime`, `p521_n_prime`, and `p521_addOrderOf_G` unconditionally into the short-Weierstrass
`x`-only rational-bank & shared-polynomial-wire Möbius router engine (`P521Sweep.RouterEngine`),
delivering universal `6 B D` / `3 B D` / `2 B deg A` floors, concrete `B = 2^320` and `B = 2^256`
degree/depth floors, and the unified master capstone `track26_p521_unconditional_sweep_master`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024

namespace P521Sweep.Proofs

open scoped BigOperators Matrix Polynomial
open Finset Polynomial P521Sweep

/-! ## Section 3 (Upgrade B9b): 100% Unconditional Literal `NIST P-521` `x`-Only Rational-Bank & Shared-Wire Möbius Router Floors (`Track2`) -/

section UpgradeB9bP521Routers


private theorem p521_p_ge_five_local : 5 ≤ p521_p := by norm_num [p521_p]

private theorem p521_n_odd : Odd p521_n :=
  ⟨p521_n / 2, by norm_num [p521_n]⟩

private theorem p521_n_le_p : p521_n ≤ p521_p := by norm_num [p521_p, p521_n]

/-- Pure kernel-verified integer router cutoffs for literal `NIST P-521`:
- At `B = 2^320`: `6 * 2^320 * 2^198 < p521_n - 1` and `3 * 2^320 * 2^199 < p521_n - 1`,
- At `B = 2^256`: `6 * 2^256 * 2^262 < p521_n - 1` and `3 * 2^256 * 2^263 < p521_n - 1`. -/
theorem p521_n_sub_one_gt_router_cutoffs :
    (6 * 2 ^ 320 * 2 ^ 198 < p521_n - 1 ∧ 3 * 2 ^ 320 * 2 ^ 199 < p521_n - 1) ∧
    (6 * 2 ^ 256 * 2 ^ 262 < p521_n - 1 ∧ 3 * 2 ^ 256 * 2 ^ 263 < p521_n - 1) := by
  norm_num [p521_n]

/-- **Upgrade B9b — Universal `B`-Bucket Literal `NIST P-521` `x`-Only Non-Antisymmetric `6 B D` Floor:**
Unconditionally (ZERO primality/order hypotheses!), any exact `x`-only `RoutedRatBank p521_p B`
of branch degree `≤ D` on literal `NIST P-521` (`p521_G`) whose used branches are not identically
`p521_n`-antisymmetric satisfies **`p521_n - 1 ≤ 6 * B * D`**. -/
theorem p521_xonly_non_antisym_rat_bank_floor {B D : ℕ}
    {bank : RoutedRatBank p521_p B}
    (hxonly : IsXOnlyRouter bank.route)
    (hexact : bank.SolvesExactECDLP
      (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n)
    (hdeg : bank.BranchDegreeLe D)
    (hno_antisym : ∀ j : Fin B,
      bank.IsUsedBucket
        (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point)
        p521_n j →
      tracePoly (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_n (bank.num j) (bank.den j) ≠ 0) :
    p521_n - 1 ≤ 6 * B * D :=
  xonly_non_antisym_rat_bank_floor p521_addOrderOf_G hxonly hexact hdeg hno_antisym

/-- **Upgrade B9b — Universal `B`-Bucket Literal `NIST P-521` `x`-Only Non-Antisymmetric `3 B D` Polynomial Floor:** -/
theorem p521_xonly_non_antisym_poly_bank_floor {B D : ℕ}
    {bank : RoutedRatBank p521_p B}
    (hxonly : IsXOnlyRouter bank.route)
    (hexact : bank.SolvesExactECDLP
      (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n)
    (hdeg : bank.BranchDegreeLe D)
    (hpoly : ∀ j : Fin B, bank.den j = 1)
    (hno_antisym : ∀ j : Fin B,
      bank.IsUsedBucket
        (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point)
        p521_n j →
      tracePoly (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_n (bank.num j) (bank.den j) ≠ 0) :
    p521_n - 1 ≤ 3 * B * D :=
  xonly_non_antisym_poly_bank_floor p521_addOrderOf_G hxonly hexact hdeg hpoly hno_antisym

/-- **Upgrade B9b — Universal `B`-Bucket Literal `NIST P-521` Single-Shared-Polynomial-Wire Möbius Floor
(ZERO Trace-Exclusion Assumption!):**
For ANY exact `x`-only `SharedPolyWireCircuit p521_p B` on literal `NIST P-521` with nonconstant
even part `deg A ≥ 1`: **`p521_n - 1 ≤ 6 * B * C.wire.totalDegree`** automatically! -/
theorem p521_xonly_shared_poly_wire_mobius_floor {B : ℕ}
    {C : SharedPolyWireCircuit p521_p B}
    (hxonly : IsXOnlyRouter C.route)
    (hexact : C.toRatBank.SolvesExactECDLP
      (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n)
    (hA_nonconst : 1 ≤ (swReduceA (-3 : ZMod p521_p) (p521_b : ZMod p521_p) C.wire).natDegree) :
    p521_n - 1 ≤ 6 * B * C.wire.totalDegree :=
  xonly_shared_poly_wire_mobius_floor p521_p_ge_five_local p521_addOrderOf_G
    p521_n_odd p521_n_le_p hxonly hexact hA_nonconst

/-- **Upgrade B9b — Universal `B`-Bucket Literal `NIST P-521` Single-Shared-Polynomial-Wire Affine Floors:**
When combiners are affine (`C.IsAffine`) and `deg A ≥ 1`, unconditionally
`p521_n - 1 ≤ 2 * B * deg A` and `p521_n - 1 ≤ 3 * B * C.wire.totalDegree`. -/
theorem p521_xonly_shared_poly_wire_affine_floor {B : ℕ}
    {C : SharedPolyWireCircuit p521_p B}
    (haff : C.IsAffine)
    (hxonly : IsXOnlyRouter C.route)
    (hexact : C.toRatBank.SolvesExactECDLP
      (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n)
    (hA_nonconst : 1 ≤ (swReduceA (-3 : ZMod p521_p) (p521_b : ZMod p521_p) C.wire).natDegree) :
    p521_n - 1 ≤ 2 * B * (swReduceA (-3 : ZMod p521_p) (p521_b : ZMod p521_p) C.wire).natDegree ∧
    p521_n - 1 ≤ 3 * B * C.wire.totalDegree :=
  ⟨xonly_shared_poly_wire_affine_degA_floor p521_p_ge_five_local p521_addOrderOf_G
      p521_n_odd p521_n_le_p haff hxonly hexact hA_nonconst,
   xonly_shared_poly_wire_affine_floor p521_p_ge_five_local p521_addOrderOf_G
      p521_n_odd p521_n_le_p haff hxonly hexact hA_nonconst⟩

/-- **Upgrade B9b — Concrete Literal `NIST P-521` `6 B D` Rational-Bank Floor at `B = 2^320`:**
Any exact `x`-only `RoutedRatBank` on literal `NIST P-521` with `B = 2^320` non-`n`-antisymmetric
used branches unconditionally requires actual branch degree **`2^198 < D`** (hence `2^197 < D`)
and compiled binary depth **`199 ≤ depth`** (hence `198 ≤ depth`) whenever `D ≤ 2^depth`! -/
theorem p521_xonly_mobius_floor_2pow320 {D : ℕ}
    {bank : RoutedRatBank p521_p (2 ^ 320)}
    (hxonly : IsXOnlyRouter bank.route)
    (hexact : bank.SolvesExactECDLP
      (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n)
    (hdeg : bank.BranchDegreeLe D)
    (hno_antisym : ∀ j : Fin (2 ^ 320),
      bank.IsUsedBucket
        (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point)
        p521_n j →
      tracePoly (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_n (bank.num j) (bank.den j) ≠ 0) :
    2 ^ 198 < D ∧ ∀ depth : ℕ, D ≤ 2 ^ depth → 199 ≤ depth := by
  have hfloor := p521_xonly_non_antisym_rat_bank_floor hxonly hexact hdeg hno_antisym
  have hgt := p521_n_sub_one_gt_router_cutoffs.1.1
  have hD : 2 ^ 198 < D := by
    by_contra hle; push Not at hle
    have := Nat.mul_le_mul_left (6 * 2 ^ 320) hle
    omega
  refine ⟨hD, fun depth hdepth => ?_⟩
  by_contra hlt; push Not at hlt
  have hpow : 2 ^ depth ≤ 2 ^ 198 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- **Upgrade B9b — Concrete Literal `NIST P-521` `3 B D` Polynomial-Bank Floor at `B = 2^320`:**
Any exact `x`-only polynomial `RoutedRatBank` (`den j = 1`) on literal `NIST P-521` with `B = 2^320`
non-`n`-antisymmetric used branches unconditionally requires **`2^199 < D`** (`D ≤ 2^depth → 200 ≤ depth`). -/
theorem p521_xonly_poly_floor_2pow320 {D : ℕ}
    {bank : RoutedRatBank p521_p (2 ^ 320)}
    (hxonly : IsXOnlyRouter bank.route)
    (hexact : bank.SolvesExactECDLP
      (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n)
    (hdeg : bank.BranchDegreeLe D)
    (hpoly : ∀ j : Fin (2 ^ 320), bank.den j = 1)
    (hno_antisym : ∀ j : Fin (2 ^ 320),
      bank.IsUsedBucket
        (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point)
        p521_n j →
      tracePoly (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_n (bank.num j) (bank.den j) ≠ 0) :
    2 ^ 199 < D ∧ ∀ depth : ℕ, D ≤ 2 ^ depth → 200 ≤ depth := by
  have hfloor := p521_xonly_non_antisym_poly_bank_floor hxonly hexact hdeg hpoly hno_antisym
  have hgt := p521_n_sub_one_gt_router_cutoffs.1.2
  have hD : 2 ^ 199 < D := by
    by_contra hle; push Not at hle
    have := Nat.mul_le_mul_left (3 * 2 ^ 320) hle
    omega
  refine ⟨hD, fun depth hdepth => ?_⟩
  by_contra hlt; push Not at hlt
  have hpow : 2 ^ depth ≤ 2 ^ 199 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- **Upgrade B9b — Concrete Literal `NIST P-521` Shared-Polynomial-Wire Floors at `B = 2^320`
(ZERO Trace-Exclusion Assumption!):**
For ANY exact `x`-only single-shared-polynomial-wire circuit on literal `NIST P-521` with
`B = 2^320` and nonconstant even part `deg A ≥ 1`:
- **Möbius combiners** force **`2^198 < C.wire.totalDegree`** (`C.wire.totalDegree ≤ 2^depth → 199 ≤ depth`),
- **Affine combiners** force **`2^199 < C.wire.totalDegree`** (`C.wire.totalDegree ≤ 2^depth → 200 ≤ depth`)! -/
theorem p521_shared_poly_wire_floors_2pow320
    {C : SharedPolyWireCircuit p521_p (2 ^ 320)}
    (hxonly : IsXOnlyRouter C.route)
    (hexact : C.toRatBank.SolvesExactECDLP
      (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n)
    (hA_nonconst : 1 ≤ (swReduceA (-3 : ZMod p521_p) (p521_b : ZMod p521_p) C.wire).natDegree) :
    (2 ^ 198 < C.wire.totalDegree ∧ ∀ depth : ℕ, C.wire.totalDegree ≤ 2 ^ depth → 199 ≤ depth) ∧
    (C.IsAffine →
      2 ^ 199 < C.wire.totalDegree ∧ ∀ depth : ℕ, C.wire.totalDegree ≤ 2 ^ depth → 200 ≤ depth) := by
  have hmob := p521_xonly_shared_poly_wire_mobius_floor hxonly hexact hA_nonconst
  have hgt := p521_n_sub_one_gt_router_cutoffs.1
  have hD198 : 2 ^ 198 < C.wire.totalDegree := by
    by_contra hle; push Not at hle
    have := Nat.mul_le_mul_left (6 * 2 ^ 320) hle
    omega
  refine ⟨⟨hD198, fun depth hd => ?_⟩, fun haff => ?_⟩
  · by_contra hlt; push Not at hlt
    have := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : depth ≤ 198)
    omega
  · have haff_fl := (p521_xonly_shared_poly_wire_affine_floor haff hxonly hexact hA_nonconst).2
    have hD199 : 2 ^ 199 < C.wire.totalDegree := by
      by_contra hle; push Not at hle
      have := Nat.mul_le_mul_left (3 * 2 ^ 320) hle
      omega
    refine ⟨hD199, fun depth hd => ?_⟩
    by_contra hlt; push Not at hlt
    have := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : depth ≤ 199)
    omega

/-- **Upgrade B9b — Concrete Literal `NIST P-521` `6 B D` & Shared-Wire Floors at `B = 2^256`:**
At `B = 2^256` buckets on literal `NIST P-521`:
- Non-`n`-antisymmetric `RoutedRatBank`: **`2^262 < D`** (`D ≤ 2^depth → 263 ≤ depth`),
- Single shared polynomial wire (`deg A ≥ 1`, ZERO trace-exclusion): Möbius forces **`2^262 < D_w`**
  (`D_w ≤ 2^depth → 263 ≤ depth`), affine forces **`2^263 < D_w`** (`D_w ≤ 2^depth → 264 ≤ depth`)! -/
theorem p521_xonly_router_floors_2pow256 :
    (∀ {D : ℕ} {bank : RoutedRatBank p521_p (2 ^ 256)},
      IsXOnlyRouter bank.route →
      bank.SolvesExactECDLP
        (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n →
      bank.BranchDegreeLe D →
      (∀ j : Fin (2 ^ 256),
        bank.IsUsedBucket
          (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point)
          p521_n j →
        tracePoly (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_n (bank.num j) (bank.den j) ≠ 0) →
      2 ^ 262 < D ∧ ∀ depth : ℕ, D ≤ 2 ^ depth → 263 ≤ depth) ∧
    (∀ {C : SharedPolyWireCircuit p521_p (2 ^ 256)},
      IsXOnlyRouter C.route →
      C.toRatBank.SolvesExactECDLP
        (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n →
      1 ≤ (swReduceA (-3 : ZMod p521_p) (p521_b : ZMod p521_p) C.wire).natDegree →
      (2 ^ 262 < C.wire.totalDegree ∧ ∀ depth : ℕ, C.wire.totalDegree ≤ 2 ^ depth → 263 ≤ depth) ∧
      (C.IsAffine →
        2 ^ 263 < C.wire.totalDegree ∧ ∀ depth : ℕ, C.wire.totalDegree ≤ 2 ^ depth → 264 ≤ depth)) := by
  have hgt := p521_n_sub_one_gt_router_cutoffs.2
  constructor
  · intro D bank hxonly hexact hdeg hno
    have hfloor := p521_xonly_non_antisym_rat_bank_floor hxonly hexact hdeg hno
    have hD : 2 ^ 262 < D := by
      by_contra hle; push Not at hle
      have := Nat.mul_le_mul_left (6 * 2 ^ 256) hle; omega
    refine ⟨hD, fun depth hd => ?_⟩
    by_contra hlt; push Not at hlt
    have := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : depth ≤ 262); omega
  · intro C hxonly hexact hA
    have hmob := p521_xonly_shared_poly_wire_mobius_floor hxonly hexact hA
    have hD262 : 2 ^ 262 < C.wire.totalDegree := by
      by_contra hle; push Not at hle
      have := Nat.mul_le_mul_left (6 * 2 ^ 256) hle; omega
    refine ⟨⟨hD262, fun depth hd => ?_⟩, fun haff => ?_⟩
    · by_contra hlt; push Not at hlt
      have := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : depth ≤ 262); omega
    · have haff_fl := (p521_xonly_shared_poly_wire_affine_floor haff hxonly hexact hA).2
      have hD263 : 2 ^ 263 < C.wire.totalDegree := by
        by_contra hle; push Not at hle
        have := Nat.mul_le_mul_left (3 * 2 ^ 256) hle; omega
      refine ⟨hD263, fun depth hd => ?_⟩
      by_contra hlt; push Not at hlt
      have := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : depth ≤ 263); omega

end UpgradeB9bP521Routers

/-! ## Section 4: Unified Track 26 Zero-Hypothesis Literal `NIST P-521` Sweep Capstone -/

open Classical in
/-- **Track 26 Master Capstone — 100% Unconditional Literal `NIST P-521` Circuit & Router Sweep:**
Bundles core theorems from all three zero-hypothesis `NIST P-521` upgrades (A2 + B9a + B9b) into a
single foundation-clean (`[propext, Classical.choice, Quot.sound]`), 0-heavy-shard theorem:
1. **Upgrade A2 (Generator-Averaged `lsb(k)`, two separate `≥ 50%` generator-population bounds):**
   - Population 1 (`≥ (p521_n - 1) / 2` generators): `Depth2MajCircuit 521 s` requires `> 280T` and
     `> 2^48` voters, AND unrestricted `Depth2ThrCircuit 521 s` requires `29 ≤ s` (companion theorem
     `p521_generator_avg_tc0_depth2_ge_30_unconditional` gives `TC0Circuit 521 2` size `≥ 30`);
   - Population 2 (`≥ (p521_n - 1) / 2` generators, separate cardinality bound): total-extension
     `2^34 ≤ signRank (boolSignMatrix F)` on `swValidSet 343 177`.
2. **Upgrade B9a (Single-Key `isValidP521X`):** unconditionally on ONE single 521-bit key:
   - `2^61 < signRank` on strict `< 2^520 < p` split `(396, 124)` (companion theorem
     `p521_unconditional_singleKey_exp_floors_396_124` adds `3.94 × 10^{18} < signRank` & `62 ≤ UPP`),
   - `2^62 < signRank` & `63 ≤ UPP` on full Mersenne split `(396, 125)` (companion theorem
     `p521_unconditional_singleKey_exp_floors_396_125` adds `4.95 × 10^{18} < signRank` & `THR_W`),
   - `86,600,000,000,000,000 < s` (`> 2^56 > 2^55`) for `Depth2MajCircuit 521 s`,
   - completely unrestricted `Depth2ThrCircuit 521 s` requires **`33 ≤ s`** (`34 ≤ TC0Circuit.size`)!
3. **Upgrade B9b (`Track2` `x`-Only Rational-Bank & Shared-Wire Möbius Routers):** on literal
   `NIST P-521` at `B = 2^320`: non-`n`-antisymmetric used-branch rational banks force **`2^198 < D`**
   (`∀ depth, D ≤ 2^depth → 199 ≤ depth`), and shared-polynomial-wire circuits (`deg A ≥ 1`, ZERO
   trace-exclusion) force **`2^198 < D_w`** (Möbius, `D_w ≤ 2^depth → 199 ≤ depth`) and
   **`2^199 < D_w`** (affine, `D_w ≤ 2^depth → 200 ≤ depth`)! -/
theorem track26_p521_unconditional_sweep_master :
    -- [UPGRADE A2] Generator-averaged P-521 lsb(k) floors (ZERO hypotheses!)
    (((p521_n - 1) / 2 ≤ ((Finset.univ.erase (0 : ZMod p521_n)).filter fun α =>
        (∀ {s : ℕ} (C : Depth2MajCircuit 521 s),
          (∀ q ∈ swValidSet (n := p521_n) p521_G_sw 262 259 0,
            C.eval (splitLowBits 262 259 521 0 q.1 q.2) =
              swLsbAtGen (n := p521_n) p521_G_sw α (q.1.val + 2 ^ 262 * q.2.val)) →
          280000000000000 < s ∧ 2 ^ 48 < s) ∧
        (∀ {s : ℕ} (C : Depth2ThrCircuit 521 s),
          (∀ q ∈ swValidSet (n := p521_n) p521_G_sw 262 259 0,
            C.eval (splitLowBits 262 259 521 0 q.1 q.2) =
              swLsbAtGen (n := p521_n) p521_G_sw α (q.1.val + 2 ^ 262 * q.2.val)) →
          29 ≤ s)).card) ∧
      ((p521_n - 1) / 2 ≤ ((Finset.univ.erase (0 : ZMod p521_n)).filter fun α =>
        ∀ (F : Fin (2 ^ 343) → Fin (2 ^ 177) → Bool),
          (∀ q ∈ swValidSet (n := p521_n) p521_G_sw 343 177 0,
            F q.1 q.2 = swLsbAtGen (n := p521_n) p521_G_sw α (q.1.val + 2 ^ 343 * q.2.val)) →
          2 ^ 34 ≤ signRank (boolSignMatrix F)).card)) ∧
    -- [UPGRADE B9a] Single-key isValidP521X exponential & unrestricted THR ∘ THR floors
    (2 ^ 61 < signRank (p521SplitSignMatrix 396 124) ∧
      2 ^ 62 < signRank (p521SplitSignMatrix 396 125) ∧
      (∀ P : UPPProtocol (Fin (2 ^ 396)) (Fin (2 ^ 125)),
        P.Computes (fun u v => isValidP521XBool (splitLowBits 396 125 521 0 u v)) → 63 ≤ P.depth) ∧
      (∀ (s : ℕ) (C : Depth2MajCircuit 521 s),
        (∀ x < p521_p, C.eval (encodeNat 521 x) = isValidP521XBool (encodeNat 521 x)) →
        86600000000000000 < s ∧ 2 ^ 56 < s ∧ 2 ^ 55 < s) ∧
      (∀ (s : ℕ) (C : Depth2ThrCircuit 521 s),
        (∀ x < p521_p, C.eval (encodeNat 521 x) = isValidP521XBool (encodeNat 521 x)) → 33 ≤ s) ∧
      (∀ (C : TC0Circuit 521 2),
        (∀ x < p521_p, C.eval (encodeNat 521 x) = isValidP521XBool (encodeNat 521 x)) → 34 ≤ C.size)) ∧
    -- [UPGRADE B9b] Literal NIST P-521 x-only rational-bank & shared-wire Möbius routers at B = 2^320
    ((∀ {D : ℕ} {bank : RoutedRatBank p521_p (2 ^ 320)},
        IsXOnlyRouter bank.route →
        bank.SolvesExactECDLP
          (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n →
        bank.BranchDegreeLe D →
        (∀ j : Fin (2 ^ 320),
          bank.IsUsedBucket
            (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point)
            p521_n j →
          tracePoly (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_n (bank.num j) (bank.den j) ≠ 0) →
        2 ^ 198 < D ∧ ∀ depth : ℕ, D ≤ 2 ^ depth → 199 ≤ depth) ∧
      (∀ {C : SharedPolyWireCircuit p521_p (2 ^ 320)},
        IsXOnlyRouter C.route →
        C.toRatBank.SolvesExactECDLP
          (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n →
        1 ≤ (swReduceA (-3 : ZMod p521_p) (p521_b : ZMod p521_p) C.wire).natDegree →
        (2 ^ 198 < C.wire.totalDegree ∧ ∀ depth : ℕ, C.wire.totalDegree ≤ 2 ^ depth → 199 ≤ depth) ∧
        (C.IsAffine →
          2 ^ 199 < C.wire.totalDegree ∧ ∀ depth : ℕ, C.wire.totalDegree ≤ 2 ^ depth → 200 ≤ depth))) :=
  ⟨p521_generator_avg_maj_thr_and_signRank_unconditional,
   ⟨p521_unconditional_singleKey_exp_floors_396_124.2.1,
    p521_unconditional_singleKey_exp_floors_396_125.1.2,
    p521_unconditional_singleKey_exp_floors_396_125.2.1,
    p521_unconditional_singleKey_exp_floors_396_125.2.2.2,
    p521_isValidP521X_unconditional_unrestricted_thrOfThr_ge_33.1,
    p521_isValidP521X_unconditional_unrestricted_thrOfThr_ge_33.2⟩,
   ⟨fun hx hex hd hno => p521_xonly_mobius_floor_2pow320 hx hex hd hno,
    fun hx hex hA => p521_shared_poly_wire_floors_2pow320 hx hex hA⟩⟩



end P521Sweep.Proofs
